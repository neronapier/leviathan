"""Recompila lo recuperado y compara el bytecode normalizado de cada código.
Uso: comparar.py dir_pyc dir_py informe.txt"""
import sys,dis,marshal,types,warnings,collections,concurrent.futures as cf
warnings.simplefilter('ignore'); sys.setrecursionlimit(20000)
C=types.CodeType
def val(c):
    if isinstance(c,C): return ('código',c.co_name)
    if isinstance(c,tuple): return ('t',)+tuple(map(val,c))
    if isinstance(c,frozenset): return ('fs',tuple(sorted(map(repr,map(val,c)))))
    if isinstance(c,slice): return ('sl',val(c.start),val(c.stop),val(c.step))
    return (type(c).__name__,repr(c))
PARES={'LOAD_FAST_LOAD_FAST':('LOAD_FAST','LOAD_FAST'),'LOAD_FAST_BORROW_LOAD_FAST_BORROW':('LOAD_FAST','LOAD_FAST'),'STORE_FAST_LOAD_FAST':('STORE_FAST','LOAD_FAST'),'STORE_FAST_STORE_FAST':('STORE_FAST','STORE_FAST')}
def norm(co):
    ins=[i for i in dis.get_instructions(co)]
    keep=[];idx={};pos=0
    for i in ins:
        idx[i.offset]=pos
        if i.opname in('NOP','EXTENDED_ARG','CACHE'): continue
        keep.append(i); pos+=2 if i.opname in PARES else 1
    out=[]
    J=set(dis.hasjrel)|set(dis.hasjabs)
    for i in keep:
        if i.opcode in J: a=('→',idx.get(i.argval,-1))
        elif i.opcode in dis.hasconst: a=val(i.argval)
        elif i.opcode in dis.hasname or i.opcode in dis.haslocal or i.opcode in dis.hasfree: a=(i.argval,i.arg&(3 if 'SUPER' in i.opname else 1) if i.opname in('LOAD_GLOBAL','LOAD_ATTR','LOAD_SUPER_ATTR') and sys.version_info>=(3,11) else 0)
        else: a=i.arg
        # LOAD_FAST_BORROW y las superinstrucciones dependen de cómo se partan las líneas del fuente.
        n=i.opname
        if n in PARES and isinstance(a[0],tuple):
            p,q=PARES[n]; out.append((p,(a[0][0],0))); out.append((q,(a[0][1],0)))
        else: out.append(('LOAD_FAST' if n=='LOAD_FAST_BORROW' else n,a))
    for k,(o,a) in enumerate(out):
        if o=='STORE_NAME' and a[0]=='__firstlineno__' and k: out[k-1]=('línea',0)
        if o=='STORE_NAME' and a[0]=='__static_attributes__' and k and out[k-1][0]=='LOAD_CONST': out[k-1]=('LOAD_CONST',tuple(sorted(map(str,out[k-1][1]))))
    tab=[]
    if sys.version_info>=(3,11):
        n=pos
        for e in dis._parse_exception_table(co):
            s=idx.get(e.start,n); f=idx.get(e.end,n); t=(idx[e.target],e.depth,e.lasti)
            if s==f: continue
            if tab and tab[-1][1]==s and tab[-1][2]==t: tab[-1]=(tab[-1][0],f,t)
            else: tab.append((s,f,t))
    doc=co.co_consts[0] if co.co_consts and co.co_flags&2 and isinstance(co.co_consts[0],str) and (sys.version_info<(3,13) or co.co_flags&0x4000000) and co.co_name[0]!='<' else None
    cab=(co.co_name,co.co_flags,co.co_argcount,co.co_posonlyargcount,co.co_kwonlyargcount,co.co_varnames[:co.co_argcount+co.co_kwonlyargcount+bool(co.co_flags&4)+bool(co.co_flags&8)],tuple(sorted(co.co_freevars)),doc)
    return cab,out,tab
NO_LANZA={'POP_TOP','LOAD_CONST','LOAD_SMALL_INT','LOAD_FAST','STORE_FAST','COPY','SWAP','PUSH_NULL','PUSH_EXC_INFO','POP_EXCEPT','RETURN_VALUE','RETURN_CONST','POP_JUMP_IF_NONE','POP_JUMP_IF_NOT_NONE','POP_JUMP_IF_TRUE','POP_JUMP_IF_FALSE','DUP_TOP','ROT_TWO','ROT_THREE','NOT_TAKEN','BUILD_TUPLE','LOAD_COMMON_CONSTANT','MAKE_FUNCTION'}
def flujo(a,b):
    """¿Recorren ambos códigos las mismas instrucciones por todos los caminos? No depende de cómo
    estén colocados los bloques, de la polaridad de los saltos ni de los finales duplicados."""
    if a[0]!=b[0]: return False
    def sig(o,i):
        for _ in range(len(o)+1):
            if i<len(o) and o[i][0] in('JUMP_FORWARD','JUMP_BACKWARD','JUMP_ABSOLUTE','JUMP_BACKWARD_NO_INTERRUPT','JUMP','NOT_TAKEN','LOAD_FAST_CHECK_'):
                i=o[i][1][1] if o[i][0]!='NOT_TAKEN' else i+1
            else: return i
        return -2
    CLA={}
    def ab(o,i):
        # RETURN_CONST equivale a LOAD_CONST + RETURN_VALUE.
        x=o[i]; n,v=x
        if n=='LOAD_CONST' and sig(o,i+1)<len(o) and o[sig(o,i+1)][0]=='RETURN_VALUE': return 'RETURN_CONST',v
        if n=='LOAD_FAST_CHECK': return 'LOAD_FAST',v
        return n,v
    def man(t,i):
        for s,f,x in t:
            if s<=i<f: return x
    oa,ob=a[1],b[1]; vis=set(); cola=[(0,0)]
    CIERTO={'POP_JUMP_IF_TRUE':1,'POP_JUMP_IF_FALSE':0,'POP_JUMP_IF_NONE':1,'POP_JUMP_IF_NOT_NONE':0,'JUMP_IF_TRUE_OR_POP':1,'JUMP_IF_FALSE_OR_POP':0}
    J=set(dis.opname[x] for x in list(dis.hasjrel)+list(dis.hasjabs))
    while cola:
        i,j=cola.pop(); i,j=sig(oa,i),sig(ob,j)
        if (i,j) in vis: continue
        vis.add((i,j))
        if i<0 or j<0 or i>=len(oa) or j>=len(ob): return False
        (n,x),(m,y)=ab(oa,i),ab(ob,j)
        ha,hb=man(a[2],i),man(b[2],j)
        if ha and hb:
            if ha[1:]!=hb[1:]: return False
            cola.append((ha[0],hb[0]))
        elif (ha or hb) and n not in NO_LANZA: return False
        if n in CIERTO and m in CIERTO:
            fam=lambda z: z.replace('NOT_NONE','NONE').replace('TRUE','B').replace('FALSE','B')
            if fam(n)!=fam(m) or ('OR_POP' in n and n!=m): return False
            pa=(x[1],i+1); pb=(y[1],j+1)
            if CIERTO[n]!=CIERTO[m]: pb=pb[::-1]
            cola+=[(pa[0],pb[0]),(pa[1],pb[1])]
            continue
        if n!=m: return False
        if n in J: cola.append((x[1],y[1]))
        elif x!=y: return False
        if n in('RETURN_VALUE','RETURN_CONST','RAISE_VARARGS','RERAISE','INTERPRETER_EXIT'): continue
        cola.append((i+1,j+1))
    return True
def hijos(co):
    r=[];v=set()
    def baja(c):
        if isinstance(c,C):
            if id(c) not in v: v.add(id(c)); r.append(c)
    for i in dis.get_instructions(co):
        if i.opcode in dis.hasconst: baja(i.argval)
    return r
def dif(a,b):
    if a==b: return None
    if a[0]!=b[0]: return 'cabecera',f'{a[0]}\n      {b[0]}'
    for k,(x,y) in enumerate(zip(a[1],b[1])):
        if x!=y:
            if x[0]==y[0] and isinstance(x[1],tuple) and x[1] and x[1][0]=='→': continue
            return 'instrucciones',f'{k}: {x} / {y}'
    if len(a[1])!=len(b[1]): return 'instrucciones','longitud'
    if a[1]!=b[1]: return 'saltos',str(next((k,x,y) for k,(x,y) in enumerate(zip(a[1],b[1])) if x!=y))
    return 'excepciones',f'{a[2]}\n      {b[2]}'
def compara(a,b,ruta,res):
    if b:
        x,y=norm(a),norm(b); d=dif(x,y)
        if d and flujo(x,y): d=('mismo flujo',d[1])
    else: d=('ausente','')
    res.append((ruta,a.co_firstlineno,b.co_firstlineno if b else 0,d))
    ha=hijos(a); hb=collections.defaultdict(list)
    if b:
        for h in hijos(b): hb[h.co_name].append(h)
    for h in ha:
        l=hb[h.co_name]; compara(h,l.pop(0) if l else None,ruta+'.'+h.co_name,res)
def uno(a):
    d,p,n=a
    co=marshal.loads(open(f'{d}/{n}.pyc','rb').read()[16:]); res=[]
    try: re=compile(open(f'{p}/{n}.py',encoding='utf-8').read(),'x','exec',dont_inherit=True); err=None
    except Exception as e: re=None; err=f'{type(e).__name__}: {e}'
    compara(co,re,'',res); return n,err,res
if __name__=='__main__':
    d,p,inf=sys.argv[1:4]
    ns=[l.split('\t')[1].strip()[:-3] for l in open(d+'/lista.txt')]
    if len(sys.argv)>4: ns=ns[:int(sys.argv[4])]
    tot=ok=0; cl=collections.Counter(); f=open(inf,'w')
    with cf.ProcessPoolExecutor(16) as ex:
        for n,err,res in ex.map(uno,[(d,p,n) for n in ns],chunksize=4):
            if err: print('SINTAXIS',n,err,file=f); cl['archivos que no compilan']+=1
            for r,l,l2,x in res:
                tot+=1
                if x is None: ok+=1
                else: cl[x[0]]+=1; print(f'{x[0]} {n}{r} orig:{l} rec:{l2}\n      {x[1]}',file=f)
    eq=ok+cl['mismo flujo']
    print(f'{ok}/{tot} códigos idénticos = {100*ok/max(tot,1):.2f}%; con el mismo flujo {eq} = {100*eq/max(tot,1):.2f}%',dict(cl))
