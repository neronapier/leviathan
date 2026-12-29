"""Compila (sin ejecutar) los .py de una carpeta a .pyc. Uso: compilar.py origen destino"""
import sys,os,marshal,importlib.util,warnings,concurrent.futures as cf
warnings.simplefilter('ignore')
def uno(a):
    f,rel,dst=a
    try:
        s=open(f,'rb').read(); c=compile(s,rel,'exec',dont_inherit=True)
    except Exception: return None
    n=rel.replace('/','__')[:-3]
    open(f'{dst}/{n}.pyc','wb').write(importlib.util.MAGIC_NUMBER+b'\0'*12+marshal.dumps(c))
    return n
if __name__=='__main__':
    o,dst=sys.argv[1:3]; os.makedirs(dst,exist_ok=True); l=[]
    for r,d,fs in os.walk(o):
        d[:]=[x for x in d if x not in('__pycache__','site-packages','lib2to3_tests')]
        l+=[(os.path.join(r,f),os.path.relpath(os.path.join(r,f),o),dst) for f in fs if f.endswith('.py')]
    with cf.ProcessPoolExecutor(12) as p: ns=[n for n in p.map(uno,sorted(l),chunksize=20) if n]
    open(dst+'/lista.txt','w').write(''.join(f'{dst}/{n}.pyc\t{n}.py\n' for n in ns)); print(len(ns),'módulos')
