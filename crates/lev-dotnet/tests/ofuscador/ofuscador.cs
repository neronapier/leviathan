// Ofuscador de prueba: reescribe un ensamblado propio con las tretas corrientes (nombres ilegales o repetidos y flujo
// con basura) sin cambiar lo que hace. Uso: ofuscador entrada.dll salida.dll ilegales|repetidos|flujo[+…]
using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Text;

static class Ofuscador
{
    static byte[] d = [];
    static MetadataReader r = null!;
    static int md, tamCad, tamBlob;
    static readonly List<byte> cadenas = [];
    static readonly Dictionary<string, int> puestas = [];
    static readonly Random azar = new(20260101);

    static int Cadena(string s)
    {
        if (puestas.TryGetValue(s, out int p)) return p;
        p = cadenas.Count;
        cadenas.AddRange(Encoding.UTF8.GetBytes(s));
        cadenas.Add(0);
        if (tamCad == 2 && cadenas.Count > 0xFFFF) throw new Exception("tabla de cadenas demasiado grande");
        return puestas[s] = p;
    }
    static void Poner(int p, int tam, int v)
    {
        if (tam == 2) BinaryPrimitives.WriteUInt16LittleEndian(d.AsSpan(p), (ushort)v);
        else BinaryPrimitives.WriteInt32LittleEndian(d.AsSpan(p), v);
    }
    static int Fila(TableIndex t, int fila) => md + r.GetTableMetadataOffset(t) + (fila - 1) * r.GetTableRowSize(t);

    static string Raro(int n) => (n % 12) switch
    {
        0 => new string('\u200b', n / 12 + 1),
        1 => n + "x",
        2 => "a-b " + n,
        3 => "<>" + n,
        4 => new string(' ', n / 12 + 1),
        5 => "\n" + n,
        6 => "x.y." + n,
        7 => "{" + n + "}",
        8 => new string('\u0001', n / 12 + 1),
        9 => new[] { "int", "class", "return", "this", "_", "var", "value", "Main" }.ElementAtOrDefault(n / 12) ?? "é\u0301" + n,
        10 => "/*" + n + "\"",
        _ => "\u202e" + n,
    };

    static int Main(string[] a)
    {
        byte[] original = File.ReadAllBytes(a[0]);
        d = (byte[])original.Clone();
        var pe = new PEReader(new MemoryStream(original));
        r = pe.GetMetadataReader();
        md = pe.PEHeaders.MetadataStartOffset;
        int tamMeta = pe.PEHeaders.MetadataSize;
        tamCad = r.GetHeapSize(HeapIndex.String) >= 0x10000 ? 4 : 2;
        tamBlob = r.GetHeapSize(HeapIndex.Blob) >= 0x10000 ? 4 : 2;
        cadenas.AddRange(original.AsSpan(md + r.GetHeapMetadataOffset(HeapIndex.String), r.GetHeapSize(HeapIndex.String)));
        var cuerpos = new List<byte>();
        if (a[2].Contains("ilegales") || a[2].Contains("repetidos")) Renombrar(Assembly.LoadFrom(Path.GetFullPath(a[0])), a[2].Contains("repetidos"));
        // Todo lo nuevo va al final de la última sección.
        var s = pe.PEHeaders.SectionHeaders;
        int ult = s.Length - 1, cab = pe.PEHeaders.PEHeaderStartOffset + pe.PEHeaders.CoffHeader.SizeOfOptionalHeader + ult * 40;
        int iniArch = d.Length, desfase = s[ult].VirtualAddress - s[ult].PointerToRawData;
        if (a[2].Contains("flujo")) Flujo(pe, cuerpos, iniArch + desfase);
        while (cuerpos.Count % 4 != 0) cuerpos.Add(0);
        while (cadenas.Count % 4 != 0) cadenas.Add(0);
        // Metadatos copiados con la tabla de cadenas nueva detrás.
        byte[] meta = d.AsSpan(md, tamMeta).ToArray();
        int p = 16 + BinaryPrimitives.ReadInt32LittleEndian(meta.AsSpan(12)), n = BinaryPrimitives.ReadUInt16LittleEndian(meta.AsSpan(p + 2));
        p += 4;
        for (int i = 0; i < n; i++)
        {
            int q = p + 8;
            while (meta[q] != 0) q++;
            string nom = Encoding.ASCII.GetString(meta, p + 8, q - p - 8);
            if (nom == "#Strings")
            {
                BinaryPrimitives.WriteInt32LittleEndian(meta.AsSpan(p), meta.Length);
                BinaryPrimitives.WriteInt32LittleEndian(meta.AsSpan(p + 4), cadenas.Count);
            }
            p += 8 + (nom.Length / 4 + 1) * 4;
        }
        var cor = pe.PEHeaders.CorHeaderStartOffset;
        Poner(cor + 8, 4, iniArch + desfase + cuerpos.Count);
        Poner(cor + 12, 4, meta.Length + cadenas.Count);
        var fin = d.Concat(cuerpos).Concat(meta).Concat(cadenas).ToList();
        while (fin.Count % 0x200 != 0) fin.Add(0);
        d = fin.ToArray();
        int tam = d.Length - s[ult].PointerToRawData;
        Poner(cab + 8, 4, tam);
        Poner(cab + 16, 4, tam);
        Poner(pe.PEHeaders.PEHeaderStartOffset + 56, 4, (s[ult].VirtualAddress + tam + 0x1FFF) & ~0x1FFF);
        File.WriteAllBytes(a[1], d);
        return 0;
    }

    static void Renombrar(Assembly asm, bool repetidos)
    {
        // Nombres que ata algo de fuera: redefiniciones, interfaces ajenas, delegados, enumeraciones.
        var fijos = new HashSet<string> { ".ctor", ".cctor", "value__", "<Module>" };
        foreach (var t in asm.GetTypes())
        {
            const BindingFlags todo = BindingFlags.Instance | BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;
            if (t.IsEnum) foreach (var f in t.GetFields()) fijos.Add(f.Name);
            foreach (var m in t.GetMethods(todo))
                if (typeof(Delegate).IsAssignableFrom(t) || m.IsVirtual && m.GetBaseDefinition().DeclaringType!.Assembly != asm) fijos.Add(m.Name);
            if (t.IsInterface) continue;
            foreach (var i in t.GetInterfaces())
            {
                if (i.Assembly == asm) continue;
                foreach (var m in i.GetMethods()) if (t.GetMethods(todo).Any(x => x.Name == m.Name)) fijos.Add(m.Name);
            }
        }
        // Los que se citan por nombre desde el propio ensamblado (miembros de tipos genéricos) deben seguir casando.
        var citados = new HashSet<string>();
        var propias = new List<int>();
        foreach (var h in r.MemberReferences)
        {
            var m = r.GetMemberReference(h);
            bool propia = m.Parent.Kind is HandleKind.TypeDefinition or HandleKind.MethodDefinition;
            if (m.Parent.Kind == HandleKind.TypeSpecification)
            {
                var b = r.GetBlobReader(r.GetTypeSpecification((TypeSpecificationHandle)m.Parent).Signature);
                propia = b.ReadByte() == 0x15 && b.ReadByte() is 0x11 or 0x12 && b.ReadTypeHandle().Kind == HandleKind.TypeDefinition;
            }
            if (!propia) continue;
            propias.Add(MetadataTokens.GetRowNumber(h));
            citados.Add(r.GetString(m.Name));
        }
        var mapa = new Dictionary<string, string>();
        string Nuevo(string v)
        {
            if (fijos.Contains(v)) return v;
            if (!mapa.TryGetValue(v, out var n)) mapa[v] = n = Raro(mapa.Count);
            return n;
        }
        string De(string v, bool libre) => repetidos && libre && !fijos.Contains(v) && !citados.Contains(v) ? "a" : Nuevo(v);
        foreach (var h in r.TypeDefinitions)
        {
            var t = r.GetTypeDefinition(h);
            string n = r.GetString(t.Name);
            if (n == "<Module>") continue;
            int f = Fila(TableIndex.TypeDef, MetadataTokens.GetRowNumber(h));
            Poner(f + 4, tamCad, Cadena(repetidos ? "a" : Nuevo("tipo " + n)));
            Poner(f + 4 + tamCad, tamCad, repetidos ? 0 : t.Namespace.IsNil ? 0 : Cadena("1 b.\u200b"));
        }
        for (int i = 1; i <= r.GetTableRowCount(TableIndex.Field); i++)
            Poner(Fila(TableIndex.Field, i) + 2, tamCad, Cadena(De(r.GetString(r.GetFieldDefinition(MetadataTokens.FieldDefinitionHandle(i)).Name), true)));
        for (int i = 1; i <= r.GetTableRowCount(TableIndex.MethodDef); i++)
        {
            var m = r.GetMethodDefinition(MetadataTokens.MethodDefinitionHandle(i));
            Poner(Fila(TableIndex.MethodDef, i) + 8, tamCad, Cadena(De(r.GetString(m.Name), (m.Attributes & MethodAttributes.Virtual) == 0)));
        }
        foreach (int i in propias)
        {
            var m = r.GetMemberReference(MetadataTokens.MemberReferenceHandle(i));
            Poner(Fila(TableIndex.MemberRef, i) + r.GetTableRowSize(TableIndex.MemberRef) - tamBlob - tamCad, tamCad, Cadena(Nuevo(r.GetString(m.Name))));
        }
        foreach (var (t, col) in new[] { (TableIndex.Param, 4), (TableIndex.Property, 2), (TableIndex.Event, 2), (TableIndex.GenericParam, -1) })
            for (int i = 1; i <= r.GetTableRowCount(t); i++)
                Poner(Fila(t, i) + (col < 0 ? r.GetTableRowSize(t) - tamCad : col), tamCad, Cadena(repetidos ? "a" : Raro(1000 + i)));
    }

    static readonly OpCode[] uno = new OpCode[256], dos = new OpCode[256];

    static void Flujo(PEReader pe, List<byte> sal, int rva)
    {
        foreach (var c in typeof(OpCodes).GetFields(BindingFlags.Public | BindingFlags.Static))
        {
            var o = (OpCode)c.GetValue(null)!;
            if (o.Size == 1) uno[(byte)o.Value] = o; else dos[(byte)o.Value] = o;
        }
        for (int i = 1; i <= r.GetTableRowCount(TableIndex.MethodDef); i++)
        {
            var m = r.GetMethodDefinition(MetadataTokens.MethodDefinitionHandle(i));
            if (m.RelativeVirtualAddress == 0) continue;
            var b = pe.GetMethodBody(m.RelativeVirtualAddress);
            byte[] il = b.GetILBytes()!;
            bool eh = b.ExceptionRegions.Length > 0;
            byte[] cod = eh ? il : Barajar(il);
            // Predicado opaco y salto por encima de basura; la rama falsa entra de otro modo en el mismo código.
            int x = azar.Next(3, 90), y = azar.Next(3, 90);
            var pre = new List<byte> { 0x20 };
            pre.AddRange(BitConverter.GetBytes(x));
            pre.Add(0x20);
            pre.AddRange(BitConverter.GetBytes(y));
            pre.AddRange([0x5A, 0x20]);
            pre.AddRange(BitConverter.GetBytes(x * y));
            byte[] basura = [0x26, 0x26, 0x58, 0x25, 0x14, 0x7A];
            pre.AddRange([0x59, 0x2C, (byte)(basura.Length + 2), 0x2B, (byte)basura.Length]);
            pre.AddRange(basura);
            var todo = pre.Concat(cod).Concat(new byte[] { 0x26, 0x17, 0x58, 0x2B, 0xFB }).ToArray();
            while (sal.Count % 4 != 0) sal.Add(0);
            Poner(Fila(TableIndex.MethodDef, i), 4, rva + sal.Count);
            int band = 0x3003 | (eh ? 8 : 0) | (b.LocalVariablesInitialized ? 0x10 : 0);
            sal.AddRange(BitConverter.GetBytes((ushort)band));
            sal.AddRange(BitConverter.GetBytes((ushort)(b.MaxStack + 4)));
            sal.AddRange(BitConverter.GetBytes(todo.Length));
            sal.AddRange(BitConverter.GetBytes(b.LocalSignature.IsNil ? 0 : MetadataTokens.GetToken(b.LocalSignature)));
            sal.AddRange(todo);
            if (!eh) continue;
            while (sal.Count % 4 != 0) sal.Add(0);
            sal.AddRange(BitConverter.GetBytes(0x41 | (4 + 24 * b.ExceptionRegions.Length) << 8));
            foreach (var e in b.ExceptionRegions)
                foreach (int v in new[] { (int)e.Kind, e.TryOffset + pre.Count, e.TryLength, e.HandlerOffset + pre.Count, e.HandlerLength,
                    e.Kind == ExceptionRegionKind.Filter ? e.FilterOffset + pre.Count : e.CatchType.IsNil ? 0 : MetadataTokens.GetToken(e.CatchType) })
                    sal.AddRange(BitConverter.GetBytes(v));
        }
    }

    // Trozos en desorden unidos por saltos.
    static byte[] Barajar(byte[] il)
    {
        var ins = new List<(int Pos, OpCode Op, byte[] Arg, int[] Dest)>();
        for (int p = 0; p < il.Length;)
        {
            int ini = p;
            var o = il[p] == 0xFE ? dos[il[++p]] : uno[il[p]];
            p++;
            int n = o.OperandType switch
            {
                OperandType.InlineNone => 0,
                OperandType.ShortInlineBrTarget or OperandType.ShortInlineI or OperandType.ShortInlineVar => 1,
                OperandType.InlineVar => 2,
                OperandType.InlineI8 or OperandType.InlineR => 8,
                OperandType.InlineSwitch => 4 + 4 * BitConverter.ToInt32(il, p),
                _ => 4,
            };
            byte[] arg = il[p..(p + n)];
            p += n;
            int[] dest = o.OperandType switch
            {
                OperandType.ShortInlineBrTarget => [p + (sbyte)arg[0]],
                OperandType.InlineBrTarget => [p + BitConverter.ToInt32(arg)],
                OperandType.InlineSwitch => Enumerable.Range(1, n / 4 - 1).Select(k => p + BitConverter.ToInt32(arg, 4 * k)).ToArray(),
                _ => [],
            };
            // Los saltos cortos pasan a largos: 0x2B..0x37 → 0x38..0x44.
            if (o.OperandType == OperandType.ShortInlineBrTarget) o = uno[o.Value + 13];
            ins.Add((ini, o, arg, dest));
        }
        var trozos = new List<List<int>> { new() };
        for (int i = 0; i < ins.Count; i++)
        {
            trozos[^1].Add(i);
            bool unido = ins[i].Op.OpCodeType == OpCodeType.Prefix || i > 0 && ins[i - 1].Op == OpCodes.Tailcall;
            if (!unido && i + 1 < ins.Count && azar.Next(5) == 0) trozos.Add(new());
        }
        var orden = trozos.OrderBy(_ => azar.Next()).ToList();
        var sal = new List<byte>();
        var donde = new Dictionary<int, int>();
        var saltos = new List<(int En, int Fin, int Dest)>();
        void Br(int dest) { sal.Add(0x38); saltos.Add((sal.Count, sal.Count + 4, dest)); sal.AddRange(new byte[4]); }
        Br(0);
        foreach (var t in orden)
        {
            foreach (int i in t)
            {
                var (pos, op, arg, dest) = ins[i];
                donde[pos] = sal.Count;
                if (op.Size == 2) sal.Add(0xFE);
                sal.Add((byte)op.Value);
                if (dest.Length == 0 && op.OperandType != OperandType.InlineSwitch) { sal.AddRange(arg); continue; }
                if (op.OperandType == OperandType.InlineSwitch) sal.AddRange(BitConverter.GetBytes(dest.Length));
                int fin = sal.Count + 4 * dest.Length;
                foreach (int x in dest) { saltos.Add((sal.Count, fin, x)); sal.AddRange(new byte[4]); }
            }
            var u = ins[t[^1]].Op.FlowControl;
            if (u is not (FlowControl.Branch or FlowControl.Return or FlowControl.Throw)) Br(ins[t[^1] + 1].Pos);
        }
        byte[] res = sal.ToArray();
        foreach (var (en, fin, dest) in saltos) BinaryPrimitives.WriteInt32LittleEndian(res.AsSpan(en), donde[dest] - fin);
        return res;
    }
}
