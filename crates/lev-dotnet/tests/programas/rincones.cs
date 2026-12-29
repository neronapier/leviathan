using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;

namespace Muestras.Rincones;

// Miembros con nombre de palabra reservada, tapados por parámetros.
class Reservada
{
    public readonly int @class;
    public int @event;
    public static int @static = 5;
    public Reservada(int @class, int @event) { this.@class = @class; this.@event = @event + @class; }
    public void Cambia(int @event, int @static) { this.@event = @event; Reservada.@static += @static; }
    public Func<int, int> Suma(int @class) => @event => this.@class * 1000 + @class * 100 + this.@event * 10 + @event;
    public override string ToString() => $"{@class}/{@event}/{@static}";
}

class Raiz
{
    public string Rastro = "";
    protected int x = 1;
    public Raiz() { Rastro += "r()"; }
    public Raiz(string s, int n) { Rastro += $"r({s},{n})"; }
    public virtual string Quien(int n) => "raiz" + n;
    public virtual int Valor { get => x; set => x = value; }
}

class Hoja : Raiz
{
    private new readonly int x = 7;
    public Hoja(string s) : base(s ?? throw new ArgumentNullException(nameof(s)), s.Length) { Rastro += "h"; }
    public Hoja(string s, string t) : base(Encoding.UTF8.GetString(Encoding.UTF8.GetBytes(s ?? throw new ArgumentNullException(nameof(s)))), Partir(t, out var resto) + resto) { Rastro += "hh"; }
    public Hoja(IList<string>? v) : this(v?.Count > 0 ? v[0] : "nada") { Rastro += "l"; }
    static int Partir(string t, out int resto) { resto = t.Length % 3; return t.Length / 3 * 10; }
    public override string Quien(int n) => n > 2 ? base.Quien(n) + "+" : "hoja" + n + this.x + base.x;
    public override int Valor { get => base.Valor * 2; set => base.Valor = value + x; }
    public Func<int, string> Padre() => n => base.Quien(n) + Quien(n);
}

// Miembros tapados con `new` y sobrecargas más cercanas.
class Abuelo
{
    public int f = 1; public int G = 2; public string P => "aP"; public event Action? Ev; public void Lanza() => Ev?.Invoke();
    public string M() => "aM"; public virtual string W() => "aW"; public string S(string s) => "aS" + s; protected virtual string V(string s) => "aVs"; protected virtual string V(object s) => "aVo"; public string Vs() => V("") + V(1); public string this[int i] => "a[" + i + "]";
    public virtual string Z(object o) => "aZ"; public override string ToString() => "aT"; public int Campo = 5;
}
class Padre : Abuelo
{
    public new string f = "pf"; public new string P => "pP" + base.P; public new string M() => "pM" + base.M(); public new virtual string W() => "pW" + base.W();
    public string S(object s) => "pS" + s; protected override string V(object s) => "pVo" + V("k"); public new string this[int i] => "p" + base[i]; public string Z(string s) => "pZs"; public override string Z(object o) => "pZ" + base.Z(o);
    public new string ToString() => "pT" + base.ToString(); public new string Campo() => "pC" + base.Campo;
    public string Propios() => $"{f}{base.f}{((Abuelo)this).f}{((Abuelo)this).M()}{((Abuelo)this).W()}{((Abuelo)this).P}";
}
sealed class Nieto : Padre
{
    public override string W() => "nW" + base.W() + ((Abuelo)this).W(); public new int G() => base.G * 10 + ((Abuelo)this).f;
    public Func<string>[] Fs() => new Func<string>[] { M, ((Abuelo)this).M, W, ((Abuelo)this).W, base.ToString, ((object)this).ToString! };
}

struct Punto
{
    public int X, Y;
    public Punto(int x, int y) { X = x; Y = y; }
    public Punto(int x) : this(x, x) { Y++; }
    public int Avanza() => ++X;
    public readonly Punto Con(int y) => this with { Y = y };
}

class Caja
{
    public readonly Punto Fijo = new(1, 2);
    public Punto Movil = new(1, 2);
    public Caja? Dentro;
    public bool Si = true;
    public int? N;
    public Punto P { get; set; }
    public int Lee(ref int r, in int e, out int s) { s = e + r; r *= 2; return s - 1; }
}

enum Color : byte { Rojo, Verde = 5, Azul }
[Flags] enum Marcas : long { Nada = 0, A = 1, B = 2, Alta = 1L << 40 }

static class Programa
{
    static readonly StringBuilder t = new();
    static int M(string s, int v) { t.Append(s); return v; }
    static string V() { var s = t.ToString(); t.Clear(); return s; }

    static string Numeros(int a, long b, byte c, sbyte d, uint e)
    {
        unchecked
        {
            var v = new List<object> {
                a / -1 == 0, (byte)(a * 7), (sbyte)a, (short)b, (uint)a >> 3, a >> 3, a >>> 3, b << 35, c - d, (byte)(c + d), -e, ~c, e * (uint)a,
                (long)(uint)a, (long)a, (ulong)a, (int)e < 0, e > 7u, a > b, (char)(65 + c % 26), c == 200, (int)(double)a, (float)b, a % 7, (e % 7), (double)e, (ulong)b > 5,
                (decimal)a * 1.5m, a ^ c, (a & 0xff) | (c << 8), 1.0f / 3, 1.0 / 3, a == int.MinValue ? 0 : Math.Abs(a),
            };
            return string.Join(",", v.Select(x => FormattableString.Invariant($"{x}")));
        }
    }

    static string Comprobado(int a)
    {
        var s = "";
        try { s += checked(a + 1); } catch (OverflowException) { s += "D1"; }
        try { s += checked((byte)a); } catch (OverflowException) { s += "D2"; }
        try { s += checked((uint)a * 2); } catch (OverflowException) { s += "D3"; }
        try { s += a / (a - a); } catch (DivideByZeroException) { s += "D4"; }
        try { s += checked(-a); } catch (OverflowException) { s += "D5"; }
        return s;
    }

    static string Reales(double x)
        => $"{(x < 1 ? 1 : 0)}{(!(x < 1) ? 1 : 0)}{(x >= 1 ? 1 : 0)}{(!(x >= 1) ? 1 : 0)}{(x == x ? 1 : 0)}{(x != x ? 1 : 0)}{(!(x > 0) || x > 5 ? 1 : 0)}";

    static string Orden()
    {
        var m = new int[4];
        int i = 0;
        m[i++] = i++ * 10 + i;
        m[i] = i = 3;
        m[M("a", 1)] += M("b", 5) * M("c", 2);
        int k = 1;
        k += k++ + ++k;
        int q = M("d", 1) > 0 || M("e", 1) > 0 ? M("f", 3) : M("g", 4);
        bool z = M("h", 0) > 0 & M("i", 1) > 0;
        i = i-- - --i;
        return $"{string.Join(",", m)} {i} {k} {q} {z} {V()}";
    }

    static string Nulos(Caja? c)
    {
        bool a = c?.Dentro?.Si ?? false;
        int n = c?.N.GetValueOrDefault() ?? -1;
        int n2 = (c?.N).GetValueOrDefault();
        bool b = c?.Dentro?.N == null;
        bool d = c?.N > 3;
        bool e = !(c?.N > 3);
        string? s = c?.Dentro?.Dentro?.ToString();
        int? suma = c?.N + 1;
        long? larga = c?.N;
        if (c != null) { c.N ??= 9; c.Dentro ??= new Caja { N = c.N * 2, P = new Punto(4) }; }
        return $"{a} {n} {n2} {b} {d} {e} {s ?? "-"} {suma} {larga} {c?.N} {c?.Dentro?.N} {c?.Dentro?.P.Y}";
    }

    static string Estructuras()
    {
        var c = new Caja();
        c.Fijo.Avanza(); c.Fijo.Avanza(); c.Movil.Avanza(); c.Movil.Avanza();
        var p = c.Movil; p.X = 50; c.P.Avanza();
        ref var r = ref c.Movil; r.Y = 77;
        var l = new List<Punto> { new(3), new(4, 5) }; l[0].Avanza();
        var v = new[] { new Punto(1) }; v[0].Avanza(); v[0].Y -= 5;
        object o = p; ((Punto)o).Avanza();
        var w = p.Con(9) with { X = 8 };
        int a = 4, s1; int s2 = c.Lee(ref a, 3, out s1) + a;
        (int x, int y) = (a, s1); (x, y) = (y, x);
        return $"{c.Fijo.X} {c.Movil.X} {c.Movil.Y} {p.X} {c.P.X} {l[0].X} {v[0].X} {v[0].Y} {((Punto)o).X} {w.X} {w.Y} {s1} {s2} {x} {y}";
    }

    static string Textos(string s) => s switch
    {
        "uno" => "1", "dos" => "2", "tres" => "3", "cuatro" => "4", "cinco" => "5", "seis" => "6", "siete" => "7", "ocho" => "8",
        { Length: > 10 } => "largo", ['x', .., 'z'] => "xz", [] => "vacío", _ => "otro",
    };

    static string Formas(object? o) => o switch
    {
        Color.Verde => "verde", Color c => "color" + (int)c, Marcas.Alta => "alta", Marcas m => m.ToString(),
        (int a, int b) when a == b => "par", (int a, _) => "t" + a, long and (< 0 or > 100) => "L", long l => "l" + l, double.NaN => "nan",
        Punto { X: 1, Y: var y } => "p" + y, string { Length: 0 } => "''", string s and not "no" => s, IEnumerable<int> e => "e" + e.Sum(), null => "null", _ => "?",
    };

    static int Finales(int n, List<string> l)
    {
        for (int i = 0; ; i++)
        {
            try
            {
                try { if (i == n) return i; if (i == 1) continue; if (i == 5) break; l.Add("c" + i); if (i == 3) throw new InvalidOperationException("tres"); }
                finally { l.Add("f" + i); }
            }
            catch (Exception e) when (e.Message.Length == 4 && n > 0) { l.Add(e.Message); }
            finally { l.Add("g"); }
        }
        return -1;
    }

    static IEnumerable<string> Capturas()
    {
        var fs = new List<Func<int>>();
        for (int i = 0; i < 3; i++) { int j = i; fs.Add(() => i * 10 + j++); }
        foreach (var x in new[] { 1, 2 }) fs.Add(() => x);
        foreach (var f in fs) yield return $"{f()}{f()}";
        int n = 0; void Sube(int k) { n += k; if (k > 0) Sube(k - 1); }
        Sube(4); yield return n.ToString();
        try { yield return "dentro"; } finally { t.Append("fin"); }
    }

    static T Mayor<T>(T a, T b) where T : IComparable<T> => a.CompareTo(b) >= 0 ? a : b;
    static string Tipo<T>(T v) => v is int n ? "int" + n : v is string s ? "s" + s : typeof(T).Name + (default(T) == null);
    static string Sobre(object o) => "o"; static string Sobre(long o) => "l"; static string Sobre(int? o) => "i?"; static string Sobre(params int[] o) => "v" + o.Length;

    static void Main()
    {
        var r = new Reservada(3, 4); r.Cambia(8, 2); Console.WriteLine($"{r} {r.Suma(6)(5)}");
        Raiz h = new Hoja("abc"); h.Valor = 5; Console.WriteLine($"{h.Rastro} {h.Quien(1)} {h.Quien(3)} {h.Valor} {((Hoja)h).Padre()(1)}");
        Console.WriteLine(new Hoja("ab", "abcdefgh").Rastro + new Hoja(new[] { "z" }).Rastro + new Hoja((IList<string>?)null).Rastro);
        try { new Hoja(null!, "x"); } catch (ArgumentNullException e) { Console.WriteLine(e.ParamName); }
        var g = new Nieto(); var u = (Abuelo)g; Padre? pn = g;
        Console.WriteLine($"{g.f} {((Abuelo)g).f} {u.G} {g.G()} {g.P} {((Abuelo)g).P} {g.M()} {((Abuelo)g).M()} {g.W()} {((Abuelo)g).W()} {g[1]} {((Abuelo)g)[2]}");
        Console.WriteLine($"{g.S("x")} {((Abuelo)g).S("x")} {g.Z("x")} {((Abuelo)g).Z("x")} {g.Z((object)"x")} {g.ToString()} {((object)g).ToString()} {g.Campo()} {((Abuelo)g).Campo} {g.Propios()} {g.Vs()}");
        Console.WriteLine($"{string.Join(",", g.Fs().Select(x => x()))} {((Abuelo?)pn)?.M()} {pn?.M()} {((Abuelo?)pn)?.f} {pn?.f} {new Func<string>(((Abuelo)g).M)()}");
        foreach (var a in new[] { 0, 1, -1, 300, int.MaxValue, int.MinValue + 1 }) { Console.WriteLine(Numeros(a, a * 3L, (byte)a, (sbyte)a, (uint)a)); Console.WriteLine(Comprobado(a)); }
        Console.WriteLine(Comprobado(int.MinValue));
        foreach (var x in new[] { 0.5, 1, 7, double.NaN }) Console.Write(Reales(x) + " ");
        Console.WriteLine(Orden());
        Console.WriteLine(Nulos(null)); Console.WriteLine(Nulos(new Caja())); Console.WriteLine(Nulos(new Caja { N = 4, Dentro = new Caja { Dentro = new Caja() } }));
        Console.WriteLine(Estructuras());
        Console.WriteLine(string.Join(" ", new[] { "uno", "cinco", "ocho", "", "x..z", "larguísimo texto", "nada" }.Select(Textos)));
        Console.WriteLine(string.Join(" ", new object?[] { Color.Verde, Color.Azul, Marcas.Alta, Marcas.A | Marcas.B, (2, 2), (3, 4), -5L, 50L, double.NaN, new Punto(1, 6), "", "si", "no", new[] { 1, 2 }, null, 'c' }.Select(Formas)));
        foreach (var n in new[] { 0, 2, 4, 9 }) { var l = new List<string>(); Console.WriteLine(Finales(n, l) + ":" + string.Join(",", l)); }
        Console.WriteLine(string.Join(" ", Capturas()) + V());
        Console.WriteLine($"{Mayor("a", "b")} {Mayor(3, 2)} {Tipo(4)} {Tipo("q")} {Tipo(2.5)} {Tipo<object?>(null)} {Sobre(3)} {Sobre((short)3)} {Sobre(3L)} {Sobre('c')} {Sobre((object)3)} {Sobre()} {Sobre(1, 2)} {Sobre((int?)3)}");
    }
}
