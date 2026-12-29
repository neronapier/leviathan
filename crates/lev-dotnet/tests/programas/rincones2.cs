using System;
using System.Collections;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Text;
using System.Threading;
using System.Threading.Tasks;

namespace Muestras.Rincones2;

static class T
{
    static readonly StringBuilder t = new();
    public static T1 M<T1>(string s, T1 v) { t.Append(s); return v; }
    public static void P(string s) => t.Append(s).Append(' ');
    public static string V() { var s = t.ToString(); t.Clear(); return s; }
}

interface IForma { string Nombre => "forma"; int Lados { get; } static virtual int Total => 0; static abstract string Clase(int n); string Texto() => Nombre + Lados; }
interface IOtra { string Nombre { get; } void Haz(); }
readonly struct Cuadro : IForma, IOtra, IEquatable<Cuadro>
{
    readonly int l; public Cuadro(int l) => this.l = l;
    public int Lados => 4 + l; string IOtra.Nombre => "otra" + l; void IOtra.Haz() => T.P("haz" + l); public static string Clase(int n) => "C" + n;
    public bool Equals(Cuadro o) => l == o.l; public override bool Equals(object? o) => o is Cuadro c && Equals(c); public override int GetHashCode() => l;
    public static bool operator ==(Cuadro a, Cuadro b) => a.Equals(b); public static bool operator !=(Cuadro a, Cuadro b) => !(a == b);
}
struct Tri : IForma { public int n; public int Lados => ++n; public static string Clase(int n) => "T"; public static int Total => 3; }

readonly struct Logico
{
    public readonly int v; public Logico(int v) => this.v = v;
    public static bool operator true(Logico a) { T.P("t" + a.v); return a.v > 0; } public static bool operator false(Logico a) { T.P("f" + a.v); return a.v <= 0; }
    public static Logico operator &(Logico a, Logico b) => new(Math.Min(a.v, b.v)); public static Logico operator |(Logico a, Logico b) => new(Math.Max(a.v, b.v)); public static Logico operator !(Logico a) => new(-a.v);
    public static implicit operator Logico(int v) => new(v); public static explicit operator int(Logico a) => a.v; public static explicit operator long(Logico a) => a.v + 1000L;
    public static Logico operator ++(Logico a) => new(a.v + 1); public static Logico operator +(Logico a, int b) => new(a.v + b); public static Logico operator -(Logico a) => new(-a.v);
}

record Persona(string Nombre, int Edad) { public string? Nota { get; init; } protected virtual string Extra => "x"; }
sealed record Alumno(string Nombre, int Edad, double Media) : Persona(Nombre, Edad) { protected override string Extra => "y"; public List<int> Notas = new(); }
record struct Par<A, B>(A Uno, B Dos) where A : notnull;

class Contador : IEnumerable<int>, IDisposable
{
    int[] d = { 5, 6, 7 }; public int Accesos; readonly string n; public Contador(string n = "k") => this.n = n;
    public int this[int i] { get { Accesos++; T.P("g" + i); return d[i]; } set { T.P("s" + i); d[i] = value; } }
    public int Prop { get { T.P("gp"); return d[0]; } set { T.P("sp"); d[0] = value; } }
    public ref int Ref(int i) { T.P("r" + i); return ref d[i]; }
    public IEnumerator<int> GetEnumerator() { try { foreach (var x in d) yield return x; } finally { T.P("fin" + n); } }
    IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();
    public void Dispose() => T.P("disp" + n);
}
ref struct Cursor { int i; readonly int n; public Cursor(int n) { this.n = n; i = 0; } public int Current => i; public bool MoveNext() => ++i <= n; public void Dispose() => T.P("cur"); public readonly Cursor GetEnumerator() => this; }
class Generica<X> { public static int N; public static X? Def; public class Dentro<Y> { public (X?, Y?) Par; public string Q => typeof(X).Name + typeof(Y).Name + N; } static Generica() { N = typeof(X).Name.Length; } }

static class Programa
{
    static int campo = 3;
    static string Compuestas()
    {
        var c = new Contador(); int i = 0;
        c[i++] += 10; c[i++]++; ++c[i]; c.Prop *= 2; int a = c[T.M("i", 1)]++; int b = ++c.Prop; c.Ref(2) += c.Ref(1); c[0] = c[1] = 4;
        long l = 5; l <<= 33; l |= 1; uint u = 1u << 31; u >>= 35; int s = -17; s >>= 2; s %= 3; byte y = 250; y += 10; y++; short h = (short)-y; h -= 1; char ch = 'a'; ch += (char)2; ch++;
        string? z = null; z += "a"; z += 'b'; z += 1 + 2; z += null; z += 1.5m; var arr = new[] { "p", null }; arr[1] += "q"; double d = 7; d /= 2; d -= .25; float f = 1; f += 0.1f; decimal m = 1.10m; m *= 3; m++;
        return FormattableString.Invariant($"{i} {a} {b} {c.Sum()} {c.Accesos} {l} {u} {s} {y} {h} {ch} {z} {arr[1]} {d} {f} {m} {T.V()}");
    }
    static string Usuario()
    {
        Logico a = 3, b = -2; string r = "";
        if (a && b) r += "1"; else r += "2"; if (a || b) r += "3"; if (!(a && b)) r += "4"; r += a ? "5" : "6"; var c = a++; var d = ++b; r += (int)c + "" + (int)d + (long)a + (int)(-a); while (b) { b = 0; } a += 5; r += a.v; int? n = 4; Logico? q = n; r += q?.v;
        return r + T.V();
    }
    static string Anulables(int? a, int? b, bool? p, bool? q)
        => $"{a + b}|{a * 2}|{-a}|{a > b}|{a == b}|{a != b}|{p & q}|{p | q}|{!p}|{a ?? b ?? 7}|{(p ?? false ? 1 : 2)}|{(a == 3 ? "t" : "f")}|{(a.HasValue && b is int x ? x : -1)}|{(long?)a + 1L}|{a?.ToString() ?? "n"}|{(p == true)}|{(p != true)}|{a ^ b}|{(byte?)a}|{Math.Max(a ?? 0, b.GetValueOrDefault(9))}";
    static string Cadenas(char c, object? o, string? s) => c + "a" + 1 + 2 + (char)(c + 1) + o + s + (c + 1) + ('a' + 'b') + $"{c,3}|{12,-4}|{3.14159:F2}|{{x}}|{(o is null ? "nulo" : "no")}" + (1 + 2 + "z" + 1 + 2) + s?.Length + @"\n""q""" + "\t\u0001\\";
    static int Saltos(int n)
    {
        int r = 0;
        switch (n) { case 0: r = 1; goto case 2; case 1: r = 5; break; case 2: r += 10; if (r > 10) goto default; break; case 100: case 200: return -n; case int.MinValue: r = 77; break; default: r += 100; break; }
        switch ((long)n * 10_000_000_000) { case 10_000_000_000: r++; break; case -5: r--; break; case 20_000_000_000: r += 2; break; }
        for (int i = 0, j = 10; i < j; i += 2, j--) { if (i == 4) continue; for (; ; ) { if (++r % 3 == 0) break; if (r > 1000) goto fin; } r += j; }
    fin: return r;
    }
    static int Retornos(int n) { int x = n; try { if (n == 0) return x; x++; return x++; } finally { x += 100; campo += x; T.P("x" + x); } }
    static int Anidados(string s) { try { try { return int.Parse(s); } catch (FormatException) when (T.M("w", s.Length) == 1) { return -1; } finally { T.P("f1"); } } catch (Exception e) when (e is FormatException or OverflowException) { T.P(e.GetType().Name); try { throw; } catch (OverflowException) { return -3; } catch { return -2; } } finally { T.P("f2"); } }
    static async Task<string> Espera(int n)
    {
        var sb = new StringBuilder(); object cierre = new();
        for (int i = 0; i < n; i++) { try { await Task.Yield(); if (i == 1) throw new IOException("io" + i); sb.Append(await Suma(i, await Suma(i, 1))); } catch (IOException e) when (e.Message.EndsWith('1')) { await Task.Delay(1); sb.Append(e.Message); continue; } finally { await Task.Yield(); sb.Append('f'); } }
        lock (cierre) sb.Append('L'); await using (var m = new Asin()) { sb.Append(m.Id); } await foreach (var x in Flujo(3)) { if (x == 2) break; sb.Append(x); }
        Func<int, Task<int>> g = async k => { await Task.Yield(); return k * n; }; int? q = n > 2 ? await g(2) : null; sb.Append(q); var ts = await Task.WhenAll(Enumerable.Range(0, 3).Select(async z => { await Task.Yield(); return z * z; })); var (a, b) = (await g(1), await g(3)); return sb.Append(string.Join("", ts)).Append(a + b).ToString() + (n > 100 ? await g(1) : 0);
    }
    static async ValueTask<int> Suma(int a, int b) { if (a > 0) await Task.Yield(); return a + b; }
    class Asin : IAsyncDisposable { public int Id = 9; public async ValueTask DisposeAsync() { await Task.Yield(); T.P("ad"); } }
    static async IAsyncEnumerable<int> Flujo(int n, [EnumeratorCancellation] CancellationToken ct = default) { try { for (int i = 1; i <= n; i++) { await Task.Yield(); yield return i; } } finally { T.P("fl"); } }
    static string Recorridos()
    {
        var sb = new StringBuilder(); using var c1 = new Contador("1"); using (var c2 = new Contador("2")) { foreach (var x in c2) { if (x == 6) break; sb.Append(x); } }
        foreach (var x in new Cursor(3)) sb.Append(x); foreach (char ch in "añb") sb.Append((int)ch); foreach (var (k, v) in new Dictionary<string, int> { ["a"] = 1, ["b"] = 2 }) sb.Append(k + v); foreach (object o in new ArrayList { 1, "s" }) sb.Append(o); var mm = new int[2, 3]; mm[1, 2] = 5; foreach (int q in mm) sb.Append(q); int[][] j = { new[] { 1 }, new[] { 2, 3 } }; sb.Append(j[1][^1]).Append(string.Join("", j[1][..1])); Span<int> sp = stackalloc int[] { 3, 4, 5 }; foreach (ref var z in sp) z *= 2; sb.Append(sp[1..].Length + sp[^1]);
        IDisposable? nada = null; using (nada) sb.Append('u'); return sb.ToString();
    }
    static string Forma<F>(F f) where F : IForma => f.Nombre + f.Lados + f.Lados + F.Clase(2) + F.Total + f.Texto();
    static string Registros()
    {
        var a = new Alumno("Pérez", 20, 7.5) { Nota = "n" }; Persona p = a with { Edad = 21 }; var q = p with { Nota = null }; var r = new Par<string, int?>("u", null); var r2 = r with { Dos = 4 }; var (uno, dos) = r2; var ((x, y), w) = ((1, "b"), 2.5m);
        return FormattableString.Invariant($"{p.Nombre}{p.Edad}{p.Nota}{p == a}{a == a with { }}{q.Nota ?? "0"}{r}{r2 == r}{uno}{dos}{x}{y}{w}{(1, 2L) == (1L, 2)}{p is Alumno { Media: > 7, Edad: 21 or 22 }}{q is { Nota: null, Nombre: ['P', ..] }}");
    }
    static string Lambdas(int n)
    {
        int campo = 1; Func<int, Func<int, int>> f = a => b => a * b + campo + Programa.campo; Action s = () => { campo++; Programa.campo--; }; s(); s(); int Local(int k) => k <= 1 ? 1 : k * Local(k - 1) + n; static int Est(int k) => k + 1; Action? m = null; m += s; m += () => T.P("m"); m -= s; m?.Invoke(); Predicate<string> pr = string.IsNullOrEmpty; Func<string, int> it = int.Parse; Comparison<int> cmp = (a, b) => b.CompareTo(a); var l = new List<int> { 1, 3, 2 }; l.Sort(cmp);
        return $"{f(2)(3)} {Local(4)} {Est(1)} {pr("")} {it("12")} {string.Join("", l)} {campo} {string.Join("", from a in l where a > 1 from b in l let c = a * b orderby c descending, a select c)}" + T.V();
    }
    static async Task Main()
    {
        Console.WriteLine(Compuestas()); Console.WriteLine(Usuario());
        foreach (var (a, b, p, q) in new (int?, int?, bool?, bool?)[] { (null, null, null, null), (3, null, true, null), (3, 3, false, true), (null, 5, null, false) }) Console.WriteLine(Anulables(a, b, p, q));
        Console.WriteLine(Cadenas('x', null, null) + Cadenas('9', 5, "s")); foreach (var n in new[] { 0, 1, 2, 3, 100, 200, int.MinValue }) Console.Write(Saltos(n) + " ");
        Console.WriteLine(Retornos(0) + " " + Retornos(5) + " " + campo + T.V()); foreach (var s in new[] { "12", "x", "xy", "99999999999" }) Console.Write(Anidados(s) + T.V() + "; ");
        Console.WriteLine(await Espera(3) + T.V()); Console.WriteLine(Recorridos() + T.V());
        var cu = new Cuadro(2); ((IOtra)cu).Haz(); Console.WriteLine($"{Forma(cu)} {Forma(new Tri())} {((IOtra)cu).Nombre} {cu == new Cuadro(2)} {cu != default} {((IForma)cu).Nombre} {T.V()}");
        Console.WriteLine(Registros()); Console.WriteLine(Lambdas(5)); Console.WriteLine($"{new Generica<int>.Dentro<string>().Q} {Generica<string>.N} {Generica<int>.Def} {new Generica<string>.Dentro<int>().Par}");
    }
}
