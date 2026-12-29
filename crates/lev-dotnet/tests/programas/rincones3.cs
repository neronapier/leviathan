using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Diagnostics.CodeAnalysis;
using System.Globalization;
using System.Linq;
using System.Linq.Expressions;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Text;
using System.Threading.Tasks;

namespace Muestras.Rincones3;

enum Nivel : short { Bajo = -1, Medio, Alto = 300 }
[Flags] enum Permiso : ulong { No, Leer = 1, Escribir = 2, Todo = ulong.MaxValue }
delegate TR Conv<in TA, out TR>(TA a, params int[] otros);
class Servicio(string nombre, int nivel = 2)
{
    int usos; public required string Clave { get; init; } public string Nombre => nombre + nivel; public int Usa() { nivel++; return ++usos * nivel; }
    public event EventHandler<int>? Cambio; public void Avisa(int n) { Cambio?.Invoke(this, n); } public int this[int a, string b = "zz"] => a + b.Length + usos;
    public virtual TV Eco<TV>(TV v) where TV : notnull => v; protected internal static readonly Dictionary<string, int[]> Mapa = new() { ["a"] = [1, 2], ["b"] = [.. new[] { 3 }, 4] };
}
class Hijo : Servicio { [SetsRequiredMembers] public Hijo() : base("hijo") { Clave = "c"; } public override TV Eco<TV>(TV v) => base.Eco(v is int i ? (TV)(object)(i + 1) : v); }
[InlineArray(4)] struct Cuatro { int e; }
[StructLayout(LayoutKind.Explicit)] struct Union { [FieldOffset(0)] public float F; [FieldOffset(0)] public uint U; [FieldOffset(4)] public byte B; }
unsafe struct Bufer { public fixed byte Datos[8]; public int N; }
ref struct Vista(ref int r) { public ref int R = ref r; public Span<int> S; }
class Nodo<TK> where TK : IComparable<TK> { public TK Valor = default!; public Nodo<TK>? Izq, Der; public IEnumerable<TK> Orden() { if (Izq != null) foreach (var x in Izq.Orden()) yield return x; yield return Valor; if (Der is { } d) foreach (var x in d.Orden()) yield return x; } public void Mete(TK v) { ref var h = ref (v.CompareTo(Valor) < 0 ? ref Izq : ref Der); if (h is null) h = new() { Valor = v }; else h.Mete(v); } }
static class Ext { public static string Une<X>(this IEnumerable<X> x, string s = ",") => string.Join(s, x); public static ref int Mayor(this int[] v) { int k = 0; for (int i = 1; i < v.Length; i++) if (v[i] > v[k]) k = i; return ref v[k]; } }

static class Programa
{
    const ulong Grande = 0xFFFF_0000_1234_5678; const float Cota = float.MaxValue; const string Raro = "ñ\u2028😀\0\"\r"; static volatile int vol = 1; [ThreadStatic] static int hilo;
    static string I(FormattableString f) => f.ToString(CultureInfo.InvariantCulture);
    static string Enums(Nivel n, Permiso p) { object o = n; Enum e = p; short s = (short)n; return $"{n} {o} {e} {(int)n} {s + 1} {n + 1} {n - Nivel.Bajo} {n > Nivel.Medio} {p.HasFlag(Permiso.Leer)} {p | Permiso.Escribir} {~p} {(p & Permiso.Leer) != 0} {o is Nivel} {(Nivel)300} {(object)(Nivel)5} {n switch { Nivel.Bajo => 'b', Nivel.Alto => 'a', _ => 'm' }} {n.GetHashCode() == ((short)n).GetHashCode()} {default(Permiso)}"; }
    static string Cajas(byte b, char c, bool z) { object[] v = { b, c, z, (short)b, (long)c, 'x' + 1, b == 5, (int?)null!, (int?)b, 1u, 2L, 3f, 4d, 5m, (sbyte)-1, (Half)1, (nint)7, "s"[0], default(DateTime).Year, z ? b : c, z ? 1 : 2L, (z ? 1 : (int?)null)! }; return v.Select(x => x is null ? "nul" : x.GetType().Name + Convert.ToString(x, CultureInfo.InvariantCulture)).Une(" "); }
    static string Literales() => I($"{Grande} {Cota} {double.Epsilon} {-0.0} {1 / -0.0} {double.NaN} {float.NegativeInfinity} {decimal.MaxValue} {0.1f + 0.2f} {0.1 + 0.2} {long.MinValue} {int.MinValue} {1e100} {1e-7f} {123456789012345678m / 7} {0.00m} {'\''} {(int)'\\'} {Raro.Length} {string.Concat(Raro.Select(c => (int)c + ".")) } {nameof(Programa.Literales)} {uint.MaxValue} {-1L} {(byte)255}");
    static string Rangos(int[] v, string s, List<int> l) { var (a, _, b) = (v[^2], 0, v[1..^1].Length); Index i = ^1; Range r = ..2; return $"{a}{b}{v[i]}{v[r].Length}{s[1..]}{s[^1]}{s[..^1]}{l[^1]}{v is [1, .., var u] && u > 3}{v is [_, 2 or 3, ..]}{s is ['a', .. var m, _] && m.Length > 0}{(v is [> 0, .. { Length: 3 } w, _] ? w[1] : -1)}"; }
    static unsafe string Punteros(byte[] d) { long t = 0; fixed (byte* p = d) { for (byte* q = p; q < p + d.Length; q++) t += *q; *(int*)p = 0x01020304; t += p[1] + *(p + 2) + ((short*)p)[1]; } Bufer f; f.N = 3; for (int i = 0; i < 8; i++) f.Datos[i] = (byte)(i * f.N); Bufer* pf = &f; pf->Datos[2]++; int* pila = stackalloc int[3] { 7, 8, 9 }; var u = new Union { F = 1.5f, B = 9 }; fixed (char* pc = "hola") t += pc[1]; return $"{t} {f.Datos[7]} {pf->Datos[2]} {pila[2] - *pila} {sizeof(Bufer)} {u.U:x} {u.B} {(int)(&pila[2] - pila)} {d[0]}"; }
    static string Referencias() { int[] v = { 3, 9, 4 }; v.Mayor() = 1; ref int r = ref v[0]; r += 5; r = ref v[2]; r *= 2; int x = 5; var vi = new Vista(ref x) { S = v }; vi.R++; vi.S[1]--; Cuatro c = default; for (int i = 0; i < 4; i++) c[i] = i * i; int s = 0; foreach (var q in c) s += q; Span<int> sp = c; scoped ref readonly int ro = ref sp[3]; return $"{v.Une()} {x} {s} {sp.Length} {ro}"; }
    static string Cierres() { var a = new List<Action>(); var log = new StringBuilder(); int fuera = 0; for (int i = 0; i < 2; i++) { int d = i * 10; for (int j = 0; j < 2; j++) { int e = j; a.Add(() => { d++; e += d; fuera += e; log.Append(d).Append(e).Append(i).Append(' '); }); } } foreach (var x in a) { x(); x(); } int Cuenta(ref int k) { return k += fuera; } int z = 1; Cuenta(ref z); Func<int, Func<int>> g = p => () => p++ + z; var h = g(3); return $"{log}{fuera} {z} {h()}{h()}{g(1)()}"; }
    static string Arboles() { int n = 4; Expression<Func<int, int>> e = x => x * n + 1; Expression<Func<string, bool>> f = s => s.Length > 2 && s.StartsWith("a"); return $"{e.Compile()(3)} {f.Body.NodeType} {f.Compile()("abc")} {((BinaryExpression)e.Body).Right}"; }
    static string Dinamico(dynamic d) { dynamic r = d + 1; string s = d.ToString(); return r.ToString() + s + (r > 3 ? "m" : "n"); }
    static string Anonimos() { var v = new[] { new { A = 1, B = "x" }, new { A = 2, B = "y" } }; var q = from x in v join y in new[] { 1, 2, 2 } on x.A equals y into g let c = g.Count() where c > 0 orderby x.B descending select new { x.A, c, T = (x.B, c) }; return q.Une() + v.GroupBy(x => x.A % 2 == 0, x => x.B).Select(g => g.Key + g.Une()).Une() + v.Aggregate(0, (s, x) => s + x.A) + v.ToDictionary(x => x.B)["y"].A + new { v[0].A }.Equals(new { A = 1 }); }
    static IEnumerable<(int n, string s)> Itera(int n) { int i = 0; try { while (true) { if (i >= n) yield break; string s; try { s = (10 / (i - 1)).ToString(); } catch (DivideByZeroException) when (i == 1) { s = "div"; } switch (i % 3) { case 0: yield return (i, s); goto default; case 1: yield return (-i, s); break; default: yield return (i * 100, "d"); break; } i++; } } finally { hilo += 7; } }
    static async Task<int> Tareas(int n) { int t = 0; try { try { await Task.Delay(1); if (n == 2) throw new InvalidOperationException("dos"); t += await Task.Run(() => n * 3); } finally { t++; await Task.Yield(); t *= 2; } } catch (InvalidOperationException e) { await Task.Yield(); t += e.Message.Length; if (n == 2) return t; throw; } int[] v = { 1, 2 }; v[await Id(1)] += await Id(5); t += v[1]; for (var i = 0; await Id(i) < 3; i++) t += i; do { t++; } while (await Id(t) % 7 != 0); return t + (await Id(1) > 0 && await Id(0) == 0 ? await Id(10) : 20); }
    static async Task<int> Id(int x) { if (x % 2 == 1) await Task.Yield(); return x; }
    static int Sin(uint a, ulong b, ushort c, int d) { int r = 0; if (a > 0x80000000) r |= 1; if (b > long.MaxValue) r |= 2; if (a / 3 > 100) r |= 4; if (c >> 1 > 5) r |= 8; if ((uint)d > a) r |= 16; if (d < a) r |= 32; if ((ulong)d % 10 == b % 10) r |= 64; for (uint i = 3; i-- > 0;) r += 128; if (unchecked((int)a) < 0) r |= 1024; return r + (int)(a >> 30) + (int)(b >> 62) + d / 2 + d % 2 + (d >> 1); }
    static async Task Main()
    {
        foreach (var n in new[] { Nivel.Bajo, Nivel.Medio, Nivel.Alto }) Console.WriteLine(Enums(n, (Permiso)(ulong)(n + 1)));
        Console.WriteLine(Cajas(5, 'c', true)); Console.WriteLine(Cajas(200, '0', false)); Console.WriteLine(Literales()); Console.WriteLine(Rangos(new[] { 1, 2, 3, 4, 5 }, "abc", new() { 7, 8 }));
        Console.WriteLine(Punteros(new byte[] { 1, 2, 3, 4, 250 })); Console.WriteLine(Referencias()); Console.WriteLine(Cierres()); Console.WriteLine(Arboles()); Console.WriteLine(Dinamico(3) + Dinamico(2.5m)); Console.WriteLine(Anonimos());
        Console.WriteLine(Itera(5).Une() + hilo); Console.WriteLine($"{await Tareas(1)} {await Tareas(2)} {await Tareas(5)}"); Console.WriteLine($"{Sin(3_000_000_000, ulong.MaxValue - 5, 12, -7)} {Sin(5, 13, 3, 3)}");
        var s = new Servicio("sv") { Clave = "k" }; int suma = 0; EventHandler<int> h = (_, k) => suma += k; s.Cambio += h; s.Avisa(4); s.Cambio -= h; s.Avisa(9); Console.WriteLine($"{s.Usa()}{s.Usa()}{s.Nombre}{s.Clave}{suma}{s[1]}{s[2, "abc"]}{new Hijo().Eco(4)}{new Hijo().Eco("e")}{new Hijo().Clave}{Servicio.Mapa["b"].Une()}");
        var raiz = new Nodo<string> { Valor = "m" }; foreach (var x in "q c z a".Split(' ')) raiz.Mete(x); Console.WriteLine(raiz.Orden().Une()); Conv<object, string> cv = (a, o) => a + o.Une("-"); Conv<string, object> cw = cv; Console.WriteLine(cw("p", 1, 2) + "" + cw("q")); ImmutableArray<int> im = [1, .. new[] { 2, 3 }]; ReadOnlySpan<char> rs = "xyz"; Console.WriteLine(im.Une() + rs[1] + rs.Length + (rs is "xyz") + vol++ + vol);
    }
}
