using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;
using System.Threading;

namespace Pruebas.Moderno;

public record Persona(string Nombre, int Edad)
{
    public string Apodo { get; init; } = "sin";
    public bool Mayor => Edad >= 18;
}
public sealed record Empleado(string Nombre, int Edad, decimal Sueldo) : Persona(Nombre, Edad);
public readonly record struct Punto(int X, int Y)
{
    public static Punto operator +(Punto a, Punto b) => new(a.X + b.X, a.Y + b.Y);
    public double Norma() => Math.Sqrt(X * X + Y * Y);
}
public abstract class Figura
{
    public abstract double Area { get; }
    public virtual string Describe() => $"{GetType().Name}: {Area:F2}";
}
public class Circulo(double radio) : Figura
{
    public double Radio { get; } = radio;
    public override double Area => Math.PI * Radio * Radio;
}
public class Rect(double ancho, double alto) : Figura
{
    public override double Area => ancho * alto;
    public override string Describe() => "[" + base.Describe() + "]";
}
[Flags] public enum Permisos : byte { Nada = 0, Leer = 1, Escribir = 2, Todo = Leer | Escribir, Otro = 8 }
public enum Color { Rojo, Verde = 5, Azul }

public class Cuenta
{
    public event EventHandler<int> Cambiada;
    private decimal _saldo;
    private readonly Dictionary<string, int> _mapa = new() { ["a"] = 1, ["b"] = 2 };
    public required string Titular { get; init; }
    public decimal Saldo { get => _saldo; private set { if (value < 0) throw new ArgumentOutOfRangeException(nameof(value)); _saldo = value; Cambiada?.Invoke(this, (int)value); } }
    public int this[string k] { get => _mapa.TryGetValue(k, out var v) ? v : -1; set => _mapa[k] = value; }
    public void Ingresar(decimal d) => Saldo += d;
}
public interface IForma<out T> { T Crear(); static virtual string Nombre => "base"; int Doble(int x) => x * 2; }
public class Fabrica : IForma<string> { public string Crear() => "hecho"; public static string Nombre => "fabrica"; }

internal static class Programa
{
    static int Dias(string mes) => mes switch
    {
        "enero" or "marzo" or "mayo" => 31,
        "febrero" => 28,
        "abril" or "junio" or "septiembre" or "noviembre" => 30,
        null => -1,
        _ => 0
    };
    static string Clasifica(object o) => o switch
    {
        null => "nulo",
        int n when n > 100 => "grande " + n,
        int n => "entero " + n,
        string { Length: > 3 } s => "larga " + s,
        string s => "corta " + s,
        Persona { Edad: < 18, Nombre: var nom } => "menor " + nom,
        Punto(0, var y) => "eje " + y,
        IEnumerable<int> l => "lista " + l.Sum(),
        _ => o.GetType().Name
    };
    static string Letra(char c)
    {
        switch (c)
        {
            case 'a': case 'e': case 'i': case 'o': case 'u': return "vocal";
            case >= '0' and <= '9': return "digito";
            case ' ': return "espacio";
            default: if (char.IsLetter(c)) goto case ' '; return "otro";
        }
    }
    static (int min, int max, double media) Resumen(int[] v)
    {
        int a = int.MaxValue, b = int.MinValue; long s = 0;
        foreach (var x in v) { if (x < a) a = x; if (x > b) b = x; s += x; }
        return (a, b, (double)s / v.Length);
    }
    static int? Buscar(int[] v, int x) { for (int i = 0; i < v.Length; i++) if (v[i] == x) return i; return null; }
    static T Mayor<T>(T a, T b) where T : IComparable<T> => a.CompareTo(b) >= 0 ? a : b;
    static string Nombre<T>() where T : IForma<string> => T.Nombre;
    static void Cambia(ref int a, in int b, out int c) { c = a; a = b; }
    static int Suma(params ReadOnlySpan<int> v) { int s = 0; foreach (int x in v) s += x; return s; }
    static unsafe int Punteros(int[] v)
    {
        int s = 0;
        fixed (int* p = v) { for (int* q = p; q < p + v.Length; q++) s += *q; }
        int* z = stackalloc int[4]; for (int i = 0; i < 4; i++) z[i] = i * i;
        return s + z[3];
    }
    static readonly object Cerrojo = new();
    static int Bloqueado(int n) { lock (Cerrojo) { if (n > 3) return n; n++; } return -n; }
    static int Matriz()
    {
        var m = new int[3, 4]; var d = new int[2][] { new[] { 1, 2 }, new[] { 3 } };
        for (int i = 0; i < 3; i++) for (int j = 0; j < 4; j++) m[i, j] = i * j;
        int s = 0; foreach (int x in m) s += x;
        foreach (var f in d) foreach (var x in f) s += x;
        return s + m.GetLength(1) + d[^1][0];
    }
    static ulong Bits(uint a, long b, short c, byte d)
    {
        unchecked { ulong r = (ulong)a << 7; r ^= (ulong)b; r += (ulong)c; r |= d; r = r >> 3 | r << 61; return r * 31; }
    }
    static string Comprobado(int a) { try { checked { return (a * 1000000).ToString(); } } catch (OverflowException) { return "desborda"; } finally { Console.Write("."); } }
    static void Main()
    {
        var p = new Persona("Pérez Juan", 30); var q = p with { Edad = 12, Apodo = "x" };
        Console.WriteLine(p + " " + q + " " + (p == q) + " " + (p == new Persona("Pérez Juan", 30)) + p.Mayor);
        var (nom, edad) = q; Console.WriteLine($"{nom,-12}|{edad:D4}|{new Empleado("Gonzales Alberto", 40, 12.50m)}");
        Console.WriteLine(new Punto(1, 2) + new Punto(2, 2) + " " + (new Punto(3, 4)).Norma());
        Figura[] fs = [new Circulo(2), new Rect(2, 3.5)]; foreach (var f in fs) Console.WriteLine(f.Describe());
        Console.WriteLine((Permisos)3 + " " + (Permisos.Leer | Permisos.Otro) + " " + Permisos.Todo.HasFlag(Permisos.Leer) + " " + Color.Azul + (int)Color.Azul);
        var c = new Cuenta { Titular = "Ana" }; int veces = 0; c.Cambiada += (_, v) => veces += v; c.Ingresar(10.75m); c.Ingresar(1); c["z"] = 26;
        try { c.Ingresar(-100); } catch (ArgumentOutOfRangeException e) when (e.ParamName == "value") { Console.WriteLine("rango " + c.Saldo + " " + veces + c["z"] + c["b"] + c["n"] + c.Titular); }
        foreach (var m in new[] { "enero", "febrero", "junio", null, "nada", "noviembre" }) Console.Write(Dias(m) + " ");
        Console.WriteLine();
        object[] os = { null, 5, 500, "ab", "abcd", new Persona("Luz", 5), new Persona("Sol", 50), new Punto(0, 9), new List<int> { 1, 2, 3 }, 2.5 };
        foreach (var o in os) Console.Write(Clasifica(o) + "; ");
        Console.WriteLine();
        foreach (char ch in "ae1 zñ?") Console.Write(Letra(ch) + ",");
        Console.WriteLine();
        var r = Resumen([3, 1, 2]); Console.WriteLine(r + " " + r.media + " " + r.Item1);
        int? h = Buscar([5, 6, 7], 7); Console.WriteLine((h ?? -1) + " " + h.HasValue + " " + (Buscar([1], 9)?.ToString() ?? "nada") + (h + 1) + (h > 1));
        Console.WriteLine(Mayor("b", "a") + Mayor(2, 3) + Nombre<Fabrica>() + ((IForma<string>)new Fabrica()).Doble(4));
        int a1 = 1, b1 = 2; Cambia(ref a1, b1, out int c1); Console.WriteLine($"{a1}{b1}{c1} {Suma(1, 2, 3)} {Suma()} {Punteros([1, 2, 3])}");
        Console.WriteLine(Bloqueado(1) + " " + Bloqueado(9) + " " + Matriz() + " " + Bits(77, -5, -3, 200) + Comprobado(5) + Comprobado(5000));
        var sb = new StringBuilder(); for (int i = 10; i-- > 0;) { if (i % 2 == 0) continue; sb.Append(i).Append(i > 4 ? '+' : '-'); if (i == 1) break; }
        Console.WriteLine(sb);
        var grupos = from x in Enumerable.Range(1, 10) where x % 3 != 0 group x * x by x % 2 into g orderby g.Key select new { g.Key, Total = g.Sum() };
        foreach (var g in grupos) Console.WriteLine(g + " " + g.Key + g.Total);
        string t = null; t ??= "def"; Console.WriteLine(t?.Length + t[1..] + t[^1]);
        float fl = 0.1f; double db = fl; Console.WriteLine($"{fl} {db} {1e300 * 10} {double.NaN > 1} {-0.0} {(int)3.99} {unchecked((byte)300u)} {5 / -2} {5 % -3} {1.5m / 3}");
        Span<int> sp = stackalloc int[] { 4, 5, 6 }; sp[1] = 9; ref int rf = ref sp[0]; rf++; Console.WriteLine(sp[0] + sp[1] + sp[^1]);
        long acc = 0; int w = 5; do { acc += w switch { > 3 => 100, 2 => 7, _ => 1 }; } while (--w > 0); Console.WriteLine(acc);
        Console.WriteLine(new DateTime(2026, 1, 2).ToString("yyyy-MM-dd") + typeof(List<>).Name + typeof(Dictionary<string, int>).Name + nameof(Programa) + sizeof(long) + default(Guid));
        var tpl = (1, "dos"); tpl.Item1 += 4; var (u1, u2) = tpl; (u1, a1) = (a1, u1); Console.WriteLine(u1 + u2 + a1 + (tpl == (5, "dos")));
        var lk = new Lock(); lock (lk) { Console.WriteLine("lock"); }
    }
}
