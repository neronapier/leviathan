using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Text;
using System.Threading.Tasks;

namespace Muestras.Flujo;

static class Traza
{
    public static readonly StringBuilder Texto = new();
    public static int Marca(string s, int v) { Texto.Append(s).Append(';'); return v; }
    public static string Vaciar() { var s = Texto.ToString(); Texto.Clear(); return s; }
}

// El orden de los inicializadores mezcla propiedades y campos.
class Orden
{
    public int B { get; } = Traza.Marca("B", 2);
    private readonly int a = Traza.Marca("a", 1);
    public int C { get; set; } = Traza.Marca("C", 3);
    protected int d = Traza.Marca("d", 4);
    public Orden() { Traza.Marca("ctor", 0); }
    public int Suma => a + B + C + d;
}

class Base
{
    public string Etiqueta { get; }
    public Base(int clase, string nombre, bool malo) { Etiqueta = $"{clase}:{nombre}:{malo}"; }
}
class Nodo : Base
{
    private readonly Nodo? otro;
    private readonly bool fallo;
    public Nodo(Nodo? otro, Nodo? mas, string n, bool fallo = false)
        : base(72, n, fallo || Malo(otro) || Malo(mas)) { this.otro = otro; this.fallo = fallo; }
    private static bool Malo(Nodo? n) { Traza.Marca(n == null ? "nulo" : "nodo", 0); return n != null && (n.fallo || Malo(n.otro)); }
}

readonly record struct Punto(int X, int Y)
{
    public Punto(int lado) : this(lado, lado * 2) { }
    public double Norma => Math.Sqrt(X * X + (double)Y * Y);
}

interface IContador { int Subir(); int Valor { get; } }
struct Contador : IContador
{
    private int n;
    public Contador(int n) { this.n = n; }
    int IContador.Subir() => ++n;
    public int Valor => n;
}
class Animal { public virtual string Voz() => "..."; }
class Perro : Animal { public override string Voz() => "guau"; public int Edad; public bool Manso; }
class Gato : Animal { public override string Voz() => "miau"; }

class Opciones { public required string Nombre { get; init; } public int Nivel { get; init; } = 3; public string? Extra { get; init; } }

unsafe static class Punteros
{
    public static int Sumar(int[] v)
    {
        int t = 0;
        fixed (int* p = v)
        {
            for (int* q = p, fin = p + v.Length; q < fin; q++) t += *q;
        }
        return t;
    }
    public static string Pila(int n)
    {
        byte* b = stackalloc byte[n];
        for (int i = 0; i < n; i++) b[i] = (byte)(i * 37);
        uint h = 17;
        for (int i = 0; i < n; i++) h = h * 31 ^ b[i];
        Span<char> s = stackalloc char[4];
        s.Fill('z');
        s[1] = (char)('a' + n % 26);
        return h.ToString("x8", CultureInfo.InvariantCulture) + new string(s);
    }
    public static int Aplicar(delegate*<int, int> f, int x) => f(f(x));
    public static int Doble(int x) => x * 2;
}

static class Programa
{
    static int Bucles(int n)
    {
        int s = 0;
        for (int i = 0; i < n; i++)
        {
            if (i % 7 == 3) continue;
            int j = i;
            while (true)
            {
                if (j <= 0) break;
                j -= 3;
                if (j == 5) goto fuera;
                s += j;
            }
            do { s ^= i; } while (s % 5 == 0 && s++ < 1000);
        }
        return s;
    fuera:
        return -s;
    }

    static string Clase(object? o) => o switch
    {
        null => "nulo",
        int n when n > 100 => "grande",
        int n => $"entero {n:D3}",
        string { Length: 0 } => "vacía",
        string s => $"«{s}»",
        Perro { Edad: > 10, Manso: true } p => "perro viejo " + p.Edad,
        Animal a => a.Voz(),
        int[] { Length: > 2 } v => "matriz " + v[^1],
        _ => o.GetType().Name,
    };

    static int Dia(string s)
    {
        switch (s)
        {
            case "lunes": return 1;
            case "martes": return 2;
            case "miércoles": return 3;
            case "jueves": return 4;
            case "viernes": return 5;
            case "sábado":
            case "domingo": return 0;
            case "festivo": goto case "domingo";
            default: return -1;
        }
    }

    static string Finales(int k)
    {
        var r = new List<string>();
        for (int i = 0; i < 4; i++)
        {
            try
            {
                try
                {
                    if (i == k) return string.Join(",", r) + "|salida";
                    if (i == 1) continue;
                    if (k < 0 && i == 2) throw new InvalidOperationException("dos");
                    r.Add("cuerpo" + i);
                }
                finally { r.Add("fin" + i); }
            }
            catch (InvalidOperationException e) when (e.Message.Length == 3) { r.Add("captura " + e.Message); break; }
        }
        return string.Join(",", r);
    }

    static async Task<string> Reintentos(int n)
    {
        var t = new StringBuilder();
        for (int i = 0; i < n; i++)
        {
            try
            {
                await Task.Yield();
                if (i % 2 == 0) throw new FormatException("f" + i);
                t.Append("bien").Append(i);
            }
            catch (FormatException e) when (Filtra(e, i))
            {
                await Task.Delay(1);
                t.Append('[').Append(e.Message).Append(']');
                if (i == 4) throw new AggregateException("última", e);
            }
            finally { await Task.Yield(); t.Append('.'); }
        }
        return t.ToString();
    }
    static bool Filtra(Exception e, int i) => e.Message.EndsWith(i.ToString(CultureInfo.InvariantCulture)) && i < 6;

    static T? Como<T>(object o) where T : class => Pasar(o) as T;
    static object Pasar(object o) { Traza.Marca("pasa", 0); return o; }
    static T Primero<T>(IEnumerable<T> v, Func<T, bool> f) where T : struct { foreach (var x in v) if (f(x)) return x; return default; }

    static string Enteros(int a, uint b, long c, sbyte d)
    {
        var s = new List<object> { a >>> 3, a >> 3, b >> 3, (byte)a, (sbyte)b, (ushort)c, (uint)d, (ulong)d, a / 7, a % 7, b / 7, (int)b / 7, c << 65, a << 33, -a, ~b, a ^ d, unchecked(a * 1000003), (short)(a + d), (long)b * a, b > (uint)a, a < d, (char)(65 + (a & 7)) };
        return string.Join(" ", s.Select(x => Convert.ToString(x, CultureInfo.InvariantCulture)));
    }
    static string Reales(double x, float y)
    {
        bool[] v = [x < y, !(x < y), x >= y, !(x >= y), x == y, x != y, !(x > y), x <= y];
        return string.Concat(v.Select(b => b ? '1' : '0')) + ((int)(y * 3)).ToString(CultureInfo.InvariantCulture);
    }
    static string Comprobado(int a, int b)
    {
        try { return checked(a * b).ToString(CultureInfo.InvariantCulture) + checked((byte)(a + b)); }
        catch (OverflowException) { return "desborda"; }
    }
    static byte Elegir(bool c, byte[] v, ref int i) { byte r = c ? v[i++] : (byte)0; byte q = c ? (byte)38 : (byte)48; return (byte)(r + q); }
    static int Lee(in Punto p, ref int x, out int y) { y = p.X + x; x = p.Y; return x * y; }
    static ref int Mayor(int[] v) { int k = 0; for (int i = 1; i < v.Length; i++) if (v[i] > v[k]) k = i; return ref v[k]; }
    static string Llamada(Func<int, int> f) => "int " + f(2);
    static string Llamada(Func<string, string> f) => "cadena " + f("x");
    static bool? Tres(bool? a, bool? b) => a & b | !a;

    static async Task Main()
    {
        CultureInfo.CurrentCulture = CultureInfo.InvariantCulture;
        var o = new Orden();
        Console.WriteLine($"{Traza.Vaciar()} {o.Suma}");
        var n1 = new Nodo(null, null, "uno", true);
        var n2 = new Nodo(null, n1, "dos");
        var n3 = new Nodo(new Nodo(null, null, "tres"), null, "cuatro");
        Console.WriteLine($"{n1.Etiqueta} {n2.Etiqueta} {n3.Etiqueta} {Traza.Vaciar()}");
        Console.WriteLine($"{new Punto(3)} {new Punto(3, 4).Norma} {new Punto(1, 2) == new Punto(1)} {new Punto(5) with { Y = 1 }}");
        IContador c = new Contador(5); var k = new Contador(8);
        Console.WriteLine($"{c.Subir()} {c.Subir()} {((IContador)k).Subir()} {k.Valor} {c.Valor}");
        foreach (var n in new[] { 5, 9, 14, 40 }) Console.Write(Bucles(n) + " ");
        Console.WriteLine();
        foreach (var x in new object?[] { null, 7, 700, "", "hola", new Perro { Edad = 12, Manso = true }, new Perro { Edad = 12 }, new Gato(), new[] { 1, 2, 3 }, new[] { 1 }, 2.5 }) Console.Write(Clase(x) + "/");
        Console.WriteLine();
        Console.WriteLine(string.Join(" ", "lunes martes miércoles jueves viernes sábado domingo festivo nada".Split(' ').Select(Dia)));
        for (int i = -1; i < 5; i++) Console.WriteLine(Finales(i));
        Console.WriteLine(await Reintentos(4));
        try { await Reintentos(7); } catch (AggregateException e) { Console.WriteLine(e.InnerException!.Message + " " + e.InnerExceptions.Count); }
        Console.WriteLine($"{Como<string>("si")} {Como<string>(4) ?? "no"} {Traza.Vaciar()} {Primero([1, 4, 9], x => x > 3)}");
        Console.WriteLine(Enteros(-123456, 4000000000, 1L << 40 | 77, -5));
        Console.WriteLine(Enteros(int.MinValue + 1, 7, -1, 127));
        Console.WriteLine($"{Reales(1, 2)} {Reales(double.NaN, 1.4f)} {Reales(2, 2)}");
        Console.WriteLine($"{Comprobado(100000, 100000)} {Comprobado(12, 5)} {Comprobado(200, 100)}");
        int p = 1; byte[] bs = [10, 20, 30];
        Console.WriteLine($"{Elegir(true, bs, ref p)} {Elegir(false, bs, ref p)} {p}");
        int lx = 6; int lr = Lee(new Punto(2, 9), ref lx, out int ly);
        Console.WriteLine($"{lr} {lx} {ly}");
        int[] vs = [3, 8, 5]; Mayor(vs) += 10; ref int m = ref Mayor(vs); m--;
        Console.WriteLine(string.Join(",", vs));
        Console.WriteLine(Llamada((int x) => x + 1) + Llamada((string x) => x + "!"));
        Perro? nadie = null; var alguien = new Perro { Edad = 3, Manso = true };
        Console.WriteLine($"{(nadie?.Edad).GetValueOrDefault()} {(alguien?.Edad).GetValueOrDefault(8)} {nadie?.Edad.ToString() ?? "nada"} {(nadie?.Edad).ToString() == ""} {nadie?.Manso ?? true}");
        Animal quien = nadie ?? (Animal)new Gato();
        var op = new Opciones { Nombre = "Pérez Juan", Extra = quien is Gato g ? g.Voz() : null };
        Console.WriteLine($"{quien.Voz()} {op.Nombre} {op.Nivel} {op.Extra,6}|{op.Nivel,-4}|{1234.5:N2}");
        foreach (bool? a in new bool?[] { true, false, null }) foreach (bool? b in new bool?[] { true, false, null }) Console.Write(Tres(a, b)?.ToString() ?? "-");
        Console.WriteLine();
        unsafe { Console.WriteLine($"{Punteros.Sumar(vs)} {Punteros.Pila(9)} {Punteros.Aplicar(&Punteros.Doble, 5)}"); }
        decimal dd = 10.50m; dd /= 3; long lar = long.MaxValue; lar ^= 0x55;
        Console.WriteLine($"{decimal.Round(dd, 4)} {lar} {'\u00e1'} {"\t\"\\".Length} {double.Epsilon} {1e300 * 10} {float.MaxValue}");
        var (q1, q2) = Math.DivRem(17, 5); (q1, q2) = (q2, q1);
        Console.WriteLine($"{q1} {q2} {vs[^1]} {string.Concat(vs[1..].Reverse<int>())} {nameof(Programa)}");
    }
}
