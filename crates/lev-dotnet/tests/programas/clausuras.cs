using System;
using System.Collections.Generic;
using System.Linq;

namespace Pruebas.Clausuras;

public class Contador
{
    private int _total = 10;
    private readonly Func<int, int> _doble = x => x * 2;
    public Func<int> Siguiente() => () => ++_total;
    public Func<int, int> Sumar(int k)
    {
        int acumulado = k;
        return n =>
        {
            acumulado += n;
            _total += n;
            return acumulado * 100 + _total;
        };
    }
    public int Doble(int x) => _doble(x);
    public IEnumerable<string> Nombres(IEnumerable<string> v, string prefijo)
        => v.Where(s => s.StartsWith(prefijo)).Select((s, i) => i + ":" + s + _total).OrderBy(s => s.Length).ThenByDescending(s => s);
}

public static class Generico<T> where T : IComparable<T>
{
    public static T Mayor(List<T> v, Func<T, bool> f)
    {
        T m = default;
        bool hay = false;
        v.ForEach(x => { if (f(x) && (!hay || x.CompareTo(m) > 0)) { m = x; hay = true; } });
        return m;
    }
    public static Func<U, T> Fijo<U>(T t) => u => t;
}

internal static class Programa
{
    static List<Func<int>> PorVuelta()
    {
        var l = new List<Func<int>>();
        for (int i = 0; i < 3; i++)
        {
            int copia = i * 10;
            l.Add(() => copia++ + i);
            l.Add(() => copia);
        }
        foreach (var s in new[] { "a", "bb", "ccc" }) l.Add(() => s.Length);
        return l;
    }

    static int Locales(int n)
    {
        int llamadas = 0;
        int Fact(int k) { llamadas++; return k <= 1 ? 1 : k * Fact(k - 1); }
        static int Cuadrado(int x) => x * x;
        void Reiniciar(ref int x, out bool ok) { x = 0; llamadas += 100; ok = true; }
        int r = Fact(n) + Cuadrado(n);
        int y = 5;
        Reiniciar(ref y, out bool bien);
        Func<int, int> f = Fact;
        r += f(3);
        return r * 1000 + llamadas + y + (bien ? 1 : 0);
    }

    static string Anidadas(int a, string s)
    {
        int b = a + 1;
        Func<int, Func<int, string>> f = x =>
        {
            int c = x * b;
            return y =>
            {
                b++;
                int d = c + y + a;
                Func<string> g = () => s + d + "," + b + "," + c;
                return g();
            };
        };
        var h = f(3);
        return h(1) + ";" + h(2) + ";" + f(5)(7);
    }

    static int Aplicar(Func<int, int> f, int x) => f(x);
    static int Triple(int x) => x * 3;
    delegate bool Prueba(string s, out int n, ref long l);

    static void Main()
    {
        var c = new Contador();
        var s = c.Siguiente();
        s(); s();
        Console.WriteLine(s());
        var m = c.Sumar(5);
        Console.WriteLine(m(1) + " " + m(2) + " " + c.Doble(21));
        foreach (var x in c.Nombres(new[] { "ana", "alba", "beto", "aldo", "al" }, "a")) Console.WriteLine(x);
        foreach (var f in PorVuelta()) Console.Write(f() + " ");
        Console.WriteLine();
        Console.WriteLine(Locales(5));
        Console.WriteLine(Anidadas(2, "z"));
        Console.WriteLine(Generico<int>.Mayor(new List<int> { 4, 9, 2, 11, 7 }, x => x % 2 == 1));
        Console.WriteLine(Generico<string>.Fijo<int>("fijo")(3));
        Console.WriteLine(Aplicar(Triple, 4) + Aplicar(x => x - 1, 4));
        Prueba p = (string t, out int n, ref long l) => { l++; return int.TryParse(t, out n); };
        long q = 1;
        Console.WriteLine(p("12", out int z, ref q) + " " + z + " " + q);
        Action a = () => Console.WriteLine("uno");
        a += () => Console.WriteLine("dos");
        a();
        Func<int, int> fib = null;
        fib = n => n < 2 ? n : fib(n - 1) + fib(n - 2);
        Console.WriteLine(fib(12));
        var grupos = Enumerable.Range(1, 10).GroupBy(x => x % 3).Select(g => new { Clave = g.Key, Suma = g.Sum() }).Where(g => g.Suma > 12);
        foreach (var g in grupos) Console.WriteLine(g.Clave + "=" + g.Suma + " " + g);
        var dic = new Dictionary<string, int> { ["uno"] = 1, ["dos"] = 2 };
        Console.WriteLine(string.Join(";", dic.Where(kv => kv.Value > 1).Select(kv => $"{kv.Key,5}|{kv.Value:D3}")));
        var consulta = from x in Enumerable.Range(1, 5) from y in Enumerable.Range(x, 2) let w = x * y where w % 2 == 0 select w + x;
        Console.WriteLine(string.Join(",", consulta));
    }
}
