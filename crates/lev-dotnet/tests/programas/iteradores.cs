using System;
using System.Collections;
using System.Collections.Generic;
using System.Linq;

namespace Pruebas.Iteradores;

public class Arbol<T> : IEnumerable<T> where T : IComparable<T>
{
    private readonly T _valor;
    private Arbol<T> _izq, _der;
    public Arbol(T v) { _valor = v; }
    public void Meter(T v)
    {
        if (v.CompareTo(_valor) < 0) { if (_izq == null) _izq = new Arbol<T>(v); else _izq.Meter(v); }
        else if (_der == null) _der = new Arbol<T>(v);
        else _der.Meter(v);
    }
    public IEnumerator<T> GetEnumerator()
    {
        if (_izq != null) foreach (var x in _izq) yield return x;
        yield return _valor;
        if (_der != null) foreach (var x in _der) yield return x;
    }
    IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();
}

public sealed class Recurso : IDisposable
{
    public static readonly List<string> Diario = new();
    private readonly string _n;
    public Recurso(string n) { _n = n; Diario.Add("abre " + n); }
    public void Dispose() => Diario.Add("cierra " + _n);
}

internal static class Programa
{
    static IEnumerable<int> Pares(int hasta)
    {
        for (int i = 0; i <= hasta; i += 2) yield return i;
    }
    static IEnumerable<int> Corte(IEnumerable<int> v, int tope)
    {
        foreach (int x in v)
        {
            if (x > tope) yield break;
            yield return x * 10;
        }
        yield return -1;
    }
    static IEnumerable<string> ConRecursos(int n)
    {
        using (new Recurso("a" + n))
        {
            yield return "uno";
            using (var b = new Recurso("b"))
            {
                for (int i = 0; i < n; i++) { if (i == 3) yield break; yield return "dos" + i; }
            }
            yield return "tres";
        }
        try { yield return "cuatro"; }
        finally { Recurso.Diario.Add("fin"); }
        Recurso.Diario.Add("tras");
    }
    static IEnumerable Vieja() { yield return 1; yield return "dos"; yield return null; }
    static IEnumerable<long> Fib()
    {
        long a = 0, b = 1;
        while (true) { yield return a; (a, b) = (b, a + b); }
    }
    static IEnumerable<int> Vacia() { yield break; }
    static IEnumerable<int> ConCaptura(int n)
    {
        int s = 0;
        Func<int, int> f = x => x + n + s;
        for (int i = 0; i < 3; i++)
        {
            int r;
            try { if (i == 1) throw new InvalidOperationException("i" + i); r = f(i); }
            catch (InvalidOperationException e) { r = -e.Message.Length; }
            s += 100;
            yield return r;
        }
    }
    static IEnumerable<T> Mezcla<T>(IEnumerable<T> a, IEnumerable<T> b)
    {
        using var x = a.GetEnumerator();
        using var y = b.GetEnumerator();
        bool hx, hy;
        while ((hx = x.MoveNext()) | (hy = y.MoveNext()))
        {
            if (hx) yield return x.Current;
            if (hy) yield return y.Current;
        }
    }

    static void Main()
    {
        var a = new Arbol<int>(50);
        foreach (int x in new[] { 30, 70, 20, 40, 60, 80, 30 }) a.Meter(x);
        Console.WriteLine(string.Join(" ", a));
        Console.WriteLine(string.Join(" ", Corte(Pares(20), 7)) + "|" + string.Join(" ", Corte(Pares(4), 7)));
        foreach (var s in ConRecursos(2)) Console.Write(s + " ");
        Console.WriteLine(string.Join(",", Recurso.Diario));
        Recurso.Diario.Clear();
        foreach (var s in ConRecursos(9)) Console.Write(s + " ");
        Console.WriteLine(string.Join(",", Recurso.Diario));
        Recurso.Diario.Clear();
        foreach (var s in ConRecursos(1).Take(2)) Console.Write(s + " ");
        Console.WriteLine(string.Join(",", Recurso.Diario));
        foreach (object o in Vieja()) Console.Write((o ?? "nulo") + ";");
        Console.WriteLine(string.Join(" ", Fib().Skip(5).Take(10)) + Vacia().Count());
        Console.WriteLine(string.Join(" ", ConCaptura(7)));
        Console.WriteLine(string.Join(" ", Mezcla(new[] { 1, 2, 3 }, new[] { 9, 8, 7, 6 })));
        var p = Pares(4);
        Console.WriteLine(p.Sum() + p.Sum());
    }
}
