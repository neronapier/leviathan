using System;
using System.Collections.Generic;
using System.Text;

namespace Pruebas.Basico;

public enum Color : byte { Rojo = 1, Verde = 2, Azul = 4 }

[Flags]
public enum Permisos { Ninguno = 0, Leer = 1, Escribir = 2, Todo = 3 }

public interface IFigura { double Area { get; } string Nombre(); }

public abstract class Figura : IFigura
{
    private static int _contador;
    protected readonly int Id;
    protected Figura() { Id = ++_contador; }
    public abstract double Area { get; }
    public virtual string Nombre() => "figura " + Id;
    public static int Contador => _contador;
}

public sealed class Circulo : Figura
{
    public double Radio { get; set; } = 1.5;
    public Circulo(double r) { Radio = r; }
    public Circulo() : this(2) { }
    public override double Area => Math.PI * Radio * Radio;
    public override string Nombre() => base.Nombre() + " circulo";
}

public class Rectangulo : Figura, IEquatable<Rectangulo>
{
    private readonly int _a, _b;
    public Rectangulo(int a, int b) { _a = a; _b = b; }
    public override double Area => _a * _b;
    public bool Equals(Rectangulo o) => o != null && o._a == _a && o._b == _b;
    public override bool Equals(object o) => o is Rectangulo r && Equals(r);
    public override int GetHashCode() => _a * 31 + _b;
    public static bool operator ==(Rectangulo x, Rectangulo y) => ReferenceEquals(x, y) || (x is not null && x.Equals(y));
    public static bool operator !=(Rectangulo x, Rectangulo y) => !(x == y);
    public static implicit operator int(Rectangulo r) => r._a * r._b;
    public int this[int i] => i == 0 ? _a : _b;
}

public struct Punto
{
    public int X, Y;
    public Punto(int x, int y) { X = x; Y = y; }
    public static Punto operator +(Punto a, Punto b) => new Punto(a.X + b.X, a.Y + b.Y);
    public void Mover(int d) { X += d; Y -= d; }
    public override string ToString() => "(" + X + "," + Y + ")";
}

public class Pila<T> where T : IComparable<T>
{
    private T[] _v = new T[2];
    private int _n;
    public int Cuenta => _n;
    public event Action<T> Metido;
    public void Meter(T x)
    {
        if (_n == _v.Length) Array.Resize(ref _v, _n * 2);
        _v[_n++] = x;
        Metido?.Invoke(x);
    }
    public T Sacar()
    {
        if (_n == 0) throw new InvalidOperationException("vacía");
        return _v[--_n];
    }
    public T Maximo()
    {
        T m = _v[0];
        for (int i = 1; i < _n; i++)
            if (_v[i].CompareTo(m) > 0) m = _v[i];
        return m;
    }
}

internal static class Programa
{
    static int Fib(int n) => n < 2 ? n : Fib(n - 1) + Fib(n - 2);

    static long Aritmetica(int a, long b, uint c, byte d, short e)
    {
        long r = a * b;
        r += c;
        r ^= d << 3;
        r -= e % 7;
        unchecked { r = r * 31 + (int)(c * 4000000000u); }
        r += a >> 2;
        r += (long)(c >> 3);
        r += -a >>> 5;
        r += (sbyte)a + (byte)a + (short)a + (ushort)a;
        return r;
    }

    static string Comprobado(int a)
    {
        try { checked { int x = a * 1000000; return x.ToString(); } }
        catch (OverflowException) { return "desborde"; }
    }

    static int Mcd(int a, int b)
    {
        while (b != 0) { int t = a % b; a = b; b = t; }
        return a;
    }

    static int Collatz(int n)
    {
        int pasos = 0;
        do
        {
            if (n % 2 == 0) n /= 2; else n = 3 * n + 1;
            pasos++;
            if (pasos > 1000) break;
        } while (n != 1);
        return pasos;
    }

    static string Dia(int d)
    {
        switch (d)
        {
            case 0: return "domingo";
            case 1: return "lunes";
            case 2:
            case 3: return "mitad";
            case 4: return "jueves";
            case 10: return "diez";
            default: return "otro";
        }
    }

    static int PorTexto(string s)
    {
        switch (s)
        {
            case "uno": return 1;
            case "dos": return 2;
            case "tres": return 3;
            case "cuatro": return 4;
            case "cinco": return 5;
            case "seis": return 6;
            case "siete": return 7;
            case "ocho": return 8;
        }
        return -1;
    }

    static string Excepciones(int caso)
    {
        var sb = new StringBuilder();
        try
        {
            sb.Append("a");
            if (caso == 1) throw new ArgumentException("arg");
            if (caso == 2) throw new InvalidOperationException("op");
            if (caso == 3) return sb.Append("ret").ToString();
            sb.Append("b");
        }
        catch (ArgumentException e) when (e.Message.StartsWith("a"))
        {
            sb.Append("[" + e.Message + "]");
        }
        catch (InvalidOperationException)
        {
            sb.Append("[io]");
            try { throw new Exception("dentro"); }
            catch (Exception ex) { sb.Append(ex.Message); }
        }
        finally
        {
            sb.Append("f");
        }
        sb.Append("z");
        return sb.ToString();
    }

    static bool Primo(int n)
    {
        if (n < 2) return false;
        for (int i = 2; i * i <= n; i++)
        {
            if (n % i == 0) return false;
        }
        return true;
    }

    static void Referencias(ref int a, out int b, in int c)
    {
        a += c;
        b = a * 2;
    }

    static int Suma(params int[] v)
    {
        int s = 0;
        foreach (int x in v) s += x;
        return s;
    }

    static void Matrices()
    {
        int[] a = { 5, 3, 8, 1, 9, 2 };
        for (int i = 0; i < a.Length; i++)
            for (int j = 0; j < a.Length - 1 - i; j++)
                if (a[j] > a[j + 1]) { int t = a[j]; a[j] = a[j + 1]; a[j + 1] = t; }
        Console.WriteLine(string.Join(",", a));
        int[,] m = new int[3, 4];
        for (int i = 0; i < 3; i++) for (int j = 0; j < 4; j++) m[i, j] = i * j;
        int s = 0;
        foreach (int x in m) s += x;
        Console.WriteLine(s);
        var d = new int[3][];
        for (int i = 0; i < 3; i++) { d[i] = new int[i + 1]; d[i][i] = i; }
        Console.WriteLine(d[2][2] + d[1].Length);
        string[] n = { "x", "y" };
        n[1] += "z";
        Console.WriteLine(n[1]);
    }

    static void Coma()
    {
        double d = 1.0 / 3;
        float f = 0.1f;
        Console.WriteLine(d.ToString("R") + " " + f.ToString("R"));
        Console.WriteLine(double.NaN > 1 ? "si" : "no");
        Console.WriteLine(!(double.NaN > 1) ? "si" : "no");
        double x = double.NaN;
        if (!(x < 5)) Console.WriteLine("nan no menor");
        if (x >= 5) Console.WriteLine("mal"); else Console.WriteLine("bien");
        decimal m = 12.50m;
        m *= 2;
        Console.WriteLine(m);
        Console.WriteLine((int)3.99 + (long)-2.5);
        Console.WriteLine(1e100 + " " + float.MaxValue + " " + double.Epsilon);
    }

    static bool Corto(int a, int b) => (a > 0 && b > 0) || (a < 0 && b < 0) || a == b;

    static int Main(string[] args)
    {
        var figs = new List<Figura> { new Circulo(1), new Rectangulo(2, 3), new Circulo() };
        foreach (var f in figs) Console.WriteLine(f.Nombre() + " " + f.Area.ToString("F3"));
        Console.WriteLine(Figura.Contador);
        var r1 = new Rectangulo(4, 5); var r2 = new Rectangulo(4, 5);
        Console.WriteLine(r1 == r2);
        Console.WriteLine(r1 != null);
        int ar = r1;
        Console.WriteLine(ar + r1[0] + r1[1]);
        var p = new Punto(1, 2) + new Punto(3, 4);
        p.Mover(5);
        Console.WriteLine(p);
        var pila = new Pila<int>();
        int suma = 0;
        pila.Metido += x => suma += x;
        for (int i = 0; i < 10; i++) pila.Meter(i * i % 7);
        Console.WriteLine(pila.Maximo() + " " + pila.Sacar() + " " + pila.Cuenta + " " + suma);
        Console.WriteLine(Fib(15));
        Console.WriteLine(Aritmetica(-77, 123456789012L, 4000000000, 200, -300));
        Console.WriteLine(Comprobado(5) + Comprobado(5000));
        Console.WriteLine(Mcd(84, 36) + " " + Collatz(27));
        for (int i = -1; i < 12; i++) Console.Write(Dia(i) + " ");
        Console.WriteLine();
        foreach (var s in new[] { "uno", "tres", "ocho", "nada", "siete" }) Console.Write(PorTexto(s) + " ");
        Console.WriteLine();
        for (int i = 0; i < 4; i++) Console.WriteLine(Excepciones(i));
        for (int i = 0; i < 30; i++) if (Primo(i)) Console.Write(i + ",");
        Console.WriteLine();
        int a = 5; Referencias(ref a, out int b, 7);
        Console.WriteLine(a + " " + b);
        Console.WriteLine(Suma(1, 2, 3) + Suma());
        Matrices();
        Coma();
        Console.WriteLine(Corto(1, 2) + " " + Corto(-1, 2) + " " + Corto(-1, -1) + " " + Corto(0, 0));
        Color c = Color.Verde;
        Console.WriteLine(c + " " + (Permisos.Leer | Permisos.Escribir) + " " + (int)(c | Color.Azul));
        object o = 42;
        Console.WriteLine(o is int k ? k + 1 : 0);
        Console.WriteLine((o as string) ?? "nulo");
        char ch = 'a'; ch++;
        Console.WriteLine(ch);
        Console.WriteLine('a' + 1);
        Console.WriteLine(args.Length == 0 ? "sin args" : args[0]);
        return a > 100 ? 1 : 0;
    }
}
