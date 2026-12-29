using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;
using System.Threading.Tasks;

namespace Comercio;

public interface IPrecio { int Valor(); }
public enum Clase { Normal, Oferta }
public abstract class Articulo : IPrecio {
    protected int baseImp;
    public Clase Clase { get; set; }
    protected Articulo(int b) { baseImp = b; }
    public abstract int Valor();
    public virtual string Ver() { return "articulo " + Valor(); }
}
public class Libro : Articulo {
    public static int Vendidos;
    public Libro(int b) : base(b) { }
    public override int Valor() { return baseImp * 4 / 100 + baseImp; }
    public override string Ver() { Vendidos++; return base.Ver(); }
}
public sealed class Pan : Articulo {
    public Pan() : base(1) { }
    public override int Valor() { return Tienda.Redondear(baseImp); }
}
public static class Tienda {
    static int total;
    [DllImport("caja", ExactSpelling = true)] static extern int cobrar(int importe);
    public static int Redondear(int n) { return n < 0 ? 0 : n; }
    static int Sumar(IEnumerable<IPrecio> ps) {
        foreach (var p in ps) total += p.Valor();
        return total;
    }
    static int Doble(int n, Func<int, int> f) { return f(f(n)); }
    static int Recursiva(int n) { return n < 2 ? n : Recursiva(n - 1) + Recursiva(n - 2); }
    static IEnumerable<int> Pares(int n) { for (int k = 0; k < n; k++) yield return Redondear(k); }
    static async Task<int> Luego(Pan p) { await Task.Delay(1); return p.Valor(); }
    static void Pagar() { cobrar(total); }
    static void Main(string[] a) {
        Articulo x = new Libro(200);
        Pan p = new Pan();
        x.Clase = Clase.Oferta;
        Console.WriteLine(x.Ver());
        Console.WriteLine(Sumar(new IPrecio[] { x, p }));
        Console.WriteLine(p.Valor());
        int k = a.Length;
        Console.WriteLine(Doble(3, n => Redondear(n) + Recursiva(5 + k)));
        Console.WriteLine(Doble(7, Redondear));
        foreach (var q in Pares(3)) Console.WriteLine(q);
        Console.WriteLine(Luego(p).Result);
        if (k > 90) Pagar();
    }
}
