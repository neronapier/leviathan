// Constructores que calculan cosas antes de llamar a base(...) o this(...), e `init` fuera de un inicializador.
using System;
using System.Collections.Generic;
using System.Linq;

namespace Muestras.Cadenas;

static class Traza
{
    public static readonly List<string> Pasos = new();
    public static T Ve<T>(string s, T v) { Pasos.Add(s); return v; }
    public static int Mide(string s, out int doble) { Pasos.Add("mide " + s); doble = s.Length * 2; return s.Length; }
    public static void Muestra(string t) { Console.WriteLine(t + ": " + string.Join(" ", Pasos)); Pasos.Clear(); }
}

class Base
{
    public readonly string Texto;
    public Base(int a, string b) { Texto = Traza.Ve("base", a + b); }
    public Base(params object[] v) { Texto = string.Join("/", v); }
    public Base(string s, int a, int b, int c) { Texto = $"{s}{a}{b}{c}"; }
    public virtual string Info => Texto;
}

class Etiqueta : Base
{
    readonly int extra = Traza.Ve("campo", 5);
    public Etiqueta(IEnumerable<int> v) : base((v as ICollection<int>)?.Count ?? -1, Traza.Ve("arg", "x")) { Traza.Ve("cuerpo", 0); }
    public Etiqueta(object o) : base(o is string s ? s.Length : 0, o is string t ? t.ToUpper() : "nada") { }
    public Etiqueta(int n) : base(n switch { 1 => "uno", 2 => "dos", > 10 when n % 2 == 0 => "par", _ => throw new ArgumentException("n") }, Traza.Mide("abc", out var d), d, n) { Traza.Ve("d" + d, 0); }
    public Etiqueta(string a, string b) : this($"{a.Length}:{b,4}|" + (a.Length > 2 ? b : a)) { }
    public Etiqueta(int[] v) : base(v[^1], string.Concat(v.Select(x => x + v.Length))) { }
    public Etiqueta(DateTime d) : base(d is { Year: var y, Month: > 2 and var m } ? y * m : 0, "f") { }
    public override string Info => Texto + extra;
}

struct Cabecera
{
    public int Codigo;
    public bool Fin { get; set; }
    public readonly override string ToString() => $"{Codigo}{Fin}";
}

class ConCampos : Base
{
    Cabecera cab = new() { Codigo = 3, Fin = true };
    readonly Dictionary<string, int> d = new() { ["a"] = 1, ["b"] = 2 };
    readonly List<int> l = [1, 2, 3];
    public ConCampos() : base(1, "c") { }
    public ConCampos(int z) : base(z, "z") { cab.Codigo = z; }
    public override string Info => $"{Texto} {cab} {d["b"]} {l.Count}";
}

unsafe class Puntero : Base
{
    public Puntero(int* p, int n) : base(n switch { 0 => 7, 1 => *p, _ => p[1] }, "p") { }
}

public record Persona(string Nombre, int Edad)
{
    public string? Ciudad { get; init; }
    public required string Documento { get; init; }
    public List<string> Notas { get; init; } = [];
}

class Opciones
{
    public int A { get; init; }
    public string B { get; init; } = "b";
    public Opciones? Otra { get; init; }
}

readonly record struct Ajustes(bool? Conserva, string? Sangria)
{
    public string? Fin { get; init; }
}

static class Programa
{
    static Ajustes Completa(Ajustes a, bool b)
    {
        string f = "nl";
        if (b) f = Traza.Ve("b", "crlf");
        return a with { Conserva = a.Conserva ?? b, Sangria = a.Sangria ?? "  ", Fin = a.Fin ?? f };
    }

    static Opciones Crea(int n) => new()
    {
        A = n > 3 ? Traza.Ve("si", n) : Traza.Ve("no", -n),
        B = n switch { 0 => "cero", 1 => "uno", _ => Traza.Ve("sw", "muchos") },
        Otra = n > 0 ? new Opciones { A = n, B = n % 2 == 0 ? "p" : "i" } : null,
    };

    static Persona Ficha(string n, bool b)
    {
        var p = new Persona(n, b ? 30 : 40) { Documento = "D" + n.Length, Ciudad = b ? "Puno" : null, Notas = { "x", b ? "y" : "z" } };
        return p with { Edad = p.Edad + 1, Ciudad = p.Ciudad ?? (b ? "nada" : "Lima") };
    }

    static unsafe void Main()
    {
        foreach (var b in new Base[] { new Etiqueta(new[] { 1, 2 }.AsEnumerable()), new Etiqueta(Enumerable.Range(0, 3).Where(x => x > 0)), new Etiqueta((object)"hola"), new Etiqueta((object)4), new Etiqueta(1), new Etiqueta(12), new Etiqueta("abc", "de"), new Etiqueta(new[] { 4, 9 }), new Etiqueta(new DateTime(2024, 5, 1)), new ConCampos(), new ConCampos(8) })
            Console.WriteLine(b.Info);
        Traza.Muestra("orden");
        try { new Etiqueta(3); } catch (ArgumentException e) { Console.WriteLine(e.Message); }
        Traza.Muestra("fallo");
        int* q = stackalloc int[] { 21, 22 };
        Console.WriteLine(new Puntero(q, 0).Info + new Puntero(q, 1).Info + new Puntero(q, 5).Info);
        for (int i = 0; i < 5; i += 2) { var o = Crea(i); Console.WriteLine($"{o.A} {o.B} {o.Otra?.A} {o.Otra?.B}"); }
        Traza.Muestra("init");
        Console.WriteLine(Completa(default, true) + " " + Completa(new(false, "x") { Fin = "z" }, false));
        var f = Ficha("Pérez Juan", true);
        Console.WriteLine(f + string.Join(",", f.Notas));
        Console.WriteLine(Ficha("Quispe Rosa", false));
    }
}
