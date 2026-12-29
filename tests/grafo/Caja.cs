// La mitad de C#: tres funciones de fuera, dos de una biblioteca que está al lado y una de otra que no.
using System.Runtime.InteropServices;
namespace Prueba {
    public static class Caja {
        [DllImport("caja", ExactSpelling = true)] static extern int cobrar(int importe);
        [DllImport("caja", EntryPoint = "caja_abrir", ExactSpelling = true)] static extern int Abrir();
        [DllImport("ausente", ExactSpelling = true)] static extern int imprimir(int n);
        public static int Pagar(int n) { return Abrir() + cobrar(n * 3); }
        public static int Recibo(int n) { return imprimir(n); }
    }
}
