package es.prueba;

/** La mitad de Java de una frontera: tres métodos nativos, dos por su nombre y uno que la biblioteca registra. */
public class Puente {
    static { System.loadLibrary("puente"); }
    static native int sumar(int a, int b);
    native String saludo(String nombre);
    static native long registrada(long x);

    static int pedir(int n) { return sumar(n, 7) + 1; }
    public static void main(String[] a) {
        System.out.println(new Puente().saludo("Pérez Juan") + pedir(a.length) + registrada(4));
    }
}
