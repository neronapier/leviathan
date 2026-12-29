package tienda;

import java.util.function.IntUnaryOperator;

public class Tienda {
    interface Precio { int valor(); }
    static abstract class Articulo implements Precio {
        protected int base;
        Articulo(int b) { base = b; }
        String ver() { return "articulo " + valor(); }
    }
    static class Libro extends Articulo {
        static int vendidos;
        Libro(int b) { super(b); }
        public int valor() { return base * 4 / 100 + base; }
        String ver() { vendidos++; return super.ver(); }
    }
    static final class Pan extends Articulo {
        Pan() { super(1); }
        public int valor() { return Tienda.redondear(base); }
    }
    static int total;
    static native int cobrar(int importe, String cliente);
    static int redondear(int n) { return n < 0 ? 0 : n; }
    static int sumar(Precio... ps) {
        for (Precio p : ps) total += p.valor();
        return total;
    }
    static int doble(int n, IntUnaryOperator f) { return f.applyAsInt(f.applyAsInt(n)); }
    static int recursiva(int n) { return n < 2 ? n : recursiva(n - 1) + recursiva(n - 2); }
    public static void main(String[] a) {
        Articulo x = new Libro(200);
        Pan p = new Pan();
        System.out.println(x.ver());
        System.out.println(sumar(x, p));
        System.out.println(p.valor());
        System.out.println(doble(3, n -> redondear(n) + recursiva(5)));
        System.out.println(doble(7, Tienda::redondear));
    }
}
