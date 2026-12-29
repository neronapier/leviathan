import java.util.ArrayList;
import java.util.List;

/** Bucles, saltos etiquetados, switch, excepciones y sincronización. */
public class Flujo {
    static final Object LLAVE = new Object();
    static int cuenta;

    static int bucles(int n) {
        int r = 0;
        fuera:
        for (int i = 0; i < n; i++) {
            int j = 0;
            while (true) {
                if (j > i) continue fuera;
                if (i * j > 40) break fuera;
                r += i ^ j;
                j++;
                if (j == 7) break;
            }
            r -= 3;
        }
        do {
            r--;
            if (r % 5 == 0) continue;
            r -= 2;
        } while (r > 100);
        for (int a = 0, b = 10; a < b; a++, b--) r += a * b;
        for (;;) { if (r++ > 50) break; }
        return r;
    }

    static String clasico(int k) {
        StringBuilder sb = new StringBuilder();
        switch (k) {
            case 1: sb.append("uno");
            case 2: sb.append("dos"); break;
            case 3: case 4: { int z = k * 2; sb.append(z); break; }
            case -100: return "cien";
            case 1000000: sb.append("mill");
            default: sb.append("def");
        }
        return sb.append('.').toString();
    }

    static int cadenas(String s) {
        switch (s) {
            case "Aa": return 1;
            case "BB": return 2;
            case "lima": case "puno": return 3;
            default: return s.length() * 10;
        }
    }

    static int flecha(String s) {
        return switch (s) {
            case "a", "b" -> 1;
            case "c" -> { int t = 0; for (char c : s.toCharArray()) t += c; yield t; }
            default -> throw new IllegalArgumentException("mal: " + s);
        };
    }

    static int fin(int k) {
        int r = 0;
        for (int i = 0; i < 6; i++) {
            try {
                r += 1;
                if (i == k) continue;
                if (i == k + 2) break;
                if (i == k + 3) return r;
                if (i == 1) throw new IllegalStateException("i" + i);
                r += 10;
            } catch (IllegalStateException | IllegalArgumentException e) {
                r += e.getMessage().length() * 100;
            } finally {
                r += 1000;
                cuenta++;
            }
        }
        return r;
    }

    static int finRet() {
        int x = 1;
        try { x = 2; return x; } finally { x = 3; cuenta += x; }
    }

    @SuppressWarnings("finally")
    static int finAnula() { try { throw new RuntimeException("no"); } finally { return 9; } }

    static String anidado(int k) {
        String s = "";
        try {
            try {
                if (k == 0) throw new java.io.IOException("io");
                if (k == 1) throw new ArithmeticException("ar");
                s += "bien";
            } catch (java.io.IOException e) {
                s += "I" + e.getMessage();
                throw new RuntimeException(e);
            } finally {
                s += "f1";
            }
        } catch (ArithmeticException e) {
            s += "A";
        } catch (RuntimeException e) {
            s += "R" + e.getCause().getMessage();
        } finally {
            s += "f2";
        }
        return s;
    }

    static class Rec implements AutoCloseable {
        final String n; final List<String> l;
        Rec(String n, List<String> l) { this.n = n; this.l = l; l.add("abre " + n); }
        public void close() { l.add("cierra " + n); if (n.equals("mala")) throw new IllegalStateException("cierre"); }
    }

    static List<String> recursos(boolean falla) {
        List<String> l = new ArrayList<>();
        try (Rec a = new Rec("a", l); Rec c = new Rec(falla ? "mala" : "b", l)) {
            l.add(a.n + c.n);
            if (falla) throw new RuntimeException("cuerpo");
        } catch (RuntimeException e) {
            l.add(e.getMessage() + e.getSuppressed().length);
        } finally {
            l.add("fin");
        }
        return l;
    }

    static int sinc(int n) {
        int r = 0;
        synchronized (LLAVE) {
            for (int i = 0; i < n; i++) { if (i == 5) return r; r += i; }
        }
        synchronized (Flujo.class) { r *= 2; }
        return r;
    }

    static boolean corto(int a, int b, String s) {
        if ((a > 1 && b > 2 || s != null) && !(a == b || s == null && b < 0)) return a < b ? s == null : b != 3;
        return a == 0 ^ b == 0;
    }

    static int ternarios(int a, int b) {
        int m = a > b ? a > 10 ? 1 : 2 : b > 10 ? 3 : 4;
        int k = (a & 1) == 0 && b > 0 ? a : b;
        return m * 100 + k + (a == b ? 1 : 0);
    }

    static long collatz(long n) {
        long pasos = 0;
        while (n != 1L) { n = (n & 1L) == 0L ? n >> 1 : 3 * n + 1; ++pasos; }
        return pasos;
    }

    static int buscar(int[][] m, int x) {
        int res = -1;
        busca: {
            for (int[] f : m) for (int v : f) if (v == x) { res = v * 2; break busca; }
            res = -5;
        }
        return res;
    }

    public static void main(String[] args) {
        for (int n = 0; n < 12; n += 3) System.out.println("bucles " + bucles(n));
        for (int k : new int[] {1, 2, 3, 4, 5, -100, 1000000}) System.out.println(clasico(k));
        for (String s : new String[] {"Aa", "BB", "lima", "puno", "otra"}) System.out.println(cadenas(s));
        System.out.println(flecha("a") + flecha("c"));
        try { flecha("z"); } catch (IllegalArgumentException e) { System.out.println(e.getMessage()); }
        for (int k = -3; k < 6; k++) System.out.println("fin " + fin(k) + " " + cuenta);
        System.out.println(finRet() + " " + finAnula() + " " + cuenta);
        for (int k = 0; k < 3; k++) System.out.println(anidado(k));
        System.out.println(recursos(false) + " " + recursos(true));
        System.out.println(sinc(3) + " " + sinc(9));
        for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) System.out.print(corto(a, b, a == 2 ? null : "x") + " " + ternarios(a * 6, b * 6) + ";");
        System.out.println();
        System.out.println(collatz(27) + " " + buscar(new int[][] {{1, 2}, {3}}, 3) + buscar(new int[][] {{1}}, 3));
    }
}
