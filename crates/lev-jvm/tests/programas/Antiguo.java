import java.util.*;
import java.util.function.*;

/** Construcciones de Java 8: internas con accesos sintéticos, recursos, assert, genéricos y saltos con etiqueta. */
public class Antiguo<T extends Comparable<T>> implements Iterable<T> {
    private T[] datos;
    private int n;
    private static int abiertos;
    protected volatile long marca = 7L;

    @SuppressWarnings("unchecked")
    Antiguo(int cap) { datos = (T[]) new Comparable[cap]; }

    boolean pon(T t) {
        if (n == datos.length) datos = Arrays.copyOf(datos, n * 2 + 1);
        int i = n++;
        while (i > 0 && datos[i - 1].compareTo(t) > 0) { datos[i] = datos[i - 1]; i--; }
        datos[i] = t;
        return i == n - 1;
    }

    private class Cursor implements Iterator<T> {
        private int k;
        public boolean hasNext() { return k < n; }
        public T next() { if (k >= n) throw new NoSuchElementException("fin " + k); marca += k; return datos[k++]; }
        @Override public void remove() { throw new UnsupportedOperationException(); }
    }
    public Iterator<T> iterator() { return new Cursor(); }

    static class Puerta implements AutoCloseable {
        private final String nombre; private final boolean falla;
        Puerta(String nombre, boolean falla) { this.nombre = nombre; this.falla = falla; abiertos++; }
        String lee(int k) { if (k < 0) throw new IllegalArgumentException(nombre + k); return nombre + k; }
        @Override public void close() { abiertos--; if (falla) throw new IllegalStateException("cierra " + nombre); }
    }

    static String recursos(int k, boolean falla) {
        StringBuilder sb = new StringBuilder();
        try (Puerta a = new Puerta("a", false); Puerta b = new Puerta("b", falla)) {
            sb.append(a.lee(k)).append(b.lee(k - 1));
            if (k == 5) return sb.append("!").toString();
        } catch (IllegalArgumentException | IllegalStateException e) {
            sb.append(e.getMessage()).append(e.getSuppressed().length);
        } finally {
            sb.append('/').append(abiertos);
        }
        return sb.toString();
    }

    enum Op implements IntBinaryOperator {
        SUMA("+") { public int applyAsInt(int a, int b) { return a + b; } },
        RESTA("-") { public int applyAsInt(int a, int b) { return a - b; } },
        POT("^") { public int applyAsInt(int a, int b) { int r = 1; for (; b > 0; b >>= 1) { if ((b & 1) != 0) r *= a; a *= a; } return r; } };
        final String s;
        Op(String s) { this.s = s; }
        static Op de(String s) { for (Op o : values()) if (o.s.equals(s)) return o; return null; }
    }

    static int calcula(String expr) {
        Deque<Integer> pila = new ArrayDeque<>();
        for (String t : expr.split(" ")) {
            Op o = Op.de(t);
            if (o == null) { pila.push(Integer.parseInt(t)); continue; }
            int b = pila.pop(), a = pila.pop();
            pila.push(o.applyAsInt(a, b));
        }
        return pila.pop();
    }

    static String clase(Op o) {
        switch (o) {
            case SUMA: case RESTA: return "aditiva";
            case POT: return "potencia";
            default: throw new AssertionError(o);
        }
    }

    static <K, V extends Comparable<? super V>> List<K> porValor(Map<K, V> m) {
        List<Map.Entry<K, V>> l = new ArrayList<>(m.entrySet());
        Collections.sort(l, new Comparator<Map.Entry<K, V>>() {
            private int veces;
            @Override public int compare(Map.Entry<K, V> a, Map.Entry<K, V> b) { veces++; return a.getValue().compareTo(b.getValue()); }
        });
        List<K> r = new ArrayList<>();
        l.forEach(e -> r.add(e.getKey()));
        return r;
    }

    static int primos(int max) {
        int c = 0;
        fuera:
        for (int i = 2; i < max; i++) {
            for (int j = 2; j * j <= i; j++) if (i % j == 0) continue fuera;
            c++;
            if (c > 50) break fuera;
        }
        return c;
    }

    static long mezcla(byte b, short s, char c, int i, long l, float f, double d) {
        b += 3; s -= b; c++; i ^= c << 3; l |= (long) i << 33; f *= 1.5f; d = d / f - s % 7;
        return l + (long) d + b + (i >>> 2) + (c > 'm' ? 1 : -1) + (~s & 0xff);
    }

    static synchronized Object[] matriz() {
        int[][] m = {{1, 2, 3}, {}, {4}};
        m[0][1] += 5; m[2][0]++;
        int s = 0;
        for (int[] f : m) for (int x : f) s = s * 31 + x;
        assert s > 0 : "nunca " + s;
        return new Object[] {s, m.length, new long[2][3][].length, String[].class.getName(), int.class};
    }

    static Supplier<Supplier<String>> anidada(String quien) {
        return () -> { String u = quien.toUpperCase(); return () -> u + quien; };
    }

    static int captura(Object o) {
        int r = 0;
        try {
            r = 1;
            r = ((String) o).length();
            try { r = r / (r - 3); } catch (ArithmeticException e) { r = -100; throw new RuntimeException("x" + r, e); }
        } catch (ClassCastException | NullPointerException e) {
            r = r * 10 + (e instanceof ClassCastException ? 1 : 2);
        } catch (RuntimeException e) {
            r = r - e.getMessage().length();
        }
        return r;
    }

    public static void main(String[] args) {
        Antiguo<String> a = new Antiguo<>(1);
        for (String s : "quinua papa oca mashua olluco".split(" ")) System.out.print(a.pon(s) + " ");
        for (String s : a) System.out.print(s + ",");
        System.out.println(a.marca);
        Iterator<String> it = a.iterator();
        try { while (true) it.next(); } catch (NoSuchElementException e) { System.out.println(e.getMessage()); }
        for (int k : new int[] {-1, 0, 1, 5}) System.out.println(recursos(k, false) + " " + recursos(k, true));
        System.out.println(calcula("2 10 ^ 24 - 3 +") + " " + clase(Op.POT) + clase(Op.RESTA));
        Map<String, Integer> m = new LinkedHashMap<>();
        m.put("Pérez Juan", 3); m.put("Gonzales Alberto", 1); m.put("Quispe Rosa", 2);
        System.out.println(porValor(m));
        System.out.println(primos(100) + " " + primos(100000));
        System.out.println(mezcla((byte) 126, (short) -5, 'z', 77, 1L << 40, 2.5f, 1e6));
        System.out.println(Arrays.toString(matriz()));
        System.out.println(anidada("ana").get().get());
        System.out.println(captura("hola") + " " + captura("sol") + " " + captura(null) + " " + captura(3));
    }
}
