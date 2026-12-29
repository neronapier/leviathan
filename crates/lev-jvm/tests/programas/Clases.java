import java.io.Serializable;
import java.lang.annotation.*;
import java.util.*;
import java.util.function.*;

/** Clases internas, locales, anónimas, inicialización, genéricos, herencia y anotaciones. */
public class Clases {
    @Retention(RetentionPolicy.RUNTIME) @Target({ElementType.TYPE, ElementType.METHOD, ElementType.FIELD, ElementType.PARAMETER})
    @interface Marca { String value() default "x"; int[] nums() default {1, 2}; Class<?> tipo() default Object.class; RetentionPolicy pol() default RetentionPolicy.CLASS; Sub sub() default @Sub(n = 3); }
    @Retention(RetentionPolicy.RUNTIME) @interface Sub { int n(); char c() default 'c'; }

    static final List<String> LOG = new ArrayList<>();
    static int s1 = reg("s1"), s2;
    static { s2 = s1 * 2; reg("bloque"); }
    static int s3 = reg("s3");
    int i1 = reg("i1");
    { reg("inst"); }
    int i2 = i1 + 1;
    private int privado = 10;
    static int reg(String s) { LOG.add(s); return LOG.size(); }

    Clases() { this(5); reg("ctor0"); }
    Clases(int x) { super(); i2 += x; reg("ctor1"); }

    class Interna {
        int v = privado++;
        class Honda { int total() { return v * 100 + privado + Clases.this.i2; } }
        Honda honda() { return new Honda(); }
    }
    static class Nodo<T extends Comparable<T>> implements Iterable<T> {
        T val; Nodo<T> izq, der;
        Nodo(T v) { val = v; }
        void pon(T v) { if (v.compareTo(val) < 0) { if (izq == null) izq = new Nodo<>(v); else izq.pon(v); } else if (der == null) der = new Nodo<>(v); else der.pon(v); }
        @Override public Iterator<T> iterator() {
            List<T> l = new ArrayList<>(); rec(this, l::add);
            return new Iterator<T>() { int i = 0; public boolean hasNext() { return i < l.size(); } public T next() { return l.get(i++); } };
        }
        private static <U extends Comparable<U>> void rec(Nodo<U> n, Consumer<? super U> c) { if (n != null) { rec(n.izq, c); c.accept(n.val); rec(n.der, c); } }
    }
    static abstract class Animal {
        protected final String nombre;
        Animal(String n) { nombre = n; }
        abstract String voz();
        public String toString() { return nombre + ":" + voz(); }
    }
    static class Perro extends Animal { Perro() { super("perro"); } String voz() { return "guau"; } }
    static final class Lobo extends Perro { @Override String voz() { return super.voz() + "u"; } String abuelo() { return super.toString(); } }
    interface Saluda { default String hola() { return "hola " + quien(); } String quien(); static Saluda de(String s) { return () -> s; } }
    interface Otra { default String hola() { return "otra"; } }
    static class Ambas implements Saluda, Otra { public String hola() { return Saluda.super.hola() + Otra.super.hola(); } public String quien() { return "yo"; } }

    String locales(int k) {
        final String pre = "p" + k;
        class Local { int n; Local(int n) { this.n = n; } String da() { return pre + n + i1 + (n > 0 ? new Local(n - 1).da() : ""); } }
        Runnable r = new Runnable() { int veces = k; public void run() { reg(pre + veces + privado); } };
        r.run();
        Comparator<String> c = new Comparator<>() { @Override public int compare(String a, String b) { return b.compareTo(a) * k; } };
        String[] v = {"a", "c", "b"}; Arrays.sort(v, c);
        record Tmp(int a, String z) { String j() { return z + a; } }
        enum E { A, B }
        return new Local(2).da() + String.join("", v) + new Tmp(k, "t").j() + E.B;
    }

    static <T, R extends Collection<? super T>> R llenar(R dest, T... xs) { for (T x : xs) dest.add(x); return dest; }
    static <E extends Exception> void tira(Exception e) throws E { throw (E) e; }
    static int gen(Map<String, ? extends List<Integer>> m) { int s = 0; for (var e : m.entrySet()) for (int x : e.getValue()) s += x * e.getKey().length(); return s; }

    @Marca(value = "m", nums = {}, tipo = String[].class, pol = RetentionPolicy.SOURCE, sub = @Sub(n = 9, c = '\n')) public static void marcado(@Marca("arg") int p) {}
    @Deprecated @Marca static volatile transient int raro;

    static class Hilo extends Thread { static int n; public void run() { synchronized (Hilo.class) { n++; } } synchronized void z() { n += 5; } }
    static class Aserta { static int f(int x) { assert x > 0 : "neg " + x; return x; } }

    public static void main(String... args) throws Exception {
        Clases c = new Clases();
        System.out.println(LOG + " " + c.i2 + s1 + s2 + s3);
        Clases.Interna in = c.new Interna(); Clases.Interna.Honda ho = in.new Honda();
        System.out.println(ho.total() + " " + in.honda().total());
        Nodo<String> n = new Nodo<>("m"); for (String s : "q d x a f".split(" ")) n.pon(s);
        StringBuilder sb = new StringBuilder(); for (String s : n) sb.append(s); System.out.println(sb.reverse());
        System.out.println(new Perro() + " " + new Lobo() + new Lobo().abuelo() + new Ambas().hola() + Saluda.de("tú").hola());
        System.out.println(c.locales(3) + LOG.get(LOG.size() - 1));
        Set<Object> so = llenar(new TreeSet<Object>(), "b", "a"); System.out.println(so + "" + llenar(new ArrayList<Number>(), 1, 2.5));
        try { Clases.<RuntimeException>tira(new java.io.IOException("oculta")); } catch (Exception e) { System.out.println(e); }
        System.out.println(gen(Map.of("ab", List.of(1, 2), "c", new ArrayList<>(List.of(5)))));
        for (var m : Clases.class.getDeclaredMethods()) if (m.isAnnotationPresent(Marca.class)) { Marca a = m.getAnnotation(Marca.class); System.out.println(a.value() + a.nums().length + a.tipo() + a.pol() + a.sub().n() + (int) a.sub().c() + ((Marca) m.getParameterAnnotations()[0][0]).value()); }
        Hilo h = new Hilo(); h.start(); h.join(); h.z(); System.out.println(Hilo.n + Aserta.f(3));
        Runnable rs = (Runnable & Serializable) () -> System.out.println("serial"); rs.run(); System.out.println(rs instanceof Serializable);
        Object o = new int[][] {{1}}; int[][] cp = ((int[][]) o).clone(); System.out.println(cp[0][0] + ((Object) c).getClass().getSimpleName());
        char ch = 'a'; ch += 1; ch++; int[] cnt = new int[128]; cnt[ch]++; System.out.println(ch + cnt['c']);
        List<? super Integer> ls = new ArrayList<Number>(); ls.add(4); Object q = ls.get(0); System.out.println(q);
        Integer a1 = 127, a2 = 127; System.out.println((a1 == a2) + " " + a1.equals(a2) + (a1 < 200));
    }
}
