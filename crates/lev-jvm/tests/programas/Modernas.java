import java.util.*;
import java.util.function.*;
import java.util.stream.*;

/** Registros, interfaces selladas, patrones, enumeraciones, lambdas y bloques de texto. */
public class Modernas {
    sealed interface Figura permits Circulo, Rect, Grupo {}
    record Circulo(double r) implements Figura { Circulo { if (r < 0) throw new IllegalArgumentException("radio " + r); } }
    record Rect(double a, double h) implements Figura { static Rect cuadrado(double x) { return new Rect(x, x); } double area() { return a * h; } }
    record Grupo(String nombre, List<Figura> partes) implements Figura { public String toString() { return nombre + partes.size(); } }
    record Par<A, B extends Comparable<B>>(A a, B b) { Par<B, B> doble() { return new Par<>(b, b); } }
    record Varios(int... xs) {}

    enum Op implements IntBinaryOperator {
        SUMA("+") { public int applyAsInt(int a, int b) { return a + b; } },
        RESTA("-") { public int applyAsInt(int a, int b) { return a - b; } },
        POT("^") { @Override public int applyAsInt(int a, int b) { int r = 1; while (b-- > 0) r *= a; return r; } };
        final String signo;
        private static final Map<String, Op> POR = new HashMap<>();
        static { for (Op o : values()) POR.put(o.signo, o); }
        Op(String s) { signo = s; }
        static Op de(String s) { return POR.get(s); }
    }
    enum Dia { LUN, MAR, MIE, DOM; boolean libre() { return this == DOM; } }

    static double area(Figura f) {
        return switch (f) {
            case Circulo c -> Math.PI * c.r() * c.r();
            case Rect(double a, double h) when a == h -> a * a;
            case Rect r -> r.area();
            case Grupo(String n, List<Figura> ps) -> ps.stream().mapToDouble(Modernas::area).sum();
        };
    }

    static String tipo(Object o) {
        return switch (o) {
            case null -> "nulo";
            case String s when s.isEmpty() -> "vacía";
            case String s -> "cadena " + s.length();
            case Integer i when i > 100 && i < 200 -> "medio " + i;
            case Integer i -> "entero " + (i + 1);
            case int[] v -> "arreglo " + v.length;
            case Dia d when d.libre() -> "fiesta";
            case Dia d -> "día " + d;
            case Par<?, ?>(String a, Integer b) -> "par " + a + b;
            default -> o.getClass().getSimpleName();
        };
    }

    static int laboral(Dia d) {
        switch (d) {
            case LUN: case MAR: return 1;
            case DOM: return 0;
            default: return -1;
        }
    }
    static String flechaEnum(Dia d) { return switch (d) { case LUN -> "l"; case MAR, MIE -> "m"; case DOM -> "d"; }; }

    static String patrones(Object o) {
        if (!(o instanceof String s)) return "no";
        if (o instanceof String t && t.length() > 3 || s.equals("abc")) return s.toUpperCase();
        return s + "?";
    }

    static <T extends Comparable<T>> T mayor(Collection<? extends T> c) {
        T m = null;
        for (T x : c) if (m == null || x.compareTo(m) > 0) m = x;
        return m;
    }

    static Supplier<Supplier<String>> anid(String base) { int k = base.length(); return () -> { String z = base + k; return () -> z + base; }; }

    interface Tri<A, B, C, R> { R ap(A a, B b, C c); default <V> Tri<A, B, C, V> luego(Function<? super R, ? extends V> f) { return (a, b, c) -> f.apply(ap(a, b, c)); } }

    int campo = 3;
    IntSupplier delObjeto() { return () -> campo * 2; }
    Function<Integer, int[]> creador = int[]::new;

    public static void main(String[] args) {
        Figura g = new Grupo("g", List.of(new Circulo(1), new Rect(2, 3), Rect.cuadrado(4)));
        System.out.printf(Locale.ROOT, "%.3f %s %s%n", area(g), g, new Rect(1, 2));
        try { new Circulo(-1); } catch (IllegalArgumentException e) { System.out.println(e.getMessage()); }
        for (Object o : new Object[] {null, "", "hola", 150, 7, new int[2], Dia.DOM, Dia.MAR, new Par<>("p", 4), new Par<>(1, 2), 2.5}) System.out.println(tipo(o));
        for (Op o : Op.values()) System.out.println(o + o.signo + o.applyAsInt(7, 3) + o.ordinal() + Op.valueOf(o.name()));
        System.out.println(Op.de("-") + " " + new Par<>("x", 9).doble() + new Varios(1, 2).xs().length);
        for (Dia d : Dia.values()) System.out.print(laboral(d) + flechaEnum(d) + d.libre() + " ");
        System.out.println();
        for (Object o : List.of("abc", "abcd", "ab", 3)) System.out.print(patrones(o) + " ");
        System.out.println(mayor(List.of(3, 9, 4)) + mayor(Arrays.asList("b", "z", "c")));
        System.out.println(anid("ab").get().get());
        Tri<Integer, Integer, Integer, Integer> t = (a, b, c) -> a * b + c;
        System.out.println(t.luego(x -> "r" + x).ap(2, 3, 4));
        Map<Boolean, List<String>> m = Stream.of("uno", "dos", "tres", "cuatro").collect(Collectors.partitioningBy(s -> s.length() > 3, Collectors.mapping(String::toUpperCase, Collectors.toList())));
        System.out.println(m);
        TreeMap<Integer, Long> h = Stream.of("a", "bb", "cc", "ddd").collect(Collectors.groupingBy(String::length, TreeMap::new, Collectors.counting()));
        for (Map.Entry<Integer, Long> e : h.entrySet()) System.out.print(e.getKey() + "=" + e.getValue() + ";");
        System.out.println(IntStream.rangeClosed(1, 5).mapToObj(i -> "n" + i).collect(Collectors.joining(",", "[", "]")));
        List<String> ns = new ArrayList<>(List.of("Pérez Juan", "Gonzales Alberto", "Quispe Rosa"));
        ns.sort(Comparator.comparing(String::length).thenComparing(Comparator.reverseOrder()));
        ns.removeIf(s -> s.startsWith("P"));
        System.out.println(ns + """
            texto "de" bloque\tcon tab
              y sangría""");
        Modernas o = new Modernas(); o.campo = 21;
        System.out.println(o.delObjeto().getAsInt() + o.creador.apply(3).length);
        BiFunction<String, Integer, Character> bf = String::charAt; Supplier<List<String>> sl = ArrayList::new; Runnable r = () -> System.out.println("corre"); r.run();
        System.out.println(bf.apply("xyz", 1) + "" + sl.get().size());
        UnaryOperator<UnaryOperator<Integer>> dos = q -> x -> q.apply(q.apply(x)); System.out.println(dos.apply(x -> x * 3).apply(2));
        Optional<String> op = ns.stream().filter(s -> s.contains("z")).findFirst(); System.out.println(op.map(s -> s.split(" ")[0]).orElseGet(() -> "nada"));
        var acum = new int[1]; IntStream.range(0, 5).forEach(i -> acum[0] += i); System.out.println(acum[0]);
        System.out.println(new Par<>("a", "b").equals(new Par<>("a", "b")) + " " + new Par<>("a", "b").hashCode());
    }
}
