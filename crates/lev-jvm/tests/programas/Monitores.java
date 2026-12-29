// Escrituras dentro de `finally` y de `synchronized` que se leen en el `catch` de fuera, y monitores anidados.
public class Monitores {
    static int n;
    static void f(int k) { if (k > 0) throw new IllegalStateException("k" + k); n++; }
    static int uno(int k) {
        int x = 0;
        try {
            try { x = 1; f(k); x = 5; } finally { x = x + 10; }
        } catch (IllegalStateException e) { return x; }
        return x * 100;
    }
    static int dos(int k) {
        int x = 0, y = 7;
        try {
            try { x = 1; f(k); } finally { y = x; x = k + 3; n += y; }
            f(k - 1);
        } catch (RuntimeException e) { return x * 1000 + y; }
        return x - y;
    }
    static int tres(Object a, int k) {
        int x = 0;
        try {
            synchronized (a) { x = 2; f(k); x = 4; }
        } catch (IllegalStateException e) { x += 50; }
        return x;
    }
    public static void main(String[] a) {
        for (int i = 0; i < 3; i++) { System.out.println(uno(i)); System.out.println(dos(i)); System.out.println(tres(new Object(), i)); }
        System.out.println(n); 
        Object o = new Object();
        for (int i = 0; i < 4; i++) {
            System.out.println(anidado(o, new Object(), i) + " " + Thread.holdsLock(o));
        }
    }
    static int anidado(Object a, Object b, int n) {
        int total = 0;
        for (int i = 0; i < n + 2; i++) {
            synchronized (a) {
                total += i;
                try {
                    synchronized (b) {
                        if (i == 3) throw new IllegalStateException("i" + i);
                        total += 100;
                    }
                } catch (IllegalStateException e) {
                    total += 1000;
                } finally {
                    total++;
                }
            }
            if (Thread.holdsLock(a) || Thread.holdsLock(b)) throw new AssertionError("monitor sin soltar");
        }
        return total;
    }
}
