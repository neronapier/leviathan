import java.util.Arrays;

/** Aritmética, conversiones, arreglos y literales. */
public class Numeros {
    static byte b = 120;
    static short s = -5;
    static char c = 'ñ';
    static long l = 1L << 40;
    static float f = 1.1f;
    static double d = Double.MIN_VALUE;
    static final int[] TABLA = {3, 1, 4, 1, 5, 9, 2, 6};
    static final long[][] MATRIZ = {{1, 2}, {3}, {}};
    static final boolean[] BANDERAS = {true, false, true};
    static final char[] LETRAS = {'a', '\n', '\'', '\\', '"', '\u0000', 'é'};

    static int conv(double x) { return (int) x + (byte) x + (short) (x * 3) + (char) (int) x; }

    static void compuestas() {
        b += 10; s -= 40000; c++; l >>>= 3; f *= 2; d /= 2; b >>= 1; s = (short) (s + 1); c += 1;
        int i = 7; i += 3.7; i <<= 33; i = i++ + ++i; i = -i; i = ~i; i ^= 0xff;
        long m = 5; m += i; m = m * i - 2; m = -m;
        System.out.println(b + " " + s + " " + (int) c + " " + l + " " + f + " " + d + " " + i + " " + m);
        int[] v = {1, 2, 3}; int k = 0;
        v[k++] += 5; v[k++]++; v[k] = v[--k] = 8; v[k] ^= 3;
        System.out.println(Arrays.toString(v) + k);
        byte[] bs = {1, 2, -3}; bs[1] += 300; bs[2]--; bs[0] = (byte) (bs[0] << 7);
        System.out.println(Arrays.toString(bs));
    }

    static String comparar(double x, double y) {
        String r = "";
        if (x < y) r += "<"; if (x > y) r += ">"; if (x <= y) r += "≤"; if (x >= y) r += "≥"; if (x == y) r += "="; if (x != y) r += "≠";
        if (!(x < y)) r += "n<"; if (!(x >= y)) r += "n≥";
        return r + (x < y ? 1 : 2) + (x < y && y > 3 || x != x);
    }

    static int bits(int x) {
        int n = 0;
        while (x != 0) { n += x & 1; x >>>= 1; }
        return n;
    }

    static boolean logica(boolean a, boolean b2) { boolean r = a & b2 | !a; r ^= b2; r |= a; r &= !b2 || a; return r; }

    static double mezcla(int i, long j, float g, double h, char ch) { return i / 2 + j % 7 + g * i - h / j + ch * 2 + 'a' + (i + 0.5f) + (1 - i) - (2 - (3 - i)); }

    static Object caja(int i) { Integer x = i; Long y = (long) i; Character z = (char) i; x++; Object o = i > 60 ? x : "no"; return x + y + z + " " + o + x.equals(i + 1) + (x == i + 1); }

    static int sobre(long x) { return 1; }
    static int sobre(Integer x) { return 2; }
    static int sobre(Object x) { return 3; }
    static int sobre(int... x) { return 4; }
    static int sobre(char x) { return 5; }
    static int sobre2(double x) { return 1; }
    static int sobre2(Object x) { return 2; }

    public static void main(String[] args) {
        System.out.println(conv(300.7) + " " + conv(-1.5) + " " + conv(Double.NaN) + " " + conv(1e30));
        compuestas();
        double[] ds = {1, 2, Double.NaN, Double.POSITIVE_INFINITY, -0.0, 0.0};
        for (double x : ds) for (double y : ds) System.out.print(comparar(x, y) + " ");
        System.out.println();
        System.out.println(bits(-1) + bits(1234567) + " " + logica(true, false) + logica(false, true) + logica(true, true) + logica(false, false));
        System.out.println(mezcla(7, 100L, 2.5f, 1e3, 'z'));
        System.out.println(caja(65) + " " + caja(50));
        byte q = 3; char w = 'w'; Integer e = 5;
        System.out.println("" + sobre(q) + sobre(w) + sobre(e) + sobre(5) + sobre(5L) + sobre(2.0) + sobre() + sobre(1, 2) + sobre((Object) e) + sobre((long) w) + sobre2(1) + sobre2(e) + sobre2((Object) 1));
        System.out.println(Arrays.toString(TABLA) + Arrays.deepToString(MATRIZ) + Arrays.toString(BANDERAS) + LETRAS.length + (int) LETRAS[5] + LETRAS[6]);
        System.out.println(Integer.MIN_VALUE + " " + Long.MIN_VALUE + " " + Integer.MAX_VALUE + " " + Float.MAX_VALUE + " " + 1e-10 + " " + 1.0e20f + " " + 0x1.8p1 + " " + Float.NaN + (-2147483648 == Integer.MIN_VALUE));
        int[][][] cubo = new int[2][3][]; cubo[1][2] = new int[] {4}; System.out.println(cubo[1][2][0] + cubo.length + cubo[0].length);
        long suma = 0; for (int i = 0; i < 100000; i++) { suma += i * i; suma ^= suma << 1; } System.out.println(suma);
        System.out.println(7 / 2 * 2 + 7 % 4 - -3 + (5 - (3 - 1)) + (char) ('a' + 1) + (1 + 2) + "x" + 1 + 2 + 'c' + null + 1.0f + 2L + true);
        String t = null; t += "z"; t += 1 + 2; t += 'c'; System.out.println(t);
        System.out.println(Long.compare(l, 3) + (l > 5 ? "mayor" : "menor") + (float) l + (int) l + (l == 0));
        System.out.println(-(-5) + - -3 + ~-1 + (-5 >> 1) + (-5 >>> 28) + (-5 / 2) + (-5 % 3) + " " + (5 & 3 | 4 ^ 1));
    }
}
