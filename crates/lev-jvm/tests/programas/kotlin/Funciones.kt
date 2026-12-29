// Extensiones, lambdas (también inline), valores por defecto, operadores y funciones locales.
fun String.gira(veces: Int = 1, sep: String = "-"): String {
    var r = this
    repeat(veces) { r = r.reversed() + sep }
    return r
}

val List<Int>.media: Double get() = if (isEmpty()) 0.0 else sum().toDouble() / size

infix fun Int.elevado(n: Int): Long { var r = 1L; for (i in 1..n) r *= this; return r }

inline fun <T> mide(nombre: String, bloque: () -> T): T {
    println("entra $nombre")
    try {
        return bloque()
    } finally {
        println("sale $nombre")
    }
}

inline fun <reified T> cuenta(v: List<Any?>): Int = v.count { it is T }

inline fun transforma(v: IntArray, crossinline f: (Int) -> Int): () -> Int {
    val o = object : () -> Int { override fun invoke(): Int = v.sumOf { f(it) } }
    return o
}

fun busca(v: List<String>, x: String): Int {
    v.forEachIndexed { i, s -> if (s == x) return i }
    return -1
}

fun primero(v: List<List<Int>>): Int {
    fuera@ for (a in v) {
        for (b in a) {
            if (b < 0) continue@fuera
            if (b > 10) return b
            if (b == 7) break@fuera
        }
    }
    return 0
}

data class Punto(val x: Int, val y: Int) : Comparable<Punto> {
    operator fun plus(o: Punto) = Punto(x + o.x, y + o.y)
    operator fun unaryMinus() = Punto(-x, -y)
    operator fun get(i: Int) = if (i == 0) x else y
    operator fun contains(v: Int) = v == x || v == y
    override fun compareTo(other: Punto) = compareValuesBy(this, other, { it.x }, { it.y })
}

fun suma(vararg v: Int, base: Int = 100, f: (Int) -> Int = { it }): Int = base + v.sumOf(f)

tailrec fun mcd(a: Int, b: Int): Int = if (b == 0) a else mcd(b, a % b)

fun compone(f: (Int) -> Int, g: (Int) -> String): (Int) -> String = { g(f(it)) }

fun contador(): Pair<() -> Int, (Int) -> Unit> {
    var n = 0
    return Pair({ ++n }, { n += it })
}

fun String.construye(b: StringBuilder.() -> Unit) = StringBuilder(this).apply(b).toString()

open class Base(val a: Int, b: String = "b$a") {
    val texto = b
    open fun con(x: Int = a, y: String = texto) = "$x$y"
}
class Hija(z: Int) : Base(z * 2) {
    override fun con(x: Int, y: String) = "hija " + super.con(x, y)
}

fun main() {
    println("abc".gira() + " " + "abc".gira(2) + " " + "abc".gira(sep = "/"))
    println("${listOf(1, 2, 4).media} ${emptyList<Int>().media} ${3 elevado 5}")
    println(mide("uno") { 40 + 2 })
    println(mide("dos") { if (busca(listOf("a", "b"), "b") == 1) "sí" else "no" })
    println(cuenta<String>(listOf(1, "a", null, "b")).toString() + cuenta<Int>(listOf(1, "a")))
    println(transforma(intArrayOf(1, 2, 3)) { it * it }())
    println("${busca(listOf("x"), "z")} ${primero(listOf(listOf(1, -1, 50), listOf(3, 12)))} ${primero(listOf(listOf(7), listOf(12)))}")
    val p = Punto(1, 2) + -Punto(4, 4)
    println("$p ${p[0]} ${-2 in p} ${p < Punto(0, 0)} ${listOf(Punto(2, 1), Punto(1, 9), Punto(1, 3)).sorted()}")
    println("${suma(1, 2, 3)} ${suma(1, 2, base = 0)} ${suma(1, 2, f = { it * 10 })} ${suma(*intArrayOf(4, 5), base = 1)}")
    println("${mcd(84, 36)} ${compone({ it + 1 }, Int::toString)(4)}")
    val (sube, pone) = contador()
    sube(); pone(10)
    println(sube())
    println("hola".construye { append(' ').append(size()); reverse() })
    fun local(n: Int): Int = if (n < 2) n else local(n - 1) + local(n - 2)
    println(local(12))
    println("${Base(3).con()} ${Hija(2).con(y = "!")} ${Hija(5).con(1)}")
    println((1..20).filter { it % 3 == 0 }.map(Int::toString).groupBy { it.length }.mapValues { (_, v) -> v.size })
    val m = sortedMapOf("b" to 2, "a" to 1)
    for ((k, v) in m) print("$k=$v;")
    println(m.entries.fold("") { a, (k, v) -> a + k + v })
    println(with(p) { x * y }.let { it + 1 }.also { println("vale $it") }.takeIf { it > 100 } ?: "poco")
}

private fun StringBuilder.size() = length
