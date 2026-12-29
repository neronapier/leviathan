// Rangos, etiquetas, try como expresión, plantillas, arrays, sin signo, conversiones y cadenas.
class Recurso(val n: String) : AutoCloseable {
    fun usa(x: Int): Int { if (x == 0) throw IllegalArgumentException("cero en $n"); return 10 / x }
    override fun close() = println("cierra $n")
}

fun parte(s: String): Int = try { s.toInt() } catch (e: NumberFormatException) { -s.length } finally { print("·") }

fun rangos(): String {
    val b = StringBuilder()
    for (i in 1..5) b.append(i)
    for (i in 10 downTo 1 step 4) b.append(',').append(i)
    for (i in 0 until 6 step 2) b.append(';').append(i)
    for (c in 'a'..'e') b.append(c)
    for (i in 3L..5L) b.append(i)
    for ((i, x) in arrayOf("p", "q").withIndex()) b.append(i).append(x)
    for (i in b.indices.reversed()) if (i % 7 == 0) b.setCharAt(i, '#')
    var n = 3
    do { b.append(n--) } while (n > 0)
    return b.toString()
}

fun nota(x: Int) = when {
    x < 0 -> "negativo"
    x in 1..4 || x == 0 -> "bajo"
    x !in 5..7 -> "alto"
    else -> "medio"
}

fun mes(s: String) = when (s) {
    "enero", "marzo" -> 31
    "febrero" -> 28
    "Aa", "BB" -> 0
    else -> { val n = s.length; n * n }
}

fun matriz(n: Int): Array<IntArray> = Array(n) { f -> IntArray(n) { c -> f * n + c } }

fun nulos(a: String?, b: Any?): String {
    val x = a?.trim()?.takeIf { it.isNotEmpty() } ?: return "sin a"
    val y = (b as? Number)?.toInt() ?: b?.toString()?.length ?: 0
    return x + y
}

@Synchronized fun sincro(l: Any): Int = synchronized(l) { l.hashCode().let { if (it == 0) return 0; 1 } }

fun main() {
    println(rangos())
    println(listOf(-1, 0, 3, 6, 9).map(::nota))
    println("${parte("12")} ${parte("abc")}")
    println(listOf("marzo", "febrero", "Aa", "BB", "C#").map { mes(it) })
    println(matriz(3).joinToString("/") { it.joinToString("") })
    println("${nulos(" a ", 4.7)} ${nulos("", 1)} ${nulos("b", "largo")} ${nulos("c", null)}")
    try { Recurso("r").use { r -> println(r.usa(3)); println(r.usa(0)) } } catch (e: IllegalArgumentException) { println(e.message) }
    val u: UInt = 4_000_000_000u
    val ub: UByte = 200u
    println("$u ${u / 3u} ${ub.toInt()} ${ub + 100u} ${(u.toInt())} ${u > 5u}")
    println("${'a' + 2} ${'z' - 'a'} ${5 / 2.0} ${7.toByte()} ${300.toByte()} ${'A'.code} ${1 shl 5 or 3} ${-17 ushr 28} ${5L xor 1}")
    val texto = """
        |uno
        |  dos ${1 + 1}
    """.trimMargin()
    println(texto)
    var total = 0
    exterior@ for (i in 0..5) {
        var j = 0
        while (true) {
            if (j > i) continue@exterior
            if (i * j == 12) break@exterior
            total += i * j++
        }
    }
    println(total)
    val a = arrayOf<Any>(1, "dos", 3.0f, 'c', 5L, intArrayOf(1, 2))
    println(a.map { when (it) { is Int -> it + 1; is String -> it.length; is Float -> it / 2; is IntArray -> it.sum(); else -> it } })
    println(sincro("x"))
    val m = HashMap<String, MutableList<Int>>()
    for (i in 1..6) m.getOrPut(if (i % 2 == 0) "par" else "impar") { mutableListOf() } += i
    println(m.toSortedMap())
    val f: Double = Double.NaN
    println("${f == f} ${f.equals(f)} ${0.0 == -0.0} ${(0.0 as Any) == (-0.0 as Any)} ${1.0.compareTo(2.0)}")
}
