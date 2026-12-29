// Monitores, excepciones comprobadas que Kotlin no declara y `finally` cuyas copias usan registros distintos.
import java.io.IOException
import java.util.concurrent.TimeoutException

class Parada(val motivo: String) : IOException("parada: $motivo")

inline fun <R> conCerrojo(c: Any, f: () -> R): R = synchronized(c) { f() }

class Buzon<T : Any>(private val tope: Int) {
    private val dentro = ArrayDeque<T>()

    fun mete(x: T, si: (Int) -> Boolean): Boolean = synchronized(this) {
        if (dentro.size >= tope || !si(dentro.size)) return false
        dentro.addLast(x)
        (this as Object).notifyAll()
        true
    }

    fun saca(): T? {
        synchronized(this) {
            var vueltas = 0
            while (dentro.isEmpty()) {
                if (++vueltas > 2) return null
                (this as Object).wait(1)
            }
            return dentro.removeFirst()
        }
    }
}

fun lanza(n: Int, f: (Int) -> Int): Int = f(n)

fun prueba(n: Int): String {
    try {
        return "bien " + lanza(n) {
            if (it == 2) throw Parada("dos")
            if (it == 3) throw TimeoutException("tres")
            it * 10
        }
    } catch (e: Parada) {
        return "parada ${e.motivo}"
    } catch (e: TimeoutException) {
        return "tarde ${e.message}"
    } finally {
        print("[$n]")
    }
}

private fun secreta(primero: String, segundo: Int?, vararg resto: String): String =
    primero + (segundo ?: "nada") + resto.joinToString("")

fun anidado(a: Any, b: Any, n: Int): Int {
    var total = 0
    for (i in 0 until n) {
        synchronized(a) {
            total += i
            try {
                synchronized(b) {
                    if (i == 3) throw IllegalStateException("$i")
                    total += 100
                }
            } catch (e: IllegalStateException) {
                total += 1000
            } finally {
                total++
            }
        }
        if (Thread.holdsLock(a) || Thread.holdsLock(b)) error("monitor sin soltar")
    }
    return total
}

fun main() {
    val b = Buzon<String>(2)
    println("${b.mete("uno") { true }} ${b.mete("dos") { it == 1 }} ${b.mete("tres") { true }}")
    println("${b.saca()} ${b.saca()} ${b.saca()}")
    val c = Any()
    println(conCerrojo(c) { if (Thread.holdsLock(c)) "dentro" else "fuera" } + Thread.holdsLock(c))
    val r = runCatching { conCerrojo(c) { throw Parada("cerrojo") } }
    println("${r.exceptionOrNull()?.message} ${Thread.holdsLock(c)}")
    for (i in 1..3) println(prueba(i))
    println(anidado(Any(), Any(), 5))
    println(secreta("a", null, "x", "y") + secreta("b", 7))
}
