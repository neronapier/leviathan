import kotlin.coroutines.*
import kotlin.coroutines.intrinsics.*

// Corrutinas solo con la biblioteca estándar: máquina de estados, secuencias, excepciones y bucles.
val cola = ArrayDeque<() -> Unit>()

suspend fun cede(n: Int): Int = suspendCoroutine { c -> cola.addLast { c.resume(n * 2) } }

suspend fun falla(m: String): Nothing = suspendCoroutine { c -> cola.addLast { c.resumeWithException(IllegalStateException(m)) } }

suspend fun quizas(x: Int): Int = suspendCoroutineUninterceptedOrReturn { c ->
    if (x % 2 == 0) x else { cola.addLast { c.resume(-x) }; COROUTINE_SUSPENDED }
}

suspend fun suma(hasta: Int): Long {
    var t = 0L
    for (i in 1..hasta) {
        val a = cede(i)
        if (a == 6) continue
        t += a + quizas(i)
    }
    return t
}

suspend fun protegida(s: String): String {
    var r = s
    try {
        r += cede(4)
        falla("roto $r")
    } catch (e: IllegalStateException) {
        r += "/" + e.message + cede(1)
    } finally {
        r += "." + cede(5)
    }
    return r
}

class Taller(private val base: Int) {
    private var hechas = 0
    suspend fun trabaja(nombre: String, veces: Int = 2): String {
        val partes = mutableListOf<String>()
        repeat(veces) { i -> partes += nombre + cede(base + i); hechas++ }
        return partes.joinToString("+") + " ($hechas)"
    }
}

suspend fun <T> dos(f: suspend (Int) -> T): List<T> = listOf(f(1), f(2))

fun lanza(nombre: String, b: suspend () -> Unit) {
    b.startCoroutine(Continuation(EmptyCoroutineContext) { r -> println("$nombre termina ${r.exceptionOrNull()?.message}") })
}

fun fibonacci() = sequence {
    var a = 0
    var b = 1
    while (true) {
        yield(a)
        val c = a + b
        a = b
        b = c
    }
}

fun arbol(n: Int): Sequence<String> = sequence {
    if (n > 0) {
        yieldAll(arbol(n - 1))
        yield("n$n")
        yieldAll(listOf("x", "y").map { it + n })
    }
}

fun main() {
    val t = Taller(10)
    lanza("primera") {
        println("suma ${suma(5)}")
        println(protegida("ini"))
    }
    lanza("segunda") {
        println(t.trabaja("a"))
        println(t.trabaja("b", 3))
        println(dos { cede(it) + 1 })
    }
    lanza("tercera") { falla("adrede") }
    var pasos = 0
    while (true) { (cola.removeFirstOrNull() ?: break)(); pasos++ }
    println("$pasos pasos")
    println(fibonacci().take(12).toList())
    println(fibonacci().filter { it % 2 == 0 }.map { it * 3 }.take(4).joinToString())
    println(arbol(3).toList())
}
