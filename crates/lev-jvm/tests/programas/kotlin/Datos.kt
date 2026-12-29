// Clases de datos, selladas, enumerados, objetos, clases de valor y `when`.
data class Persona(val nombre: String, val edad: Int = 30, val correo: String? = null) {
    val mayor: Boolean get() = edad >= 18
}

data class Par<A, B : Comparable<B>>(val uno: A, val dos: B, private val peso: Double = 1.5)

sealed class Forma {
    abstract fun area(): Double
    data class Circulo(val radio: Double) : Forma() {
        override fun area() = 3.0 * radio * radio
    }
    class Rectangulo(val ancho: Double, val alto: Double) : Forma() {
        override fun area() = ancho * alto
        operator fun component1() = ancho
        operator fun component2() = alto
    }
    object Vacia : Forma() {
        override fun area() = 0.0
    }
    data object Nada : Forma() {
        override fun area() = -1.0
    }
}

sealed interface Resultado<out T>
data class Bien<T>(val valor: T) : Resultado<T>
data class Mal(val motivo: String, val codigo: Int) : Resultado<Nothing>

enum class Dia(val corto: String, val habil: Boolean) {
    LUNES("lu", true) { override fun saludo() = "ánimo" },
    MARTES("ma", true),
    SABADO("sa", false) { override fun saludo() = "descanso" };

    open fun saludo(): String = "hola $corto"
    companion object {
        fun de(c: String): Dia? = entries.firstOrNull { it.corto == c }
    }
}

@JvmInline
value class Metros(val v: Double) {
    operator fun plus(o: Metros) = Metros(v + o.v)
    fun texto() = "${v}m"
}

object Registro {
    private val lineas = mutableListOf<String>()
    var total = 0
        private set
    const val LIMITE = 3
    fun anota(s: String): Registro {
        if (lineas.size < LIMITE) lineas += s
        total++
        return this
    }
    fun ver() = lineas.joinToString("|", "[", "]")
}

class Cuenta private constructor(private var saldo: Long) {
    companion object Fabrica {
        private var creadas = 0
        @JvmStatic fun nueva(s: Long): Cuenta { creadas++; return Cuenta(s) }
        val cuantas: Int get() = creadas
    }
    inner class Movimiento(val importe: Long) {
        fun aplica(): Long { saldo += importe; return saldo }
    }
    fun mueve(i: Long) = Movimiento(i).aplica()
}

fun describe(f: Forma): String = when (f) {
    is Forma.Circulo -> "círculo de ${f.radio}"
    is Forma.Rectangulo -> { val (a, b) = f; "rectángulo $a×$b" }
    Forma.Vacia -> "vacía"
    Forma.Nada -> f.toString()
}

fun <T> resume(r: Resultado<T>): String = when (r) {
    is Bien -> "bien: ${r.valor}"
    is Mal -> "mal: ${r.motivo} (${r.codigo})"
}

fun clasifica(x: Any?): String = when (x) {
    null -> "nulo"
    0, 1 -> "bit"
    in 2..9 -> "cifra"
    is Int -> if (x % 2 == 0) "par" else "impar"
    is String -> when (x) { "a", "b" -> "letra"; "hola" -> "saludo"; else -> "texto de ${x.length}" }
    is List<*> -> "lista de ${x.size}"
    !is Number -> "otro ${x::class.simpleName}"
    else -> "número $x"
}

fun turno(d: Dia): Int {
    return when (d) {
        Dia.LUNES -> 1
        Dia.MARTES -> 2
        Dia.SABADO -> 3
    } * 10
}

fun main() {
    val p = Persona("Gonzales Alberto")
    val q = p.copy(edad = 12, correo = "gonzales.alberto2026@gmail.com")
    println(p)
    println(q)
    println("${p == q} ${p == Persona("Gonzales Alberto", 30)} ${p.hashCode() == p.copy().hashCode()} ${q.mayor}")
    val (n, e, c) = q
    println("$n $e ${c?.length}")
    println(Par("x", 3).copy(dos = 9))
    for (f in listOf(Forma.Circulo(2.0), Forma.Rectangulo(2.0, 3.5), Forma.Vacia, Forma.Nada)) println(describe(f) + " " + f.area())
    println(resume(Bien(listOf(1, 2))) + "; " + resume(Mal("falta", 7)))
    println(listOf(null, 1, 5, 14, 15, "a", "hola", "largo", listOf(1), 2.5, 'c').joinToString { clasifica(it) })
    println(Dia.entries.map { it.saludo() + turno(it) })
    println(Dia.de("ma")?.name + Dia.de("zz"))
    println((Metros(1.5) + Metros(2.0)).texto() + " " + Metros(3.0) + (Metros(1.0) == Metros(1.0)))
    Registro.anota("a").anota("b").anota("c").anota("d")
    println(Registro.ver() + Registro.total)
    val k = Cuenta.nueva(100)
    println("${k.mueve(50)} ${k.mueve(-30)} ${Cuenta.cuantas}")
}
