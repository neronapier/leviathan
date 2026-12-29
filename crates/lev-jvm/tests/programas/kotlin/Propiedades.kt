import kotlin.properties.Delegates
import kotlin.properties.ReadWriteProperty
import kotlin.reflect.KProperty

// Propiedades delegadas, tardías, con acceso propio, delegación de interfaces y genéricos.
class Mayusculas(private var v: String) : ReadWriteProperty<Any?, String> {
    override fun getValue(thisRef: Any?, property: KProperty<*>) = "${property.name}:${v.uppercase()}"
    override fun setValue(thisRef: Any?, property: KProperty<*>, value: String) { v = value.trim() }
}

class Ajustes(mapa: Map<String, Any?>) {
    val puerto: Int by mapa
    val servidor: String by mapa
    val pesado: List<Int> by lazy { println("calcula"); List(3) { it * it } }
    var titulo: String by Mayusculas("inicial")
    var nivel: Int by Delegates.observable(0) { p, a, b -> println("${p.name}: $a -> $b") }
    var tope: Int by Delegates.vetoable(5) { _, _, b -> b < 10 }
    lateinit var tardia: String
    fun lista() = ::tardia.isInitialized
    var grados: Double = 0.0
        get() = field + 1
        set(v) { field = if (v < 0) 0.0 else v }
}

interface Saluda {
    val nombre: String
    fun saluda(a: String = "nadie"): String = "$nombre saluda a $a"
    fun calla(): String
}
class Voz(override val nombre: String) : Saluda { override fun calla() = "$nombre calla" }
class Eco(private val v: Saluda) : Saluda by v { override fun calla() = v.calla() + "..." }

class Caja<T : Any>(inicial: T?) {
    var dentro: T? = inicial
    fun saca(): T = dentro ?: throw IllegalStateException("vacía")
    inline fun siHay(f: (T) -> Unit): Caja<T> { dentro?.let(f); return this }
}

fun <T> mayor(v: Collection<T>): T? where T : Comparable<T> {
    var m: T? = null
    for (x in v) if (m == null || x > m) m = x
    return m
}

var global: Int by Delegates.notNull()
val perezosa by lazy(LazyThreadSafetyMode.NONE) { "p" + global }

fun main() {
    val a = Ajustes(mapOf("puerto" to 8080, "servidor" to "local"))
    println("${a.servidor}:${a.puerto}")
    println(a.pesado.toString() + a.pesado.size)
    println(a.titulo)
    a.titulo = "  otro "
    println(a.titulo)
    a.nivel = 3
    a.nivel += 4
    a.tope = 8
    a.tope = 80
    println("${a.nivel} ${a.tope} ${a.lista()}")
    try { println(a.tardia) } catch (e: UninitializedPropertyAccessException) { println(e.message) }
    a.tardia = "ya"
    println(a.tardia + a.lista())
    a.grados = -4.0
    println(a.grados++)
    println(a.grados)
    val e: Saluda = Eco(Voz("Pérez Juan"))
    println("${e.saluda()} / ${e.saluda("todos")} / ${e.calla()}")
    println(Caja("x").siHay { print("hay $it ") }.saca())
    try { Caja<Int>(null).siHay { println(it + 1) }.saca() } catch (x: IllegalStateException) { println(x.message) }
    println("${mayor(listOf(3, 9, 2))} ${mayor(emptyList<String>())}")
    global = 42
    println(perezosa)
    val s: String? = if (global > 100) "s" else null
    println("${s?.length ?: -1} ${s.isNullOrEmpty()} ${s?.let { it + it }}")
}
