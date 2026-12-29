//! Funciones de apoyo que se añaden al resultado solo si hacen falta.
use super::ast::Ay;

/// Nombre, dependencias y texto de cada ayudante. Un texto vacío indica que se escribe en línea.
pub fn texto(a: Ay) -> (&'static str, &'static [Ay], &'static str) {
    use Ay::*;
    match a {
        Iterador => ("$iterador", &[ObjetoEs], "const $iterador = (o) => { const i = o[Symbol.iterator](); $objeto(i, \"iterator is not an object\"); return { i, next: i.next, fin: false }; };"),
        Siguiente => ("$siguiente", &[ObjetoEs], "const $siguiente = (t) => { if (t === undefined) return undefined; let r; try { r = $objeto(t.next.call(t.i), \"iterator.next() did not return an object\"); if (r.done) { t.fin = true; return undefined; } return r.value; } catch (e) { t.fin = true; throw e; } };"),
        Vivo => ("$vivo", &[], "const $vivo = (t) => (t === undefined || t.fin ? undefined : t);"),
        Cierra => ("$cierra", &[], "const $cierra = (t, callar) => { if (t === undefined || t.fin) return; t.fin = true; if (callar) { try { t.i.return?.(); } catch {} return; } const f = t.i.return; if (f == null) return; const r = f.call(t.i); if (Object(r) !== r) throw new TypeError(\"iterator.return() did not return an object\"); };"),
        Claves => ("$claves", &[], "const $claves = (o) => (o == null ? undefined : (function* () { for (const k in o) yield k; })());"),
        SiguienteClave => ("$siguienteClave", &[], "const $siguienteClave = (t) => (t === undefined ? undefined : t.next().value);"),
        Define => ("$define", &[], "const $define = (o, k, v) => Object.defineProperty(o, k, { value: v, writable: true, enumerable: true, configurable: true });"),
        DefineOculto => ("$defineOculto", &[], "const $defineOculto = (o, k, v) => Object.defineProperty(o, k, { value: v, writable: true, enumerable: false, configurable: true });"),
        Accesor => ("$accesor", &[], "const $accesor = (o, k, get, set) => { const d = { enumerable: true, configurable: true }; if (get) d.get = get; if (set) d.set = set; Object.defineProperty(o, k, d); };"),
        AccesorOculto => ("$accesorOculto", &[], "const $accesorOculto = (o, k, get, set) => { const d = { enumerable: false, configurable: true }; if (get) d.get = get; if (set) d.set = set; Object.defineProperty(o, k, d); };"),
        CopiaProps => ("$copiaProps", &[], "const $copiaProps = (o, s, sin) => { if (s == null) return o; const f = Object(s); for (const k of Reflect.ownKeys(f)) { if (sin && Object.prototype.hasOwnProperty.call(sin, k)) continue; const d = Object.getOwnPropertyDescriptor(f, k); if (d && d.enumerable) Object.defineProperty(o, k, { value: f[k], writable: true, enumerable: true, configurable: true }); } return o; };"),
        ExpandeEn => ("$expandeEn", &[], "const $expandeEn = (a, s, n) => { for (const x of s) Object.defineProperty(a, n++, { value: x, writable: true, enumerable: true, configurable: true }); return n; };"),
        ObjetoEs => ("$objeto", &[], "const $objeto = (o, m) => { if (Object(o) !== o) throw new TypeError(m); return o; };"),
        Metodo => ("$metodo", &[], "const $metodo = (o, k) => { const f = o[k]; if (f == null) return undefined; if (typeof f !== \"function\") throw new TypeError(\"Could not get callable method from object\"); return f; };"),
        ErrorTipo => ("$errorTipo", &[], "const $errorTipo = (m) => { throw new TypeError(m); };"),
        ErrorRef => ("$errorRef", &[], "const $errorRef = (m) => { throw new ReferenceError(m); };"),
        PlantillaDe => ("$plantilla", &[], "const $plantillas = new Map(), $plantilla = (id, dup, ...s) => { let t = $plantillas.get(id); if (!t) { const crudo = dup ? s : s.slice(0, s.length / 2); t = dup ? s.slice() : s.slice(s.length / 2); Object.defineProperty(t, \"raw\", { value: Object.freeze(crudo.slice()) }); $plantillas.set(id, Object.freeze(t)); } return t; };"),
        PonPadre => ("$ponPadre", &[], "const $ponPadre = (o, p) => { if (p === null || Object(p) === p) Object.setPrototypeOf(o, p); };"),
        CreaCon => ("$creaCon", &[], "const $creaCon = (p, o = {}) => { const r = Object.create(p === null || Object(p) === p ? p : Object.prototype); return Object.defineProperties(r, Object.getOwnPropertyDescriptors(o)); };"),
        Generador => ("$generador", &[], "const $generador = (f) => { const p = Object.getPrototypeOf(Object.getPrototypeOf(function* () {}.prototype)); return Object.assign(Object.create(p), { next: (v) => f(0, v), throw: (e) => f(1, e), return: (v) => f(2, v) }); };"),
        Asincrona => ("$asincrona", &[], "const $asincrona = (g, t, a) => new Promise((si, no) => { const i = g.apply(t, a); const paso = (m, v) => { let r; try { r = i[m](v); } catch (e) { return no(e); } r.done ? si(r.value) : Promise.resolve(r.value).then((v) => paso(\"next\", v), (e) => paso(\"throw\", e)); }; paso(\"next\"); });"),
        IterAsinc => ("$iterAsinc", &[], "const $iterAsinc = (o) => { const f = o[Symbol.asyncIterator]; if (f != null) return f.call(o); const i = o[Symbol.iterator](); return (async function* () { yield* { [Symbol.iterator]: () => i }; })(); };"),
        EsperaGen => ("$esperaGen", &[], ""),
        Clase => ("$clase", &[], "const $clase = (f, ...b) => { if (b.length) { const p = b[0]; if (p !== null && typeof p !== \"function\") throw new TypeError(\"Class extends value is not a constructor or null\"); Object.setPrototypeOf(f, p === null ? Function.prototype : p); f.prototype = Object.create(p === null ? null : p.prototype, { constructor: { value: f, writable: true, configurable: true } }); } Object.defineProperty(f, \"prototype\", { writable: false }); return f; };"),
        Privado => ("$privado", &[], "const $privado = (nombre) => ({ nombre, datos: new WeakMap() });"),
        PrivTiene => ("$privTiene", &[], "const $privTiene = (p, o) => { if (Object(o) !== o) throw new TypeError(\"right operand of 'in' is not an object\"); return p.datos.has(o); };"),
        PrivPon => ("$privPon", &[], "const $privPon = (o, p, v) => { if (p.datos.has(o)) throw new TypeError(\"Cannot initialize private field twice\"); p.datos.set(o, v); };"),
        PrivLee => ("$privLee", &[], "const $privLee = (o, p) => { if (!p.datos.has(o)) throw new TypeError(`Cannot read private member ${p.nombre}`); return p.datos.get(o); };"),
        PrivCambia => ("$privCambia", &[], "const $privCambia = (o, p, v) => { if (!p.datos.has(o)) throw new TypeError(`Cannot write private member ${p.nombre}`); p.datos.set(o, v); };"),
        NombraFn => ("$nombra", &[], "const $nombra = (f, n, pre) => { const s = typeof n === \"symbol\" ? (n.description === undefined ? \"\" : `[${n.description}]`) : String(n); Object.defineProperty(f, \"name\", { value: pre ? `${pre} ${s}` : s, configurable: true }); return f; };"),
        AClave => ("$aClave", &[], "const $aClave = (k) => { if (typeof k === \"symbol\") return k; const p = Reflect.ownKeys({ [k]: 0 })[0]; return p; };"),
        NoVacio => ("$iniciada", &[SinIniciar], "const $iniciada = (v, n) => { if (v === $vacio) throw new ReferenceError(n === undefined ? \"accessing an uninitialized variable\" : `Cannot access '${n}' before initialization`); return v; };"),
        SinIniciar => ("$vacio", &[], "const $vacio = Symbol(\"sin iniciar\");"),
        NoIndef => ("$definida", &[], "const $definida = (v) => { if (v === undefined) throw new ReferenceError(\"accessing an uninitialized variable\"); return v; };"),
        ExportaTodo => ("$exportaTodo", &[], "const $exportaTodo = (e, m) => { for (const k of Object.keys(m)) if (k !== \"default\") e[k] = m[k]; };"),
        PonRanura => ("$ponRanura", &[], "const $ponRanura = (o, n, v) => { o[Reflect.ownKeys(o)[n]] = v; };"),
        LeeRanura => ("$leeRanura", &[], "const $leeRanura = (o, n) => o[Reflect.ownKeys(o)[n]];"),
        ANumero => ("$numero", &[], "const $numero = (x) => x++;"),
        Mas1 => ("$mas1", &[], "const $mas1 = (x) => ++x;"),
        Menos1 => ("$menos1", &[], "const $menos1 = (x) => --x;"),
        RestoIter => ("$restoDe", &[Siguiente], "const $restoDe = (t) => { const a = []; while (true) { const x = $siguiente(t); if (t.fin) return a; a[a.length] = x; } };"),
        DeSinc => ("$deSinc", &[], "const $deSinc = (i) => (async function* () { yield* { [Symbol.iterator]: () => i }; })();"),
        // Se escriben con sintaxis o funciones corrientes.
        Resto | Construye | Padre | CreaThis | Elige | Prototipo | LeeCon | PonCon | EsteSuelto | DefClase | PrivPar | PrivGet | PrivSet | IteradorA | SiguienteA | CierraA => ("", &[], ""),
    }
}
