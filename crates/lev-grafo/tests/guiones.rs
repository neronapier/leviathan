//! Guiones escritos, de los que se conoce la verdad: ni falta ni sobra ninguna relación.
use lev_grafo::{guiones::grafo, Certeza, Clase, Relacion};

fn de(v: &[(&str, &str)]) -> Vec<String> {
    let g = grafo(v.iter().copied()).acabar();
    let mut r: Vec<String> = g.aristas.iter().filter(|a| a.que != Relacion::Contiene && g.nodos[a.de as usize].clase != Clase::Programa && !matches!(g.nodos[a.a as usize].clase, Clase::Importacion | Clase::Cadena)).map(|a| {
        // Se mira el texto sin analizarlo: nada se da por seguro.
        assert!(a.certeza == Certeza::Deducida || a.que == Relacion::Importa, "{a:?}");
        format!("{} {} {}", g.nodos[a.de as usize].nombre, a.que.clave(), g.nodos[a.a as usize].nombre)
    }).collect();
    r.sort();
    r
}
fn compara(v: &[(&str, &str)], t: &str) {
    let hay = de(v);
    let esp: Vec<String> = t.lines().map(|l| l.trim().to_string()).filter(|l| !l.is_empty()).collect();
    let (faltan, sobran): (Vec<_>, Vec<_>) = (esp.iter().filter(|x| !hay.contains(x)).collect(), hay.iter().filter(|x| !esp.contains(x)).collect());
    assert!(faltan.is_empty() && sobran.is_empty(), "faltan: {faltan:#?}\nsobran: {sobran:#?}");
}

#[test]
fn godot() {
    compara(&[
        ("actor.gd", "extends Node2D\nclass_name Actor\nvar vida = 3\n# herir()\nfunc herir(n: int) -> void:\n\tvida -= n\n\tif vida <= 0:\n\t\tmorir()\n\nfunc morir():\n\tqueue_free()\n"),
        ("jefe.gd", "extends Actor\nconst Bala = preload(\"res://bala.gd\")\nfunc morir():\n\tvar b = Bala.new()\n\tb.lanzar(vida)\n\tprint(\"cae\")\n"),
        ("bala.gd", "extends \"res://actor.gd\"\nfunc lanzar(vida):\n\treturn vida\n"),
    ], "
        actor.Actor escribe actor.vida
        actor.herir escribe actor.vida
        actor.herir lee actor.vida
        actor.herir llama actor.morir
        jefe.jefe hereda actor.Actor
        bala.bala hereda actor.Actor
        bala importa actor
        jefe importa bala
        jefe.morir usa bala.bala
        jefe.morir llama bala.lanzar
        jefe.morir lee actor.vida
        jefe.morir hereda actor.morir
    ");
}
#[test]
fn ruby() {
    compara(&[
        ("a.rb", "class Actor\n  def initialize(n)\n    @vida = n\n  end\n  def herir(n)\n    @vida -= n if n > 0\n    while n > 1 do n -= 1 end\n    morir unless vive?\n  end\n  def vive?; @vida > 0; end\n  def morir\n    puts 'cae'\n  end\nend\n"),
        ("b.rb", "class Jefe < Actor\n  def morir\n    a = Actor.new(3)\n    a.herir(1)\n  end\nend\n"),
    ], "
        a.Actor.initialize escribe a.Actor.@vida
        a.Actor.herir escribe a.Actor.@vida
        a.Actor.herir lee a.Actor.@vida
        a.Actor.herir llama a.Actor.morir
        a.Actor.herir llama a.Actor.vive?
        a.Actor.vive? lee a.Actor.@vida
        b.Jefe hereda a.Actor
        b.Jefe.morir hereda a.Actor.morir
        b.Jefe.morir usa a.Actor
        b.Jefe.morir llama a.Actor.initialize
        b.Jefe.morir llama a.Actor.herir
    ");
}
#[test]
fn gamemaker() {
    compara(&[
        ("s/mover.gml", "/// mover()\nfunction mover(dx) {\n  var y0 = 2;\n  x += dx; global.pasos += 1;\n  if (dx) { frenar(); }\n}\nfunction frenar() { return 0; }\n"),
        ("o/paso.gml", "mover(3); frenar();"),
    ], "
        s/mover.mover escribe s/mover.x
        s/mover.mover lee s/mover.x
        s/mover.mover llama s/mover.frenar
        o/paso llama s/mover.mover
        o/paso llama s/mover.frenar
    ");
}
#[test]
fn squirrel() {
    compara(&[("n.nut", "class A { vida = 1; constructor(n) { vida = n; } function ver() { return ::sumar(this.vida); } }\nfunction sumar(x) { return x; }\nfunction A::otra() { ver(); }\nlocal a = A(2); a.ver();")], "
        n.A escribe n.A.vida
        n.A.constructor escribe n.A.vida
        n.A.ver lee n.A.vida
        n.A.ver llama n.sumar
        n.A.otra llama n.A.ver
        n escribe n.a
        n lee n.a
        n usa n.A
        n llama n.A.constructor
        n llama n.A.ver
    ");
}
#[test]
fn renpy() {
    compara(&[("g.rpy", "define e = Character(\"Eva\")\ninit python:\n    def suma(a):\n        return a + 1\nlabel start:\n    e \"Hola\"\n    $ n = suma(2)\n    call cueva\n    jump fin\nlabel cueva:\n    \"Nadie\"\n    return\nlabel fin:\n    return\n")], "
        g escribe g.e
        g.start lee g.e
        g.start llama g.suma
        g.start llama g.cueva
        g.start llama g.fin
    ");
}
#[test]
fn lua() {
    compara(&[
        ("l.lua", "local M = {}\nfunction M.uno(x) if x then return M.dos(x) end end\nfunction M.dos(x) for i = 1, x do x = x + 1 end return x end\nreturn M\n"),
        ("k.lua", "local m = require('l')\nfunction love.load() m.uno(1) end\n"),
    ], "
        k importa l
        k.love.load llama l.uno
        l usa l.M
        l.uno usa l.M
        l.uno llama l.dos
    ");
}
#[test]
fn python() {
    compara(&[
        ("p.py", "import q\nfrom q import sumar as s\nclass A(q.B):\n    def f(self):\n        self.x = s(1)\n        return super().g()\n"),
        ("q.py", "class B:\n    def g(self): pass\ndef sumar(n): return n\n"),
    ], "
        p importa q
        p.A hereda q.B
        p.A.f escribe p.A.x
        p.A.f llama q.sumar
        p.A.f llama q.B.g
    ");
}
#[test]
fn declaradas() {
    let g = grafo([("Juego/A.cs", "namespace J { public class A : B { int x; void F(int a) { G(); } class C { int y; } } }")].into_iter()).acabar();
    let v: Vec<&str> = g.nodos.iter().filter(|n| !matches!(n.clase, Clase::Programa | Clase::Archivo)).map(|n| &n.nombre[..]).collect();
    assert_eq!(v.len(), 5, "{v:?}");
}
#[test]
fn rotos() {
    for e in ["gd", "py", "rpy", "rb", "lua", "gml", "nut", "cs"] {
        let r = format!("x.{e}");
        for t in ["", "\"", "'''", "function", "func", "def", "class", "end end end", "}}}}", "{{{{", "label", "label x", "call", "from", "from . import", "for", "local", "extends", "class_name", "x = function", "function a.b.c:", "/*", "--[[", "[[", "a.b.", "é.\u{301}(", "def f(", "class A(", "class A(B,", "=begin", "\\", "init python", "python:", "@", "$", "::", "super()", "super().", "base.x"] {
            grafo([(&r[..], t)].into_iter()).acabar();
            grafo([(&r[..], &format!("class A:\n  def f(self):\n    {t}")[..])].into_iter()).acabar();
        }
        for t in ["def f():\n ", "function f() { ", "class A { ", "func f():\n ", "do ", "a.", "(", "function a.b() ", "x = 1\n", "x = f(x)\n"] {
            let i = std::time::Instant::now();
            grafo([(&r[..], &t.repeat(5000)[..])].into_iter()).acabar();
            assert!(i.elapsed().as_secs() < 20, "{e} {t:?}");
        }
    }
}
