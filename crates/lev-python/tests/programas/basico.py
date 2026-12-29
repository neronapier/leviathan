"""Programa de prueba: construcciones comunes a todas las versiones."""
from __future__ import annotations
import asyncio
import contextlib
import functools
from collections import OrderedDict as OD, namedtuple

CONST = {"a": 1, "b": [2, 3], "c": (4, 5.5, 1e300, -0.0, 3j)}
uno = dos = 7
total: int = 0


def registra(etiqueta, *, veces=1):
    def deco(f):
        @functools.wraps(f)
        def envoltura(*a, **k):
            r = None
            for _ in range(veces):
                r = f(*a, **k)
            print("deco", etiqueta, f.__name__, r)
            return r
        return envoltura
    return deco


@registra("suma", veces=2)
def suma(a, b=2, /, c=3, *resto, d, e=5, **extra):
    global total
    total += a + b
    return a + b + c + sum(resto) + d + e + len(extra)


class Base:
    """Clase base."""
    cuenta = 0
    __slots__ = ("nombre", "saldo")

    def __init__(self, nombre: str, saldo: float = 0) -> None:
        self.nombre = nombre
        self.saldo = saldo
        Base.cuenta += 1

    @property
    def doble(self):
        return self.saldo * 2

    @doble.setter
    def doble(self, v):
        self.saldo = v / 2

    @staticmethod
    def fijo(x):
        return x if x > 0 else -x if x < -10 else 0

    @classmethod
    def crea(cls, *a):
        return cls(*a)

    def __repr__(self):
        return f"{type(self).__name__}({self.nombre!r}, {self.saldo:>8.2f}, {self.saldo=})"


class Hija(Base, metaclass=type):
    __slots__ = ()

    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.__oculta()

    def __oculta(self):
        self.saldo += 1

    class Interna:
        x = [i * j for i in range(3) for j in range(i) if i != j]


def bucles(n):
    fuera = []
    for i in range(n):
        if i == 2:
            continue
        for j in range(i):
            if j * i > 8:
                break
            fuera.append((i, j))
        else:
            fuera.append(i)
            if i > 4:
                break
    else:
        fuera.append("completo")
    k = 0
    while k < n:
        k += 1
        if k % 2:
            continue
        if k > 6 and not (k == 8 or n > 20):
            break
    else:
        fuera.append("while completo")
    while True:
        k -= 1
        if k < 0 or k in (3, 4) and n != 3:
            return fuera, k


def errores(f):
    r = []
    try:
        try:
            r.append(f())
        except (ValueError, KeyError) as e:
            r.append(type(e).__name__)
            raise RuntimeError("otro") from e
        except ZeroDivisionError:
            r.append("cero")
        else:
            r.append("bien")
        finally:
            r.append("fin")
    except RuntimeError as e:
        r.append(repr(e.__cause__))
    except Exception:
        r.append("resto")
    return r


def finales(n):
    for i in range(n):
        try:
            if i == 1:
                continue
            if i == 3:
                break
            if i == 5:
                return "nunca"
        finally:
            print("finally", i)
    try:
        return n
    finally:
        print("retorno")


@contextlib.contextmanager
def contexto(x):
    print("entra", x)
    try:
        yield x * 2
    finally:
        print("sale", x)


def con_with(n):
    with contexto(n) as a, contexto(a + 1) as (b):
        if n > 3:
            return a + b
    with contexto("t"):
        with contextlib.suppress(LookupError):
            [][n]
        print("suprimido")
    for i in range(3):
        with contexto(i) as z:
            if z == 2:
                break
    return i


def generador(n):
    recibido = yield "inicio"
    while recibido is not None and n:
        recibido = yield recibido * n
        n -= 1
    r = yield from (x ** 2 for x in range(3) if x != 1)
    yield r
    return


def cierres():
    n = 0

    def suma_uno():
        nonlocal n
        n += 1
        return lambda m, *, k=n: m + n + k

    f, g = suma_uno(), suma_uno()
    return f(1), g(1, k=9)


async def pausa(n):
    await asyncio.sleep(0)
    return n


async def agen(n):
    for i in range(n):
        yield await pausa(i)


class Gestor:
    async def __aenter__(self):
        print("aenter")
        return self

    async def __aexit__(self, *a):
        print("aexit", a[0])
        return True


async def asincrona():
    async with Gestor() as g:
        async for x in agen(5):
            if x == 3:
                break
            print("async", x)
        raise ValueError(type(g).__name__)
    r = [y async for y in agen(4) if y % 2]
    s = {await pausa(k): v for k, v in enumerate("ab")}
    return r, s


def expresiones(a, b, c, *l, **k):
    x = a and b or c
    y = not a if b else (c, *l)
    z = {**k, "z": [*l, 1], **{"w": {1, *l}}}
    w = 1 < a <= 3 != b
    s = l[1:], l[::2], l[-1:0:-1], l[:]
    t = a is b, a is not None, a in l, a not in (1, 2)
    u = (a + b) * c - -a ** 2 // 3 % 5 | 6 & ~a ^ (1 << 2)
    v = f"{a!r:>{b + 5}}|{c:%}|{{}}|{'x' if a else 'y'}{l}"
    if (m := len(l)) > 1:
        l = l[1:]
    del z["w"]
    a += 1; b *= 2; k["q"] = k.get("q", 0); k["q"] -= 3
    (p, *q), r = l + (9, 8), "fin"
    p1 = q1 = [p]
    p1[0], q1 = q1, p1[0]
    assert m >= 0, "negativo"
    return x, y, sorted(z), w, s, t, u, v, m, l, a, b, k, p, q, r, q1


def cortos(a, b, c):
    if a and (b or c) and not (a == b or c is None):
        r = "uno"
    elif a or b and c:
        r = "dos"
    else:
        r = "tres"
    if not a:
        return r
    if b:
        if c:
            r += "!"
        else:
            r += "?"
    return r + ("" if a > b else "<")


def main():
    print(suma(1, 2, 3, 4, d=1, z=0), total, uno, dos)
    h = Hija.crea("Gonzales Alberto", 10.5)
    h.doble = 9
    print(h, h.doble, Base.cuenta, Hija.Interna.x, [Base.fijo(v) for v in (5, -5, -50)])
    for n in (0, 3, 8, 25):
        print(bucles(n))
    for f in (lambda: 1, lambda: {}["x"], lambda: 1 / 0, lambda: int("z"), lambda: None.x):
        print(errores(f))
    print(finales(2), finales(6))
    print(con_with(1), con_with(5))
    g = generador(3)
    print(next(g), g.send(2), g.send(5), list(g))
    print(cierres())
    print(asyncio.run(asincrona()))
    print(expresiones(2, 3, 4, 5, 6, 7, q=1), expresiones(0, 0, 1))
    for a in (0, 1, 2):
        for b in (0, 1):
            print(a, b, [cortos(a, b, c) for c in (None, 0, 2)], end="; ")
    print()
    P = namedtuple("P", "x y")
    print({k: v for k, v in zip("ab", P(1, 2)._asdict().items())}, {c for c in "a"}, CONST, OD(a=1))
    print(suma.__wrapped__.__annotations__, Base.__init__.__annotations__, __annotations__)
    print(b"\x00\xff'\"", "ñ\t'\"\\\n", "\ud800".encode("utf-8", "surrogatepass"), 10 ** 40, ..., 1_000)


if __name__ == "__main__":
    main()
