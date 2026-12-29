"""except*, parámetros de tipo, alias y f-strings anidadas."""
import asyncio
from typing import Callable, override


class Pila[T]:
    def __init__(self) -> None:
        self.v: list[T] = []

    def mete(self, x: T) -> "Pila[T]":
        self.v.append(x)
        return self


class PilaDe[T: int, *Ts, **P](Pila[T]):
    @override
    def mete(self, x: T) -> Pila[T]:
        return super().mete(x + 1)


def primero[A, B: (int, str)](a: A, b: B = 3) -> A:
    return [a, b][0]


type Par[K] = tuple[K, K]
type Funcion = Callable[[int], Par[int]]


def grupos(f):
    r = []
    try:
        f()
    except* ValueError as g:
        r.append(("valor", len(g.exceptions)))
    except* (TypeError, KeyError) as g:
        r.append(("tipo", [type(e).__name__ for e in g.exceptions]))
    else:
        r.append("bien")
    finally:
        r.append("fin")
    return r


def lanza(*e):
    def f():
        if e:
            raise ExceptionGroup("varios", e)
    return f


async def tareas():
    async with asyncio.TaskGroup() as tg:
        t = [tg.create_task(asyncio.sleep(0, i)) for i in range(3)]
    return [x.result() for x in t]


def comprensiones(m):
    x = "fuera"
    a = [x for x in range(m) if x % 2]
    b = {k: [y for y in range(k)] for k in a}
    return x, a, b, any(z > 2 for z in a)


print(PilaDe().mete(1).mete(2).v, primero("Pérez Juan"), Par.__value__, Funcion.__value__)
print(PilaDe.__type_params__, primero.__type_params__, primero.__type_params__[1].__constraints__)
for f in (lanza(), lanza(ValueError(1), ValueError(2)), lanza(KeyError("k"), ValueError(3), TypeError())):
    print(grupos(f))
try:
    grupos(lanza(OSError("x")))
except ExceptionGroup as e:
    print(e.exceptions)
print(asyncio.run(tareas()), comprensiones(6))
n = 5
print(f"{f"{n:>{n}}"!r} {'\n'.join(["a", "b"])}")
