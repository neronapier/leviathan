"""Una tienda, para comprobar las relaciones."""
import json
from os import path as ruta
from .caja import cobrar

total = 0
IVA = 4


class Articulo:
    clase = "normal"

    def __init__(self, base):
        self.base = base

    def valor(self):
        raise NotImplementedError

    def ver(self):
        return f"articulo {self.valor()}"


class Libro(Articulo):
    vendidos = 0

    def __init__(self, base):
        super().__init__(base)
        self.leido = False

    def valor(self):
        return self.base * IVA // 100 + self.base

    def ver(self):
        Libro.vendidos += 1
        return super().ver()


class Pan(Articulo):
    def valor(self):
        return redondear(self.base)


def redondear(n):
    return max(n, 0)


def sumar(ps):
    global total
    for p in ps:
        total += p.valor()
    return total


def doble(n, f):
    return f(f(n))


def recursiva(n):
    return n if n < 2 else recursiva(n - 1) + recursiva(n - 2)


def anotar(f):
    def dentro(*a):
        return f(*a)
    return dentro


@anotar
def principal():
    x = Libro(200)
    p = Pan(1)
    print(x.ver(), sumar([x, p]), p.valor())
    print(doble(3, lambda n: redondear(n) + recursiva(5)), doble(7, redondear))
    print([recursiva(k) for k in range(3)], json.dumps({"ruta": ruta.join("a", "b")}))
    return cobrar(total)


if __name__ == "__main__":
    principal()
