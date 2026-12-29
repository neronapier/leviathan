"""t-strings y anotaciones diferidas."""
from string.templatelib import Template, Interpolation


class Nodo:
    hijo: Nodo | None = None
    valor: int
    if valor_defecto := 3:
        extra: str = "e"

    def __init__(self, v: Desconocido = 1) -> Nodo:
        self.v = v


def muestra(t: Template) -> str:
    r = []
    for p in t:
        match p:
            case Interpolation(v, e, c, f):
                r.append(f"<{v}|{e}|{c}|{f}>")
            case str() as s:
                r.append(s.upper())
    return "".join(r)


def intenta(x):
    try:
        return 10 / x
    except ZeroDivisionError, TypeError:
        return "mal"


nombre, ancho = "Gonzales Alberto", 20
print(muestra(t"hola {nombre!r:>{ancho}} y {ancho + 1}"), muestra(t""))
print(Nodo.__annotations__["valor"], Nodo.hijo, Nodo().v, Nodo.extra, sorted(Nodo.__annotations__))
print(intenta(0), intenta("x"), intenta(4))
