"""match y uniones de tipos."""
from dataclasses import dataclass


@dataclass
class Punto:
    x: int
    y: int | None = None


def clasifica(v):
    match v:
        case 0 | 1:
            return "pequeño"
        case int(n) if n > 100:
            return f"grande {n}"
        case "a" | "b" as letra:
            return letra * 2
        case []:
            return "vacía"
        case [x]:
            return f"una {x}"
        case [x, y, *_] if x == y:
            return "iguales"
        case [1, [2, z], *resto]:
            return z, resto
        case {"tipo": "p", "v": Punto(x=0, y=yy)}:
            return "eje", yy
        case {"tipo": t, **otros} if otros:
            return t, sorted(otros)
        case Punto(a, None):
            return "sin y", a
        case Punto(a, b):
            r = a + b
        case None | True | False:
            r = "constante"
        case str():
            r = "texto"
        case _:
            r = "nada"
    return "después", r


def sin_defecto(ordenes):
    n = 0
    for o in ordenes:
        match o.split():
            case ["mueve", d]:
                n += int(d)
            case ["para"]:
                break
            case ["salta", *_]:
                continue
        print("orden", o, n)
    return n


for caso in (0, 1, 7, 500, "a", "b", "zz", [], [9], [3, 3, 1], [1, [2, 5], 6, 7], (4, 5), {"tipo": "p", "v": Punto(0, 3)},
             {"tipo": "q", "k": 1}, {"tipo": "q"}, Punto(1), Punto(1, 2), None, True, 2.5, b"x"):
    print(caso, "→", clasifica(caso))
print(sin_defecto(["mueve 3", "salta a b", "otra", "mueve 4", "para", "mueve 9"]))
