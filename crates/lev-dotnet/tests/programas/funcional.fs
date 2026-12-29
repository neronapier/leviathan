module Muestras.Funcional

open System
open System.Collections.Generic
open System.Threading.Tasks

type Figura =
    | Circulo of radio: float
    | Rectangulo of ancho: float * alto: float
    | Punto

type Color =
    | Rojo = 1
    | Verde = 2

[<Struct>]
type Par = { A: int; B: string }

type Persona =
    { Nombre: string
      mutable Edad: int
      Correo: string option }
    member p.Saludo = sprintf "Hola, %s (%d)" p.Nombre p.Edad
    static member Nueva(n, ?edad) = { Nombre = n; Edad = defaultArg edad 18; Correo = None }

type Arbol<'T> =
    | Hoja
    | Nodo of Arbol<'T> * 'T * Arbol<'T>

exception Fallo of codigo: int * motivo: string

[<Measure>]
type m

type IContador =
    abstract Suma: int -> int
    abstract Total: int with get

type Contador(inicio: int) =
    let mutable total = inicio
    let cambio = Event<int>()
    do if inicio < 0 then invalidArg "inicio" "negativo"
    new() = Contador(10)
    member _.Cambio = cambio.Publish
    member val Etiqueta = "c" with get, set
    abstract Paso: int
    default _.Paso = 1
    member this.Item with get (i: int) = total * i
    interface IContador with
        member this.Suma n =
            total <- total + n * this.Paso
            cambio.Trigger total
            total
        member _.Total = total

type Doble() =
    inherit Contador(5)
    override _.Paso = 2

type Vector(x: int, y: int) =
    member _.X = x
    member _.Y = y
    static member (+)(a: Vector, b: Vector) = Vector(a.X + b.X, a.Y + b.Y)
    static member (.*)(a: Vector, k: int) = Vector(a.X * k, a.Y * k)
    override _.ToString() = $"<{x};{y}>"

let area f =
    match f with
    | Circulo r when r > 100.0 -> infinity
    | Circulo r -> Math.Round(Math.PI * r * r, 3)
    | Rectangulo(a, b) -> a * b
    | Punto -> 0.0

let rec inserta v a =
    match a with
    | Hoja -> Nodo(Hoja, v, Hoja)
    | Nodo(i, x, d) when v < x -> Nodo(inserta v i, x, d)
    | Nodo(i, x, d) when v > x -> Nodo(i, x, inserta v d)
    | t -> t

let rec enOrden a =
    seq {
        match a with
        | Hoja -> ()
        | Nodo(i, x, d) ->
            yield! enOrden i
            yield x
            yield! enOrden d
    }

let rec suma acc l =
    match l with
    | [] -> acc
    | x :: r -> suma (acc + x) r

let (|Par|Impar|) n = if n % 2 = 0 then Par else Impar
let (|Entero|_|) (s: string) =
    match Int32.TryParse s with
    | true, v -> Some v
    | _ -> None

let clase s =
    match s with
    | Entero(Par) -> "par"
    | Entero Impar -> "impar"
    | "" -> "vacío"
    | s when s.StartsWith "z" -> "zeta"
    | _ -> "texto"

let inline cuadrado x = x * x
let componer f g x = g (f x)
let aplicar3 f = f 1 2 3

let espera n =
    async {
        do! Async.Sleep 1
        if n > 3 then return n * 2
        else return! async { return -n }
    }

let tarea (n: int) =
    task {
        let mutable t = 0
        for i in 1..n do
            do! Task.Yield()
            t <- t + i
        try
            if t > 5 then raise (Fallo(t, "alto"))
        with Fallo(c, m) -> t <- c * 100 + m.Length
        return t
    }

let intenta n =
    try
        try
            if n = 0 then failwith "cero"
            elif n = 1 then raise (Fallo(7, "siete"))
            elif n = 2 then invalidOp "dos"
            "bien"
        finally
            printf "[f%d]" n
    with
    | Fallo(c, m) -> $"{c}:{m}"
    | :? InvalidOperationException as e -> "op " + e.Message
    | e when e.Message.Length > 2 -> e.Message

let bucles () =
    let mutable s = 0
    for i = 10 downto 3 do s <- s + i
    for x in [ 1; 2; 3 ] do s <- s + x
    for x in [| 4; 5 |] do s <- s * x
    while s > 1000 do s <- s / 2
    let r = ref s
    let sube () = r.Value <- r.Value + 1
    sube (); sube ()
    r.Value

let unidades (d: float<m>) (t: float) = d / t

[<EntryPoint>]
let main argv =
    for f in [ Circulo 2.0; Circulo 200.0; Rectangulo(3.0, 4.5); Punto ] do
        printfn "%A -> %g" f (area f)
    let a = List.foldBack inserta [ 5; 2; 8; 1; 9; 2 ] Hoja
    printfn "%s" (String.Join(",", enOrden a))
    printfn "%d %d" (suma 0 [ 1 .. 10 ]) (cuadrado 7)
    [ "12"; "7"; ""; "zorro"; "ala" ] |> List.map clase |> String.concat " " |> printfn "%s"
    let p = Persona.Nueva "Pérez Juan"
    let q = { p with Edad = 40; Correo = Some "gonzales.alberto2026@gmail.com" }
    printfn "%s %s %b %d" p.Saludo q.Saludo (p = q) (compare p q)
    printfn "%A" q
    printfn "%A %b" { A = 1; B = "x" } ({ A = 1; B = "x" } = { A = 1; B = "x" })
    let c = Doble()
    c.Cambio.Add(fun v -> printf "(%d)" v)
    let i = c :> IContador
    printfn "%d %d %d %s" (i.Suma 3) i.Total c.[2] c.Etiqueta
    printfn "%O %O" (Vector(1, 2) + Vector(3, 4)) (Vector(1, 2) .* 5)
    printfn "%d %d" (espera 5 |> Async.RunSynchronously) (espera 2 |> Async.RunSynchronously)
    printfn "%d %d" (tarea 2).Result (tarea 4).Result
    for n in 0..3 do printf "%s;" (intenta n)
    printfn ""
    printfn "%d %g" (bucles ()) (unidades 10.0<m> 4.0)
    let mas = componer (fun x -> x + 1) (fun x -> x * 3)
    let parcial = (fun a b c -> a * 100 + b * 10 + c)
    printfn "%d %d %d" (mas 4) (aplicar3 parcial) ([ 1; 2; 3 ] |> List.sumBy (fun x -> x * mas x))
    let d = dict [ "uno", 1; "dos", 2 ]
    let t = struct (1, "s")
    let struct (x, y) = t
    printfn "%d %d%s %A %A" d.["dos"] x y (Map.ofList [ 1, "a"; 2, "b" ] |> Map.tryFind 2) Color.Verde
    printfn "%A" ([| for z in 1..4 do if z <> 3 then yield z * z |], (1, 'c', 2.5m), Seq.unfold (fun s -> if s > 50 then None else Some(s, s * 3)) 1 |> Seq.toList)
    0
