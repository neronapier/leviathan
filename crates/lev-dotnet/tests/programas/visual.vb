Option Strict On
Option Infer On
Imports System
Imports System.Collections.Generic
Imports System.Linq
Imports System.Text
Imports System.Threading.Tasks

Namespace Muestras.Visual

    Public Enum Turno As Byte
        Manana = 1
        Tarde
        Noche = 9
    End Enum

    Public Structure Punto
        Public X, Y As Integer
        Public Sub New(x As Integer, y As Integer)
            Me.X = x : Me.Y = y
        End Sub
        Public Shared Operator +(a As Punto, b As Punto) As Punto
            Return New Punto(a.X + b.X, a.Y + b.Y)
        End Operator
        Public Shared Widening Operator CType(n As Integer) As Punto
            Return New Punto(n, n)
        End Operator
        Public Shared Operator Like(a As Punto, b As Integer) As Boolean
            Return a.X = b
        End Operator
    End Structure

    Public Interface IArea
        ReadOnly Property Lados As Integer
        Function Area(Optional escala As Double = 2.5) As Double
        Event Cambio(quien As Object, cuanto As Integer)
    End Interface

    Public MustInherit Class Figura
        Implements IArea
        Protected Shared cuenta As Integer = 0
        Public Property Nombre As String = "figura"
        Public Event Cambio(quien As Object, cuanto As Integer) Implements IArea.Cambio
        Public MustOverride ReadOnly Property NumeroLados As Integer Implements IArea.Lados
        Public Overridable Function Calcula(Optional escala As Double = 2.5) As Double Implements IArea.Area
            cuenta += 1
            RaiseEvent Cambio(Me, cuenta)
            Return NumeroLados * escala
        End Function
        Default Public ReadOnly Property Letra(i As Integer) As Char
            Get
                Return Nombre(i)
            End Get
        End Property
        ' Propiedad con parámetros que no es la predeterminada: C# no la tiene.
        Private ReadOnly notas As New Dictionary(Of String, String)
        Public Property Nota(clave As String) As String
            Get
                Dim v As String = Nothing
                If notas.TryGetValue(clave, v) Then Return v
                Return "sin " & clave
            End Get
            Set(value As String)
                notas(clave) = value
            End Set
        End Property
    End Class

    Public Class Cuadrado
        Inherits Figura
        Public Overrides ReadOnly Property NumeroLados As Integer
            Get
                Return 4
            End Get
        End Property
        Public Overrides Function Calcula(Optional escala As Double = 2.5) As Double
            Return MyBase.Calcula(escala) + 0.5
        End Function
    End Class

    Public Class Oyente
        Private WithEvents fig As Figura
        Public ReadOnly Registro As New StringBuilder
        Public Sub New(f As Figura)
            fig = f
        End Sub
        Private Sub AlCambiar(q As Object, n As Integer) Handles fig.Cambio
            Registro.Append("c").Append(n)
        End Sub
        Public Sub Suelta()
            fig = Nothing
        End Sub
    End Class

    Public Module Programa
        Private Function Seleccion(n As Integer) As String
            Select Case n
                Case Is < 0 : Return "neg"
                Case 0, 1 : Return "poco"
                Case 2 To 5 : Return "medio"
                Case 6, 8, Is > 100 : Return "raro"
                Case Else : Return "otro"
            End Select
        End Function

        Private Function Palabra(s As String) As Integer
            Select Case s
                Case "uno" : Return 1
                Case "dos", "two" : Return 2
                Case Nothing : Return 0
                Case Else : Return s.Length
            End Select
        End Function

        Private Sub Cambia(ByRef a As Integer, ByVal b As Integer, ByRef c As String)
            a += b
            c &= a.ToString()
        End Sub

        Private Function Contador() As Integer
            Static veces As Integer = 10
            veces += 1
            Return veces
        End Function

        Private Function Numeros(a As Integer, b As Integer, d As Double) As String
            Dim r As New StringBuilder
            r.Append(a \ b).Append("|"c).Append(a Mod b).Append("|"c).Append(a / b > 2).Append("|"c).Append(2 ^ b).Append("|"c).Append(CInt(d)).Append("|"c).Append(CLng(d + 1)).Append("|"c).Append(Fix(-d)).Append("|"c).Append(Int(-d))
            r.Append("|"c).Append(a << 3).Append("|"c).Append(a >> 1).Append("|"c).Append(a And b).Append("|"c).Append(a Or b).Append("|"c).Append(a Xor b).Append("|"c).Append(Not a).Append("|"c).Append(CBool(a)).Append("|"c).Append(CInt(True)).Append("|"c).Append(CByte(a And 255))
            Try
                r.Append(Integer.MaxValue - 5 + a)
            Catch ex As OverflowException When a > 5
                r.Append("|desborda")
            End Try
            Return r.ToString()
        End Function

        Private Function Errores(n As Integer) As String
            Dim r As String = ""
            On Error GoTo fallo
            r &= "a"
            If n = 0 Then Throw New InvalidOperationException("cero")
            r &= CStr(10 \ (n - 1))
            Return r & "b"
fallo:
            Return r & "[" & Err.Description.Length.ToString() & "]"
        End Function

        Private Iterator Function Pares(hasta As Integer) As IEnumerable(Of Integer)
            For i As Integer = hasta To 0 Step -2
                If i = 4 Then Continue For
                Yield i
            Next
            Try
                Yield 100
            Finally
                Console.Write("(fin)")
            End Try
        End Function

        Private Async Function Suma(n As Integer) As Task(Of Integer)
            Dim t As Integer = 0
            For Each x In {1, 2, n}
                Await Task.Yield()
                t += x
            Next
            Try
                Await Task.Delay(1)
                If n > 5 Then Throw New Exception("grande")
            Catch ex As Exception
                t = -t
            End Try
            Return t
        End Function

        Private Function Consulta() As String
            Dim gente = {New With {.Nombre = "Pérez Juan", .Edad = 30}, New With {.Nombre = "Gonzales Alberto", .Edad = 25}, New With {.Nombre = "Quispe Rosa", .Edad = 41}}
            Dim q = From p In gente Where p.Edad > 26 Order By p.Nombre Descending Select Corto = p.Nombre.Substring(0, 3), Doble = p.Edad * 2
            Dim g = From p In gente Group By Alto = p.Edad > 28 Into Cuantos = Count(), Total = Sum(p.Edad)
            Return String.Join(";", q.Select(Function(z) z.ToString())) & String.Join(";", g.Select(Function(z) z.Alto.ToString() & z.Cuantos.ToString() & z.Total.ToString()))
        End Function

        Private Function Matrices() As String
            Dim v(2) As Integer
            v(0) = 5
            ReDim Preserve v(4)
            v(4) = 7
            Dim m(1, 2) As String
            m(1, 2) = "q"
            Dim j = New Integer()() {New Integer() {1}, New Integer() {2, 3}}
            Dim s = 0
            For Each x In v : s += x : Next
            Return String.Join(",", v) & m(1, 2) & m.GetUpperBound(1).ToString() & j(1)(1).ToString() & s.ToString() & UBound(v).ToString()
        End Function

        Private Function Varias(ParamArray v() As Object) As String
            Dim r = ""
            Dim i = 0
            Do While True
                If i >= v.Length Then Exit Do
                Dim n = TryCast(v(i), String)
                r &= If(n, "-")
                r &= If(TypeOf v(i) Is Integer, "i", "o")
                i += 1
            Loop
            Do
                i -= 1
            Loop Until i <= 0
            With New StringBuilder(r)
                .Append("!"c)
                .Insert(0, i)
                Return .ToString()
            End With
        End Function

        Private Function Nulos(a As Integer?, b As Integer?) As String
            Dim s = a + b
            Dim t = If(a, 9)
            Dim menor = If(a < b, "m", "n")
            Return $"{s}|{t}|{menor}|{a.HasValue AndAlso a.Value > 2}|{If(b.HasValue, "h", "v")}"
        End Function

        Private Function Cierres() As String
            Dim fs As New List(Of Func(Of Integer, Integer))
            For i = 1 To 3
                Dim k = i * 10
                fs.Add(Function(z) z + k)
            Next
            Dim total = 0
            Dim suma As Action(Of Integer) = Sub(z) total += z
            For Each f In fs : suma(f(1)) : Next
            Return total.ToString()
        End Function

        Public Function Main(args As String()) As Integer
            For Each n In {-3, 0, 4, 8, 7, 200} : Console.Write(Seleccion(n) & " ") : Next
            Console.WriteLine($"{Palabra("uno")}{Palabra("two")}{Palabra("")}{Palabra("cinco")}{Palabra(Nothing)}")
            Dim a = 3, c = "x"
            Cambia(a, 4, c) : Cambia(a, a, c)
            Console.WriteLine(a.ToString() & c & Contador() & Contador() & Contador())
            Console.WriteLine(Numeros(17, 5, 2.5) & " " & Numeros(-7, 3, 3.5))
            Console.WriteLine(Errores(0) & Errores(1) & Errores(3))
            Console.WriteLine(String.Join(",", Pares(8)))
            Console.WriteLine(Suma(3).Result & " " & Suma(9).Result)
            Console.WriteLine(Consulta())
            Console.WriteLine(Matrices() & " " & Varias("a", 3, Nothing, "b") & " " & Cierres())
            Console.WriteLine(Nulos(1, 4) & " " & Nulos(Nothing, 4) & " " & Nulos(5, Nothing))
            Dim cu As New Cuadrado With {.Nombre = "cuadro"}
            Dim oy As New Oyente(cu)
            Dim ia As IArea = cu
            Console.WriteLine($"{ia.Area()} {cu.Calcula(1)} {ia.Lados} {cu(2)} {cu.Nota("z")}")
            cu.Nota("z") = "puesta"
            oy.Suelta()
            cu.Calcula()
            Console.WriteLine($"{cu.Nota("z")} {oy.Registro}")
            Dim p As Punto = 5
            p += New Punto(1, 2)
            Console.WriteLine($"{p.X},{p.Y} {p Like 6} {Turno.Tarde} {CInt(Turno.Noche)} {"abc" Like "a*c"} {#2024-02-29#:yyyy-MM-dd} {"b" > "a"} {"x"c}")
            Return 3
        End Function
    End Module
End Namespace
