Option Strict Off
Option Compare Text
Imports System
Imports Microsoft.VisualBasic

Module Tardio
    Class Ficha
        Public Titulo As String = "t"
        Public Function Doble(n As Integer) As Integer
            Return n * 2
        End Function
    End Class
    Function Reintenta() As String
        Dim r = ""
        On Error Resume Next
        Dim z = 0
        r &= 5 \ z
        r &= "sigue" & Err.Number
        Err.Clear()
        Return r
    End Function
    Sub Main()
        Dim o As Object = New Ficha()
        o.Titulo = "nuevo" & 5
        Console.WriteLine(o.Titulo & o.Doble("21") & (o.Doble(2) + 1.5))
        Dim a As Object = 3, b As Object = "4"
        Console.WriteLine((a + b).ToString() & (a & b) & (a * 2) & (a > b) & ("ABC" = "abc") & ("Hola" Like "h*"))
        Dim v = CInt("12") + CDbl("1.5") + Val("7x")
        Console.WriteLine(v)
        Console.WriteLine(Reintenta())
        Console.WriteLine(Mid("abcdef", 2, 3) & Left("xyz", 1) & InStr("banana", "N") & UCase("ñu") & Len("cuatro") & Chr(65) & IIf(a > 2, "s", "n") & Format(3.14159, "0.00"))
        Dim i As Integer
        For i = 1 To 10 Step 4 : Next
        Console.WriteLine(i)
        SyncLock o
            Console.WriteLine(TypeName(o) & IsNumeric("5") & IsNothing(Nothing))
        End SyncLock
    End Sub
End Module
