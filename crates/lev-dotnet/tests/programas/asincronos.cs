using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Threading;
using System.Threading.Tasks;

namespace Pruebas.Asincronos;

public sealed class Cierre : IAsyncDisposable
{
    public async ValueTask DisposeAsync() { await Task.Yield(); Console.WriteLine("cerrado"); }
}

public class Servicio
{
    private int _n = 3;
    private readonly SemaphoreSlim _s = new(1);
    public async Task<int> SumarAsync(int a, int b)
    {
        await Task.Delay(1);
        _n++;
        return a + b + _n;
    }
    public async Task<string> VariosAsync(IEnumerable<int> v, CancellationToken ct = default)
    {
        var total = 0;
        foreach (var x in v)
        {
            total += await SumarAsync(x, total).ConfigureAwait(false);
            if (total > 100) break;
        }
        return "total " + total + (await SumarAsync(1, 1) > 5 ? " si" : " no");
    }
    public async Task<int> ConErrores(int caso)
    {
        int r = 0;
        await _s.WaitAsync();
        try
        {
            r = await Fallar(caso);
            r += 5;
        }
        catch (ArgumentException e) when (e.Message == "uno")
        {
            r = -1;
        }
        catch (InvalidOperationException)
        {
            r = await SumarAsync(100, 0) - _n;
        }
        finally
        {
            _s.Release();
            Console.WriteLine("libre " + _s.CurrentCount);
        }
        return r;
    }
    private static async Task<int> Fallar(int c)
    {
        await Task.Yield();
        if (c == 1) throw new ArgumentException("uno");
        if (c == 2) throw new InvalidOperationException("dos");
        return c * 2;
    }
    public async ValueTask<T> Generico<T>(Func<Task<T>> f, T otro) where T : class
    {
        T r = await f();
        return r ?? otro;
    }
    public async IAsyncEnumerable<int> Contar(int n, [EnumeratorCancellation] CancellationToken ct = default)
    {
        try
        {
            for (int i = 0; i < n; i++)
            {
                await Task.Delay(1, ct);
                yield return i * i;
                if (i == 5) yield break;
            }
        }
        finally { Console.WriteLine("fin contar"); }
    }
}

internal static class Programa
{
    static async Task Paralelo()
    {
        var t = Enumerable.Range(1, 4).Select(async x => { await Task.Yield(); return x * x; });
        int[] r = await Task.WhenAll(t);
        Console.WriteLine(string.Join(",", r));
        Func<int, Task> f = async n => await Task.Delay(n);
        await f(1);
    }
    static async void SinEspera(TaskCompletionSource<int> t) { await Task.Yield(); t.SetResult(8); }
    static async Task ConFinally()
    {
        try { await Task.Yield(); Console.WriteLine("cuerpo"); throw new IOException("x"); }
        catch (IOException e) { Console.WriteLine("captura " + e.Message); }
        finally { await Task.Yield(); Console.WriteLine("finally"); }
    }

    static async Task<int> Main()
    {
        var s = new Servicio();
        Console.WriteLine(await s.SumarAsync(1, 2));
        Console.WriteLine(await s.VariosAsync(new[] { 1, 2, 3, 40, 50 }));
        for (int i = 0; i < 3; i++) Console.WriteLine(await s.ConErrores(i));
        Console.WriteLine(await s.Generico<string>(async () => { await Task.Yield(); return null; }, "otro"));
        await foreach (var x in s.Contar(4)) Console.Write(x + " ");
        await foreach (var x in s.Contar(100)) if (x > 8) break;
        await Paralelo();
        var t = new TaskCompletionSource<int>();
        SinEspera(t);
        Console.WriteLine(await t.Task);
        await ConFinally();
        await using (new Cierre()) Console.WriteLine("dentro");
        return 0;
    }
}
