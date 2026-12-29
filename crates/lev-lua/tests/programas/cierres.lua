-- Variables capturadas, argumentos variables, corrutinas y tablas largas.
local function contador(paso)
  local n = 0
  return function() n = n + paso return n end, function(v) n = v end
end
local mas, pon = contador(3)
mas() mas() print(mas()) pon(100) print(mas())
local fs = {}
for i = 1, 3 do
  local x = i * 10
  fs[i] = function(d) x = x + (d or 0) return i, x end
end
fs[1](5) print(fs[1](1)) print(fs[2]()) print(fs[3](-1))
local ws, w = {}, 0
while w < 3 do
  w = w + 1
  local y = w
  ws[w] = function() y = y + w return y end
end
print(ws[1](), ws[1](), ws[2](), ws[3]())
local function var(...)
  local a, b = ...
  local t = { n = select("#", ...), ... }
  return b, a, t.n, #t, ...
end
print(var(1, 2, 3)) print((var(1, 2, 3))) print(var())
print(select(2, pcall(function(...) error({ ... }, 0) end, 1))[1])
local function fib(n) if n < 2 then return n end return fib(n - 1) + fib(n - 2) end
print(fib(15))
local function par(n) if n == 0 then return true end return (function(m) return m % 2 == 0 end)(n) end
print(par(4), par(5))
local co = coroutine.wrap(function(a)
  for i = 1, 3 do a = a + coroutine.yield(i, a) end
  return "fin", a
end)
print(co(1)) print(co(10)) print(co(20)) print(co(30))
local g = { 1, 2, 3, x = { y = { z = "hondo" } }, [10] = "diez", ["con espacio"] = true, 4, 5,
  6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
  31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
  55, 56, 57, 58, 59, 60 }
print(#g, g.x.y.z, g["con espacio"], g[10], g[51], g[60])
function g.x.f(a) return a end
function g.x:m(a) return self.y.z .. a end
print(g.x.f("q"), g.x:m("!"))
