-- Guion para comparar un lua reconstruido con el original: solo salida determinista (sin direcciones ni horas).
-- Tablas
local t = {}
for i = 1, 40 do t[i] = (i * 37) % 41 end
table.sort(t)
print(#t, t[1], t[20], t[40], table.concat(t, ",", 1, 8))
table.insert(t, 3, 99); print(table.remove(t, 3), table.unpack(t, 1, 4))
table.sort(t, function(a, b) return a % 7 < b % 7 or a % 7 == b % 7 and a > b end)
print(table.concat(t, " ", 1, 12))
local saldos = { ["Gonzales Alberto"] = 120.5, ["Pérez Juan"] = -3, otra = { 1, { 2, 3 } } }
local claves = {}
for k in pairs(saldos) do claves[#claves + 1] = k end
table.sort(claves); print(table.concat(claves, "|"), saldos.otra[2][2])
for i = 1, 300 do saldos["k" .. i] = i end
for i = 1, 300, 2 do saldos["k" .. i] = nil end
local n, s = 0, 0
for k, v in pairs(saldos) do if type(v) == "number" then n = n + 1; s = s + v end end
print(n, s)
-- Metatablas
local Punto = {}; Punto.__index = Punto
Punto.__add = function(a, b) return setmetatable({ x = a.x + b.x, y = a.y + b.y }, Punto) end
Punto.__eq = function(a, b) return a.x == b.x and a.y == b.y end
Punto.__tostring = function(p) return "(" .. p.x .. ";" .. p.y .. ")" end
Punto.__call = function(p, k) return p.x * k end
local p = setmetatable({ x = 1, y = 2 }, Punto)
print(tostring(p + p), p + p == setmetatable({ x = 2, y = 4 }, Punto), p(10))
print(setmetatable({}, { __index = function(_, k) return k .. "!" end }).hola)
-- Cadenas
local c = "uno dos  tres, cuatro"
print(#c, c:upper(), c:rep(2, "/"), c:sub(-6, -2), c:reverse(), c:byte(1, 3))
for a, b in c:gmatch("(%a)(%a+)") do io.write(b, a, " ") end print()
print(c:gsub("%w+", function(x) return #x > 3 and x:upper() or nil end))
print(c:find("tr(.)s"), ("x=1,y=2"):gsub("(%w)=(%w)", "%2=%1"))
print(string.format("%5d|%-6s|%05.1f|%x|%q|%g|%e", 42, "ab", 3.14159, 255, "a\n\"b\"", 1e20, 12345.678))
print(#string.pack("<i4d", 7, 2.5), string.unpack("<i4d", string.pack("<i4d", 7, 2.5)))
print(utf8.char(241, 8364), utf8.len("ñandú"), "10" + 5, "0x10" * 1, 10 .. "")
-- Aritmética
print(1 / 3, 2 ^ 0.5, 7 // 2, -7 // 2, 7 % -3, -7.5 % 2, 1e15, 1e100, 3 | 8, ~5, 1 << 62, 5 // 0.0, -5 % math.huge)
print(math.maxinteger + 1 == math.mininteger, math.floor(-3.5), math.fmod(-7, 3), math.sqrt(2), math.sin(1), math.exp(1), math.log(8, 2))
print(math.type(1), math.type(1.0), math.tointeger(3.0), 0.1 + 0.2 == 0.3, 100000000000000, 2 ^ 53, 1 == 1.0, 1 < 1.5, "a" < "b")
local x = 0.0; for i = 1, 1000 do x = x + 1 / i end print(string.format("%.15g", x))
for i = 1.0, 2.0, 0.25 do io.write(i, " ") end for i = 5, 1, -2 do io.write(i, " ") end print()
-- Cierres
local function contador(k) return function() k = k + 1; return k end, function() return k end end
local suma, mira = contador(5); suma(); suma(); print(mira())
local fs = {}; for i = 1, 3 do fs[i] = function() i = i + 1; return i end end
print(fs[1](), fs[1](), fs[2](), fs[3]())
local function var(...) return select("#", ...), select(2, ...) end
print(var(1, nil, "tres", nil))
local function fib(k) if k < 2 then return k end return fib(k - 1) + fib(k - 2) end
local function baja(k) if k == 0 then return "fondo" end return baja(k - 1) end
print(fib(20), baja(100000))
-- Corrutinas
local co = coroutine.create(function(a, b)
    local d = coroutine.yield(a + b)
    local e, f = coroutine.yield(d * 2)
    return e .. f
end)
print(coroutine.resume(co, 1, 2)); print(coroutine.resume(co, 10)); print(coroutine.resume(co, "x", "y")); print(coroutine.resume(co))
print(coroutine.status(co))
local gen = coroutine.wrap(function() for i = 1, 4 do coroutine.yield(i * i) end end)
print(gen(), gen(), gen(), gen())
print(select(2, coroutine.resume(coroutine.create(function() local a = nil; return a.b end))))
-- Errores
print(pcall(error, { codigo = 7 }) == false, select(2, pcall(error, "mensaje", 0)))
print(pcall(function() return 1 + {} end))
print(pcall(function() return #5 end))
print(pcall(string.rep, "x", -1), pcall(string.format, "%d", 1.5))
print(xpcall(function() error("dentro") end, function(m) return "tratado: " .. m end))
print(select(2, load("x = = 1")), load("return 1 + 1")())
local function desborda() return 1 + desborda() end
local bien, m = pcall(desborda); print(bien, (m:gsub("\n.*", "")):match("stack overflow") )
do local cerrada <close> = setmetatable({}, { __close = function() print("cerrada") end }); print("dentro") end
goto fin
print("no se imprime")
::fin::
-- Memoria
local vivos = setmetatable({}, { __mode = "v" })
for i = 1, 2000 do vivos[i] = { i } end
collectgarbage(); collectgarbage()
local q = 0; for _ in pairs(vivos) do q = q + 1 end print(q)
error("final con error")
