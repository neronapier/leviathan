-- Programa propio que da lo mismo en todas las versiones de Lua.
local Inventario = {}
Inventario.__index = Inventario

function Inventario.nuevo(duena)
  return setmetatable({ duena = duena, cosas = {}, total = 0 }, Inventario)
end

function Inventario:guardar(nombre, cuantas)
  if cuantas <= 0 then return false, "cantidad no válida" end
  self.cosas[nombre] = (self.cosas[nombre] or 0) + cuantas
  self.total = self.total + cuantas
  return true
end

local function ordenadas(t)
  local r = {}
  for k in pairs(t) do r[#r + 1] = k end
  table.sort(r)
  local i = 0
  return function()
    i = i + 1
    if r[i] then return r[i], t[r[i]] end
  end
end

local a = Inventario.nuevo("Pérez Juana")
print(a:guardar("tornillo", 12), a:guardar("tuerca", 7), a:guardar("tornillo", 3))
print(select(2, a:guardar("nada", 0)))
for nombre, n in ordenadas(a.cosas) do
  local clase
  if n > 10 then clase = "muchas" elseif n > 5 then clase = "varias" else clase = "pocas" end
  print(string.format("%-10s %3d %s", nombre, n, clase))
end
local n, pasos = 27, 0
while n ~= 1 do
  if n % 2 == 0 then n = n / 2 else n = 3 * n + 1 end
  pasos = pasos + 1
end
print(a.duena, string.format("%d", a.total), string.format("%d", pasos))
local bien, e = pcall(function() error({ codigo = 4 }) end)
print(bien, e.codigo)
