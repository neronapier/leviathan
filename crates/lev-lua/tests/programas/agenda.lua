-- Objetos con metatablas, cadenas y ordenación.
local Agenda = {}
Agenda.__index = Agenda

function Agenda.nueva(titulo, ...)
  return setmetatable({ titulo = titulo, fichas = { ... }, total = select("#", ...) }, Agenda)
end

function Agenda:anade(nombre, correo, edad)
  if not nombre or nombre == "" then
    return nil, "sin nombre"
  elseif edad and (edad < 0 or edad > 130) then
    return nil, "edad imposible: " .. edad
  end
  self.total = self.total + 1
  self.fichas[#self.fichas + 1] = { nombre = nombre, correo = correo or "-", edad = edad or false }
  return self
end

function Agenda:busca(patron)
  local r = {}
  for i, f in ipairs(self.fichas) do
    if f.nombre:find(patron) or f.correo:match(patron) then r[#r + 1] = i .. ":" .. f.nombre end
  end
  return table.concat(r, ", "), #r
end

function Agenda:ordena(por)
  table.sort(self.fichas, function(a, b)
    local x, y = a[por] or 0, b[por] or 0
    if x == y then return a.nombre < b.nombre end
    return x < y
  end)
  return self
end

local a = Agenda.nueva("trabajo")
a:anade("Gonzales Alberto", "gonzales.alberto2026@gmail.com", 41):anade("Pérez Juan", nil, 29)
print(a:anade("", "x"))
print(a:anade("Rojas Marta", nil, 200))
assert(a:anade("Rojas Marta", "rojas.marta@example.org"))
print(a:busca("^P"), (a:busca("gmail")))
print(a:busca("a"))
for _, f in ipairs(a:ordena("edad").fichas) do print(f.nombre, f.correo, f.edad) end
print(a.titulo, a.total, #a.fichas)
print(("%-10s|%5.2f|%q"):format("abc", 3.14159, "a\nb\"c\0d"))
