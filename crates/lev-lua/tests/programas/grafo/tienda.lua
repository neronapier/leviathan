local json = require("lib.json")
local M = {}
local total = 0
IVA = 4

local Articulo = {}
Articulo.__index = Articulo

function Articulo.nuevo(base)
  local o = setmetatable({}, Articulo)
  o.base = base
  return o
end

function Articulo:valor()
  return self.base + self.base * IVA
end

function Articulo:ver()
  return "articulo " .. self:valor()
end

local Libro = setmetatable({}, { __index = Articulo })
Libro.__index = Libro

function Libro:valor()
  return self.base * 2
end

local function redondear(n)
  return math.floor(n)
end

local function sumar(ps)
  for _, p in ipairs(ps) do
    total = total + p:ver()
  end
  return total
end

local function recursiva(n)
  if n < 2 then return n end
  return recursiva(n - 1) + recursiva(n - 2)
end

function M.principal()
  local a = Articulo.nuevo(3)
  local l = setmetatable({ base = 2 }, Libro)
  print(a:ver(), l:valor(), json.escribe(total))
  return sumar({ a, l }), redondear(recursiva(7))
end

function M.cada(f)
  return function(x) return f(redondear(x)) end
end

return M
