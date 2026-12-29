-- Variables <const> y <close> (5.4 en adelante).
local function r(n) return setmetatable({}, { __close = function() print("cierra", n) end }) end
local K <const> = 42
do
  local a <close> = r("a")
  local b <close> = r("b")
  print("dentro", K)
end
for i = 1, 3 do
  local c <close> = r(i)
  if i == 2 then break end
  print("vuelta", i)
end
local function f()
  local d <close> = r("d")
  return "valor"
end
print(f())
