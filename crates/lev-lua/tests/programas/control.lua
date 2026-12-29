-- Bucles anidados, salidas en medio, cortocircuitos y valores booleanos.
local function clase(n)
  if n < 0 then return "negativo"
  elseif n == 0 then return "cero"
  elseif n % 2 == 0 and n > 10 then return "par grande"
  elseif n % 2 == 0 or n == 7 then return "par o siete" end
  return "otro"
end
for _, n in ipairs { -3, 0, 4, 7, 9, 12 } do io.write(clase(n), ";") end
print()
local i, s = 0, 0
while true do
  i = i + 1
  if i > 20 then break end
  if i % 3 ~= 0 then
    local j = i
    repeat
      j = j - 2
      if j == 5 then break end
      s = s + j
    until j < 0 or s > 90 and i > 15
  end
end
print(i, s)
for x = 10, 1, -3 do
  for y = x, x + 2 do
    if y == 8 then break end
    io.write(x, ",", y, " ")
  end
end
print()
local function f(a, b, c)
  local x = a and b or c
  local y = not (a or b) and c
  local z = (a or b) and (b or c)
  local w = a == b
  local v = a ~= nil and a ~= c
  return tostring(x), tostring(y), tostring(z), tostring(w), tostring(v)
end
for _, a in ipairs { 1, 2 } do
  for _, b in ipairs { false, true } do
    for _, c in ipairs { false, true } do
      print(f(a == 1 and b, b, c))
      print(f(nil, c, a))
    end
  end
end
local a, b, c = 1, 2, 3
a, b, c = c, a, b
print(a, b, c)
local t = { 1, 2 }
local k = 1
k, t[k] = 2, "x"
print(k, t[1], t[2])
do
  local a = a + 1
  print(a)
end
print(a, 7 % 3, -7 % 3, 2 ^ 10, 7 / 2, -2 ^ 2, not nil == true, 1 .. 2)
local n = 0
for l, r in pairs({ 10, 20, 30 }) do n = n + l * r end
print(n, #"hola", -(-3), - -3)
