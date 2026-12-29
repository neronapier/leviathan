-- goto (5.2 en adelante y LuaJIT).
for i = 1, 4 do
  for j = 1, 4 do
    if j == 2 then goto sigue end
    if i * j > 8 then goto fuera end
    io.write(i * j, " ")
    ::sigue::
  end
end
::fuera::
print()
do
  local n = 0
  ::otra::
  n = n + 1
  if n < 5 then goto otra end
  print(n)
end
