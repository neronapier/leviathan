-- Enteros y operadores de bits (5.3 en adelante).
print(7 // 2, -7 // 2, 7.5 // 2, 1 << 10, 0xFF >> 3, 5 & 3, 5 | 3, 5 ~ 3, ~0)
print(math.maxinteger, math.mininteger, 1e15, 2^53, 3 | 0, 10 / 2)
local a, b = 12, 5
print(a // b, a % b, a & b, a | b, a ~ b, a << b, a >> 1, ~a, 1 << b, a // 5, a & 7)
print(1 == 1.0, math.type(1), math.type(1.0), 100000000000000, 0.1, -0.0, 1/0, -1/0)
