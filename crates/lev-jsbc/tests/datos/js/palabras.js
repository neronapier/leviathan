// Nombres que fueron palabras reservadas o solo lo son en algunos sitios.
function int(x) { return x + 1; }
function char() { return int.name; }
function async(x) { return x ? async(x - 1) : "fin"; }
function of() { return typeof get; }
var get = { of: 1, async: 2, get: 3, set: 4, static: 5, let: 6, int: 7, class: 8, new: 9 };
var float = 2.5, static_ = 1, goto = "g";
function local() { var int = 3, of = 4, abstract = int * of; return function () { return abstract + int + of; }; }
print(int(1), char(), async(2), of(), float, goto, local()());
print(get.of + get.async + get.get + get.set + get.static + get.let + get.int + get.class + get.new);
