var s = "áéí\u0000\u2028\"'`\\\n\t😀\ud800 ${x}"; print(s.length, escape(s)); print(JSON.stringify(s));
print("abc"[1], "abc".charAt(2), "a-b-c".split("-").reverse().join("+"), "x".repeat(3).length);
function t(a, b) { return `uno ${a} dos ${b + 1} \`tres\` $\{no}`; } print(t("q", 4), `${t}`.length > 5, `${1}${2}`);
function tag(s, ...v) { return s.raw.join("|") + "#" + s.join("|") + "#" + v.join(); } print(tag`a${1}b\n${2}c`); print(tag`solo`);
function dos() { return ((x) => x)`k`; } print(dos() === dos());
print("prototipo" in { prototipo: 1 }, { "a b": 1, 3: 2, "-1": 4 }["a b"], ({ __proto__: null }) instanceof Object);
