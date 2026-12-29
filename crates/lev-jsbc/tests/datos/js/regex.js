print("a1b22c".replace(/\d+/g, function (m) { return "<" + m + ">"; }), /^[/\]]+$/.test("/]"), /a\/b/.source, "2026-12-28".match(/(\d+)-(\d+)/)[2]);
print(/(?<y>\d{4})/.exec("en 2026").index, /\u{1F600}/u.test("😀"), /[\u0400-\u04FF]/.test("ж"), "aXbX".split(/x/i).length, /\n\t\\/.test("\n\t\\"), new RegExp("a+", "gy").flags, /./s.test("\n"));
var re = /o/g, m, n = 0; while (m = re.exec("foo boo")) n += m.index; print(n, re.lastIndex);
