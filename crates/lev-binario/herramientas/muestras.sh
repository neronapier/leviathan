#!/usr/bin/env bash
# Compila las muestras con símbolos y sus copias sin ellos. Uso: muestras.sh <carpeta>
# Fuentes: SQLite, Lua, zstd y meshoptimizer, tomadas de sus crates; Go y este mismo proyecto en Rust.
set -u
M=$(realpath -m "$1"); aqui=$(dirname "$(realpath "$0")"); mkdir -p "$M"/{src,con,sin}; cd "$M/src" || exit 1
traer() { [ -d "$1-$2" ] || curl -sL "https://static.crates.io/crates/$1/$1-$2.crate" | tar xz; }
traer libsqlite3-sys 0.30.1; traer lua-src 547.0.0; traer meshopt 0.4.1; traer zstd-sys 2.0.13+zstd.1.5.6
SQL=$M/src/libsqlite3-sys-0.30.1/sqlite3; LUA=$(dirname "$(find "$M/src" -name lapi.c | head -1)"); ZST=$M/src/zstd-sys-2.0.13+zstd.1.5.6/zstd/lib
MESH=$(dirname "$(find "$M/src" -name indexgenerator.cpp | head -1)")
cat > principal.c <<'C'
#include "sqlite3.h"
#include <stdio.h>
int main(int n, char **v) { sqlite3 *b; if (sqlite3_open(n > 1 ? v[1] : ":memory:", &b)) return 1; puts(sqlite3_libversion()); return sqlite3_close(b); }
C
cat > principal_lua.c <<'C'
#include "lua.h"
#include "lualib.h"
#include "lauxlib.h"
int main(int n, char **v) { lua_State *L = luaL_newstate(); luaL_openlibs(L); return luaL_dostring(L, n > 1 ? v[1] : "print(1)"); }
C
cat > malla.cpp <<'C'
#include "meshoptimizer.h"
#include <map>
#include <string>
#include <stdexcept>
#include <vector>
#include <iostream>
#include <algorithm>
struct Forma { virtual ~Forma() {} virtual double area() const = 0; };
struct Cuadro : Forma { double l; Cuadro(double x) : l(x) { if (x < 0) throw std::runtime_error("negativo"); } double area() const override { return l * l; } };
int main(int n, char **v) {
  std::map<std::string, int> m; std::vector<unsigned> i(300);
  for (int k = 0; k < 300; k++) { i[k] = k % 17; m["clave" + std::to_string(k % 13)] += k; }
  try { Cuadro c(n - 2.0); std::cout << c.area(); } catch (std::exception &e) { std::cerr << e.what(); }
  meshopt_optimizeVertexCache(i.data(), i.data(), i.size(), 17);
  std::sort(i.begin(), i.end()); std::cout << i[5] << m.size() << "\n"; }
C
n() { nice -n 10 "$@"; }
par() { while [ "$(jobs -rp | wc -l)" -ge 6 ]; do wait -n; done; }
c() { # nombre, orden...
  local s=$1; shift; [ -s "$M/con/$s" ] || { par; n "$@" -o "$M/con/$s" 2>"$M/con/$s.log" & }; }
LUAC=$(ls "$LUA"/*.c | grep -v -E '/(lua|luac|onelua|ltests).c')" principal_lua.c -I$LUA"; ZSTC=$(ls "$ZST"/{common,compress,decompress}/*.c)
for O in O0 O1 O2 O3 Os; do for C in gcc clang; do
  c sqlite-$C-$O $C -$O -I"$SQL" principal.c "$SQL/sqlite3.c" -lm; done; done
SE="-fno-asynchronous-unwind-tables -fno-unwind-tables"
for C in gcc clang; do
  c sqlite-$C-sin_eh $C -O2 $SE -I"$SQL" principal.c "$SQL/sqlite3.c" -lm
  c sqlite-$C-sin_eh-nopie $C -O2 -no-pie -fno-pie $SE -I"$SQL" principal.c "$SQL/sqlite3.c" -lm
  c lua-$C-Os-sin_eh $C -Os $SE $LUAC -lm
  c lua-$C-m32 $C -m32 -O2 $LUAC -lm
  c lua-$C-m32-sin_eh $C -m32 -O2 $SE $LUAC -lm
  c zstd-$C.so $C -shared -fPIC -O2 -DZSTD_DISABLE_ASM -I"$ZST" $ZSTC
done
for C in g++ clang++; do for O in O0 O2; do c malla-$C-$O $C -$O -I"$MESH" malla.cpp "$MESH"/*.cpp; done; done
c sqlite-gcc-static gcc -O2 -static -I"$SQL" principal.c "$SQL/sqlite3.c" -lm
c malla-g++-static g++ -O2 -static -I"$MESH" malla.cpp "$MESH"/*.cpp
W=x86_64-w64-mingw32; X=i686-w64-mingw32
c sqlite-mingw64.exe $W-gcc -O2 -I"$SQL" principal.c "$SQL/sqlite3.c"
c sqlite-mingw32.exe $X-gcc -O2 -I"$SQL" principal.c "$SQL/sqlite3.c"
c malla-mingw64.exe $W-g++ -O2 -static -I"$MESH" malla.cpp "$MESH"/*.cpp
c malla-mingw32.exe $X-g++ -O2 -static -I"$MESH" malla.cpp "$MESH"/*.cpp
# ARM64 y Apple: no hay bibliotecas de C para ellos, así que se enlaza sin resolver los símbolos externos.
mkdir -p cab && cat > cab/todo.h <<'C'
#pragma once
#include <stddef.h>
#include <stdint.h>
#include <limits.h>
#include <stdarg.h>
void *memcpy(void *, const void *, size_t); void *memmove(void *, const void *, size_t); void *memset(void *, int, size_t);
void *malloc(size_t); void *calloc(size_t, size_t); void free(void *); void abort(void); void exit(int); char *getenv(const char *);
typedef struct F FILE; extern FILE *stderr; int fprintf(FILE *, const char *, ...); int printf(const char *, ...); int fflush(FILE *);
int memcmp(const void *, const void *, size_t); size_t strlen(const char *); void qsort(void *, size_t, size_t, int (*)(const void *, const void *));
typedef long time_t; typedef long clock_t; clock_t clock(void);
#define CLOCKS_PER_SEC 1000000
C
for h in string stdlib stdio time assert errno; do echo '#include "todo.h"' > cab/$h.h; done; echo '#define assert(x) ((void)0)' >> cab/assert.h
G="-I$M/src/cab"
Z="-O2 -DZSTD_DISABLE_ASM -DNDEBUG -I$ZST $ZSTC"
c lua-arm64.dll clang --target=aarch64-w64-mingw32 -isystem /usr/$W/include -O2 -fuse-ld=lld -nostdlib -shared -Wl,-Xlink=/force:unresolved $LUAC
c sqlite-pdb.exe clang --target=$W -O2 -g -gcodeview -fuse-ld=lld -Wl,--pdb="$M/sqlite.pdb" -I"$SQL" principal.c "$SQL/sqlite3.c"
c zstd-arm64.so clang --target=aarch64-linux-gnu $G -O2 -fPIC -shared -nostdlib -fuse-ld=lld $Z
mac() { # arquitectura
  mkdir -p mac-$1 && (cd mac-$1 && n clang --target=$1-apple-macos12 -U__APPLE__ $G $Z -c && n ld64.lld -arch $1 -platform_version macos 12 12 -dylib -undefined dynamic_lookup -o "$M/con/zstd-macos-$1.dylib" *.o) 2>"$M/con/zstd-macos-$1.dylib.log"; }
for A in arm64 x86_64; do [ -s "$M/con/zstd-macos-$A.dylib" ] || { par; mac $A & }; done
cat > libre.c <<'C'
typedef unsigned long size_t;
int externa(int, const char *);
static int mezcla(int a) { return a * 31 ^ (a >> 3); }
__attribute__((noinline)) int tabla(int x) { switch (x) { case 0: return externa(1, "cero"); case 1: return mezcla(x) + externa(2, "uno"); case 2: return externa(3, "dos"); case 3: return externa(4, "tres") * 3; case 4: return externa(9, "cuatro"); case 5: return x / 7 + externa(8, "cinco"); case 6: externa(7, "seis"); return 2; default: return -1; } }
__attribute__((noinline)) int suma(const int *v, int n) { int s = 0; for (int i = 0; i < n; i++) s += tabla(v[i]); return s; }
static int por_puntero(int x) { return externa(x, "puntero"); }
int (*const gestores[])(int) = { por_puntero, tabla };
int inicio(int n) { int v[4] = { n, 1, 2, 3 }; return gestores[n & 1](suma(v, 4)); }
void _start(void) { inicio(3); for (;;) externa(0, "fin"); }
C
c libre-arm64.so clang --target=aarch64-linux-gnu -O2 -fPIC -shared -nostdlib -fuse-ld=lld libre.c
mkdir -p go && cd go && cat > main.go <<'C'
package main

import (
	"encoding/json"
	"fmt"
	"net/http"
	"sort"
)

type P struct {
	N string
	E int
}

func suma(a []int) (s int) {
	for _, x := range a {
		s += x
	}
	return
}
func main() {
	v := []int{3, 1, 2}
	sort.Ints(v)
	b, _ := json.Marshal(P{"x", suma(v)})
	fmt.Println(string(b))
	if len(v) == 9 {
		http.ListenAndServe(":0", nil)
	}
}
C
printf 'module muestra\ngo 1.24\n' > go.mod
wait
for t in linux/amd64 linux/arm64 linux/386 windows/amd64 windows/arm64 windows/386 darwin/amd64 darwin/arm64; do
  s=go-${t%/*}-${t#*/}; [ -s "$M/con/$s" ] || CGO_ENABLED=0 GOOS=${t%/*} GOARCH=${t#*/} n go build -p 6 -o "$M/con/$s" . 2>"$M/con/$s.log"; done
[ -s "$M/con/go-cgo" ] || CGO_ENABLED=1 n go build -p 6 -buildmode=pie -ldflags=-linkmode=external -o "$M/con/go-cgo" . 2>"$M/con/go-cgo.log"
cd "$M/src"
R=${CARGO_TARGET_DIR:-$aqui/../target}/release/examples/medir; [ -s "$R" ] && cp "$R" "$M/con/rust-medir"
cat > r.rs <<'C'
use std::collections::BTreeMap;
trait F { fn a(&self) -> f64; }
struct C(f64); struct R(f64, f64);
impl F for C { fn a(&self) -> f64 { self.0 * 3.5 } }
impl F for R { fn a(&self) -> f64 { self.0 * self.1 } }
fn main() {
    let mut m: BTreeMap<String, Vec<Box<dyn F + Send>>> = BTreeMap::new();
    for (i, p) in std::env::args().enumerate() { m.entry(p).or_default().push(if i % 2 == 0 { Box::new(C(i as f64)) } else { Box::new(R(1.0, i as f64)) }); }
    let h = std::thread::spawn(move || m.values().flatten().map(|f| f.a()).sum::<f64>());
    println!("{:?}", h.join().unwrap());
}
C
c rust-O0 rustc --edition 2021 r.rs; c rust-O3 rustc --edition 2021 -O r.rs; c rust-abort rustc --edition 2021 -O -Cpanic=abort r.rs
wait
cd "$M/con"; for f in *; do case $f in *.log) continue;; esac; [ -s "$f" ] || continue; [ -s "../sin/$f" ] && [ "../sin/$f" -nt "$f" ] || case $f in
  go-darwin*|*.dylib|*arm64.so|go-linux-arm64) llvm-strip -o "../sin/$f" "$f";; go-windows-arm64|lua-arm64.dll|sqlite-pdb.exe) llvm-strip -o "../sin/$f" "$f";; *mingw32*|go-windows-386) $X-strip -o "../sin/$f" "$f";; *) strip -o "../sin/$f" "$f";; esac; done
find "$M/con" -name '*.log' -empty -delete; ls "$M/con" | wc -l
