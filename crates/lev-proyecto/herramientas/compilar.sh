#!/bin/bash
# Compila los programas de muestra: programa × (gcc O2, gcc O0, clang O2). Deja con DWARF y sin símbolos. Uso: compilar.sh CARPETA
cd "$1" || exit 1; mkdir -p bin
S=$PWD/src
hacer(){ # nombre lenguaje libs flags -- fuentes
  local n=$1 cc=$2 libs=$3 fl=$4; shift 5
  for v in gcc-O2 gcc-O0 clang-O2; do
    local C=${v%-*} O=${v#*-}
    [ $cc = c++ ] && { [ $C = gcc ] && C=g++ || C=clang++; }
    local d=obj/$n.$v; mkdir -p $d; local o=() 
    for f in "$@"; do
      local k=$d/$(echo ${f#$S/} | tr / _).o; o+=($k)
      echo "$C -w -g -gdwarf-4 -$O $fl -c $f -o $k"
    done > $d/orden
    xargs -P 6 -d '\n' -n1 sh -c < $d/orden 2> $d/err
    $C ${o[@]} -o bin/$n.$v.dbg $libs 2>> $d/err && strip -s -o bin/$n.$v bin/$n.$v.dbg || { echo "FALLA $n $v"; head -5 $d/err; }
  done
}
l=$S/lua; hacer lua cc "-lm -ldl" "-DLUA_USE_LINUX" -- $(ls $l/*.c | grep -vE 'onelua|ltests|luac.c') 
z=$S/zlib; hacer zlib cc "" "-I$z -DHAVE_UNISTD_H" -- $z/*.c $z/test/minigzip.c
b=$S/bzip2; hacer bzip2 cc "" "-D_FILE_OFFSET_BITS=64 -DNORETURN= -DBZ_UNIX=1 -include bz_version.h -I$b" -- $b/{blocksort,huffman,crctable,randtable,compress,decompress,bzlib,bzip2}.c
c=$S/chibicc; hacer chibicc cc "" "-std=gnu11" -- $c/*.c
n=$S/ninja/src; hacer ninja c++ "-lpthread" "-std=c++14" -- $(ls $n/*.cc | grep -vE 'test|win32|\.in\.|browse|hash_collision')
m=$S/mujs; hacer mujs cc "-lm" "-I$m" -- $(ls $m/js*.c $m/regexp.c $m/utf*.c $m/main.c 2>/dev/null | sort -u)
w=$S/wren; hacer wren cc "-lm" "-I$w/src/include -I$w/src/vm -I$w/src/optional" -- $w/src/vm/*.c $w/src/optional/*.c $(ls $w/example/embedding/main.c 2>/dev/null)
q=$S/lz4; hacer lz4 cc "-lpthread" "-I$q/lib -DXXH_NAMESPACE=LZ4_" -- $q/programs/*.c $q/lib/*.c
s=$S/zstd; hacer zstd cc "-lpthread" "-I$s/lib -I$s/lib/common -I$s/programs -DZSTD_DISABLE_ASM -DZSTD_MULTITHREAD" -- $s/programs/*.c $s/lib/{common,compress,decompress,dictBuilder}/*.c
x=$S/box2d; hacer box2d c++ "-lm" "-std=c++11 -I$x/include -I$x/src" -- $(find $x/src -name '*.cpp' | sort) $x/principal.cpp
p=$S/picoc; hacer picoc cc "-lm -lreadline" "-std=gnu11 -DUNIX_HOST -DVER=\\\"1\\\" -DTAG=\\\"1\\\"" -- $(ls $p/*.c $p/platform/{platform,library}_unix.c $p/cstdlib/*.c)
# Los mismos, enlazados con las bibliotecas dentro.
for n in lua zlib chibicc bzip2 mujs wren picoc zstd; do for v in gcc-O2 clang-O2; do
  gcc -static obj/$n.$v/*.o -o bin/$n.$v-est.dbg -lm -lpthread 2>/dev/null && strip -s -o bin/$n.$v-est bin/$n.$v-est.dbg || echo "sin $n $v"
done; done; rm -f bin/picoc*est*
