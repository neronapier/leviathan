#!/bin/bash
# Descarga en $1/src los programas con los que se ajusta y se mide.
mkdir -p "$1/src" && cd "$1/src" || exit 1
b(){ timeout 100 git clone -q --depth 1 ${3:+-b $3} https://github.com/$1 $2 2>&1 | tail -1; }
b lua/lua lua v5.4.7 & b madler/zlib zlib & b libarchive/bzip2 bzip2 & b rui314/chibicc chibicc & b ninja-build/ninja ninja v1.12.1 &
b wren-lang/wren wren & b lz4/lz4 lz4 & b facebook/zstd zstd v1.5.6 & b erincatto/box2d box2d v2.4.1 & b jpoirier/picoc picoc &
wait
timeout 100 git clone -q --depth 1 https://codeberg.org/ccxvii/mujs mujs
# Lo que generan sus propios sistemas de compilación.
printf '#define BZ_VERSION "1.1.0"\n#ifndef SET_BINARY_MODE\n#define SET_BINARY_MODE(x)\n#endif\n' > bzip2/bz_version.h
echo 'int main(){return 0;}' > box2d/principal.cpp
