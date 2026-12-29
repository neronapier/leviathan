#!/bin/sh
# Instala Leviathan para este usuario, sin permisos de administrador. Con --quitar, lo desinstala.
# PREFIX cambia el sitio; por omisión, ~/.local.
set -eu
aqui=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
p=${PREFIX:-${HOME:-}/.local}
case $p in
/?*) ;;
*) echo "La carpeta de instalación debe ser una ruta absoluta: «$p»" >&2; exit 2 ;;
esac
# Lo que se instala y lo único que se quita. La marca va la última.
marca=share/leviathan/instalado.txt
archivos="bin/leviathan bin/leviathan-ia share/applications/leviathan.desktop share/mime/packages/leviathan.xml"
for n in 16 24 32 48 128 256 512; do
    archivos="$archivos share/icons/hicolor/${n}x$n/apps/leviathan.png"
done

case ${1:-} in
--quitar)
    if [ "$(head -n 1 -- "$p/$marca" 2>/dev/null)" != "Leviathan" ]; then
        echo "En $p no hay ninguna instalación de Leviathan hecha con este guion. No se ha quitado nada." >&2
        exit 1
    fi
    for a in $archivos "$marca"; do
        if [ -f "$p/$a" ]; then rm -f -- "$p/$a"; fi
    done
    rmdir -- "$p/share/leviathan" 2>/dev/null || :
    echo "Leviathan desinstalado de $p. Tus análisis y plugins no se han tocado."
    ;;
"")
    for a in $archivos; do
        mkdir -p -- "$p/${a%/*}"
        # Con otro nombre y de una vez: así se puede actualizar con el programa abierto.
        cp -- "$aqui/$a" "$p/$a.nuevo"
        mv -f -- "$p/$a.nuevo" "$p/$a"
    done
    # El menú no siempre mira en ~/.local/bin: se le da la ruta entera, con los escapes que pide el formato.
    RUTA="$p/bin/leviathan" awk '
        /^Exec=/ {
            r = ENVIRON["RUTA"]; s = ""
            for (i = 1; i <= length(r); i++) {
                c = substr(r, i, 1)
                if (c == "\\") c = "\\\\\\\\"
                else if (c == "\"" || c == "`" || c == "$") c = "\\\\" c
                else if (c == "%") c = "%%"
                s = s c
            }
            print "Exec=\"" s "\" %f"; next
        }
        { print }' "$aqui/share/applications/leviathan.desktop" > "$p/share/applications/leviathan.desktop"
    mkdir -p -- "$p/${marca%/*}"
    { echo "Leviathan"; echo "Instalado por instalar.sh. Para quitarlo: instalar.sh --quitar"; } > "$p/$marca"
    echo "Leviathan instalado en $p/bin/leviathan"
    case ":$PATH:" in *":$p/bin:"*) ;; *) echo "Para usarlo en una consola, añade $p/bin a PATH." ;; esac
    ;;
*)
    echo "uso: $0 [--quitar]" >&2
    exit 2
    ;;
esac
# Si faltan estas órdenes, el escritorio lo hará al iniciar sesión.
if command -v update-mime-database >/dev/null 2>&1; then update-mime-database "$p/share/mime" >/dev/null 2>&1 || :; fi
if command -v update-desktop-database >/dev/null 2>&1; then update-desktop-database "$p/share/applications" >/dev/null 2>&1 || :; fi
if command -v gtk-update-icon-cache >/dev/null 2>&1; then gtk-update-icon-cache -q -t "$p/share/icons/hicolor" >/dev/null 2>&1 || :; fi
