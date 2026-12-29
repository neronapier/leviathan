; Instalador por usuario: no pide permisos de administrador ni toca nada fuera de la carpeta y el registro de quien instala.
; /S instala o desinstala sin preguntar; /D=C:\ruta, al final y sin comillas, cambia la carpeta.
Unicode true
ManifestDPIAware true
!include "MUI2.nsh"
!include "x64.nsh"
!include "WinVer.nsh"
Name "Leviathan"
OutFile "${SALIDA}"
RequestExecutionLevel user
; Sin fechas: el mismo commit da siempre el mismo instalador.
SetDateSave off
SetCompressor /SOLID lzma
SetCompressorDictSize 64
InstallDir "$LOCALAPPDATA\Programs\Leviathan"
InstallDirRegKey HKCU "Software\Leviathan" "Carpeta"
!define MARCA "leviathan.instalado"
!define QUITAR "Software\Microsoft\Windows\CurrentVersion\Uninstall\Leviathan"
!define CLASES "Software\Classes"
VIProductVersion "@CUATRO@"
VIAddVersionKey "ProductName" "Leviathan"
VIAddVersionKey "FileDescription" "Instalador de Leviathan"
VIAddVersionKey "FileVersion" "@VERSION@"
VIAddVersionKey "LegalCopyright" ""

!define MUI_ICON "leviathan.ico"
!define MUI_UNICON "leviathan.ico"
!define MUI_FINISHPAGE_RUN "$INSTDIR\leviathan.exe"
!insertmacro MUI_PAGE_WELCOME
!insertmacro MUI_PAGE_DIRECTORY
!insertmacro MUI_PAGE_INSTFILES
!insertmacro MUI_PAGE_FINISH
!insertmacro MUI_UNPAGE_CONFIRM
!insertmacro MUI_UNPAGE_INSTFILES
!insertmacro MUI_LANGUAGE "Spanish"
!insertmacro MUI_LANGUAGE "English"
LangString EN_USO ${LANG_SPANISH} "Leviathan está abierto. Ciérralo y vuelve a intentarlo."
LangString EN_USO ${LANG_ENGLISH} "Leviathan is running. Close it and try again."
LangString SISTEMA ${LANG_SPANISH} "Leviathan necesita Windows 10 o posterior, de 64 bits."
LangString SISTEMA ${LANG_ENGLISH} "Leviathan needs 64-bit Windows 10 or later."
LangString VERBO ${LANG_SPANISH} "Abrir con Leviathan"
LangString VERBO ${LANG_ENGLISH} "Open with Leviathan"
LangString SIN_MARCA ${LANG_SPANISH} "En esta carpeta no hay una instalación de Leviathan. No se ha quitado nada."
LangString SIN_MARCA ${LANG_ENGLISH} "There is no Leviathan installation in this folder. Nothing was removed."
LangString DATOS ${LANG_SPANISH} "¿Borrar también tus análisis, preferencias y plugins? No se podrán recuperar.$\r$\n$LOCALAPPDATA\leviathan"
LangString DATOS ${LANG_ENGLISH} "Also delete your analyses, preferences and plugins? They cannot be recovered.$\r$\n$LOCALAPPDATA\leviathan"

; Un programa abierto no se puede sustituir ni borrar.
!macro UNCERRADO A
  ${If} ${FileExists} "$INSTDIR\${A}"
    ClearErrors
    FileOpen $2 "$INSTDIR\${A}" a
    ${If} ${Errors}
      MessageBox MB_OK|MB_ICONSTOP "$(EN_USO)" /SD IDOK
      SetErrorLevel 4
      Abort
    ${EndIf}
    FileClose $2
  ${EndIf}
!macroend

; Extensiones que se ofrecen en «Abrir con». Nunca se cambia el programa predeterminado de ninguna.
!macro TIPO E
  WriteRegStr HKCU "${CLASES}\Applications\leviathan.exe\SupportedTypes" "${E}" ""
!macroend
; Para los .exe y .dll, Windows no enseña «Abrir con»: va en el menú del botón derecho.
!macro VERBO E
  WriteRegStr HKCU "${CLASES}\SystemFileAssociations\${E}\shell\Leviathan" "" "$(VERBO)"
  WriteRegStr HKCU "${CLASES}\SystemFileAssociations\${E}\shell\Leviathan" "Icon" "$INSTDIR\leviathan.exe,0"
  WriteRegStr HKCU "${CLASES}\SystemFileAssociations\${E}\shell\Leviathan\command" "" '"$INSTDIR\leviathan.exe" "%1"'
!macroend
!macro SINVERBO E
  DeleteRegKey HKCU "${CLASES}\SystemFileAssociations\${E}\shell\Leviathan"
  DeleteRegKey /ifempty HKCU "${CLASES}\SystemFileAssociations\${E}\shell"
  DeleteRegKey /ifempty HKCU "${CLASES}\SystemFileAssociations\${E}"
!macroend

Function .onInit
  ${IfNot} ${RunningX64}
  ${OrIfNot} ${AtLeastWin10}
    MessageBox MB_OK|MB_ICONSTOP "$(SISTEMA)" /SD IDOK
    SetErrorLevel 3
    Abort
  ${EndIf}
FunctionEnd

; Solo se desinstala una carpeta con ruta absoluta y con la marca que dejó el instalador.
Function un.onInit
  StrCpy $0 $INSTDIR 1 1
  ${If} $INSTDIR == ""
  ${OrIf} $0 != ":"
  ${OrIfNot} ${FileExists} "$INSTDIR\${MARCA}"
    MessageBox MB_OK|MB_ICONSTOP "$(SIN_MARCA)" /SD IDOK
    SetErrorLevel 5
    Abort
  ${EndIf}
FunctionEnd

Section
  !insertmacro UNCERRADO "leviathan.exe"
  !insertmacro UNCERRADO "leviathan.com"
  !insertmacro UNCERRADO "leviathan-ia.exe"
  SetOutPath "$INSTDIR"
  File leviathan.exe
  File leviathan.com
  File leviathan-ia.exe
  File LEEME.txt
  File LICENCIAS.txt
  WriteUninstaller "$INSTDIR\desinstalar.exe"
  FileOpen $0 "$INSTDIR\${MARCA}" w
  FileWrite $0 "Leviathan @VERSION@$\r$\n"
  FileClose $0
  CreateShortcut "$SMPROGRAMS\Leviathan.lnk" "$INSTDIR\leviathan.exe"
  WriteRegStr HKCU "Software\Leviathan" "Carpeta" "$INSTDIR"
  WriteRegStr HKCU "${CLASES}\Applications\leviathan.exe" "FriendlyAppName" "Leviathan"
  WriteRegStr HKCU "${CLASES}\Applications\leviathan.exe\shell\open\command" "" '"$INSTDIR\leviathan.exe" "%1"'
  !insertmacro TIPO ".exe"
  !insertmacro TIPO ".dll"
  !insertmacro TIPO ".sys"
  !insertmacro TIPO ".ocx"
  !insertmacro TIPO ".elf"
  !insertmacro TIPO ".so"
  !insertmacro TIPO ".dylib"
  !insertmacro TIPO ".wasm"
  !insertmacro TIPO ".jar"
  !insertmacro TIPO ".class"
  !insertmacro TIPO ".apk"
  !insertmacro TIPO ".dex"
  !insertmacro TIPO ".pyc"
  !insertmacro TIPO ".luac"
  !insertmacro TIPO ".hbc"
  !insertmacro TIPO ".jsc"
  !insertmacro VERBO ".exe"
  !insertmacro VERBO ".dll"
  WriteRegStr HKCU "${QUITAR}" "DisplayName" "Leviathan@EDICION@"
  WriteRegStr HKCU "${QUITAR}" "DisplayVersion" "@VERSION@"
  WriteRegStr HKCU "${QUITAR}" "DisplayIcon" "$INSTDIR\leviathan.exe"
  WriteRegStr HKCU "${QUITAR}" "InstallLocation" "$INSTDIR"
  WriteRegStr HKCU "${QUITAR}" "UninstallString" '"$INSTDIR\desinstalar.exe"'
  WriteRegStr HKCU "${QUITAR}" "QuietUninstallString" '"$INSTDIR\desinstalar.exe" /S'
  WriteRegDWORD HKCU "${QUITAR}" "EstimatedSize" @KB@
  WriteRegDWORD HKCU "${QUITAR}" "NoModify" 1
  WriteRegDWORD HKCU "${QUITAR}" "NoRepair" 1
  System::Call 'shell32::SHChangeNotify(i 0x08000000, i 0, p 0, p 0)'
SectionEnd

Section "Uninstall"
  !insertmacro UNCERRADO "leviathan.exe"
  !insertmacro UNCERRADO "leviathan.com"
  !insertmacro UNCERRADO "leviathan-ia.exe"
  Delete "$INSTDIR\leviathan.exe"
  Delete "$INSTDIR\leviathan.com"
  Delete "$INSTDIR\leviathan-ia.exe"
  Delete "$INSTDIR\LEEME.txt"
  Delete "$INSTDIR\LICENCIAS.txt"
  Delete "$INSTDIR\desinstalar.exe"
  Delete "$INSTDIR\${MARCA}"
  ; Sin /r: si alguien guardó algo suyo en esta carpeta, se queda.
  RMDir "$INSTDIR"
  Delete "$SMPROGRAMS\Leviathan.lnk"
  DeleteRegKey HKCU "Software\Leviathan"
  DeleteRegKey HKCU "${CLASES}\Applications\leviathan.exe"
  !insertmacro SINVERBO ".exe"
  !insertmacro SINVERBO ".dll"
  DeleteRegKey HKCU "${QUITAR}"
  System::Call 'shell32::SHChangeNotify(i 0x08000000, i 0, p 0, p 0)'
  ; Lo del usuario solo se borra si contesta que sí; la respuesta por omisión, y la de /S, es que no.
  ${If} $LOCALAPPDATA != ""
  ${AndIf} ${FileExists} "$LOCALAPPDATA\leviathan\*.*"
    MessageBox MB_YESNO|MB_ICONQUESTION|MB_DEFBUTTON2 "$(DATOS)" /SD IDNO IDNO fin
    RMDir /r "$LOCALAPPDATA\leviathan"
  fin:
  ${EndIf}
SectionEnd
