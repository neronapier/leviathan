| Las funciones con reales de `propio.c` para la coma flotante del 68881, escritas a mano: LLVM no genera código para ella.
| Los argumentos van en la pila y el resultado en fp0. Las instrucciones de coma flotante van como palabras.
| Los objetos `propio-*.o` salen de `propio.c` sin esas funciones, con clang (`-emit-llvm`), y de este archivo, como
| `module asm`, con la LLVM de rustc, que sí genera código de m68k. `longitud` y `marco` también están aquí porque LLVM las
| compila mal: mueve el puntero entre la comparación y el salto, y en m68k mover cambia las marcas; y sin optimizar pierde
| el índice de `v[i]`.
| El resto de una división va como `a-a/b*b`: con `%` y sin optimizar llama a una función de libgcc.
    .globl mezclaf
    .type mezclaf,@function
mezclaf:
    moveq #3, %d1
    cmp.l (12,%sp), %d1
    blt .Lmezclaf
    .short 0xf22f,0x4400,4       | fmove.s 4(sp),fp0
    .short 0xf22f,0x4428,8       | fsub.s 8(sp),fp0
    .short 0xf227,0x6400         | fmove.s fp0,-(sp)
    .short 0xf21f,0x4400         | fmove.s (sp)+,fp0
    rts
.Lmezclaf:
    .short 0xf22f,0x4400,4
    .short 0xf22f,0x4423,8       | fmul.s 8(sp),fp0
    .short 0xf227,0x6400
    .short 0xf21f,0x4400
    rts
    .size mezclaf,.-mezclaf
    .globl fbucle
    .type fbucle,@function
fbucle:
    move.l (4,%sp), %a0
    move.l (8,%sp), %d1
    .short 0xf200,0x5c0f         | fmovecr #0,fp0
    cmpi.l #0, %d1
    ble .Lfin
.Lotro:
    .short 0xf218,0x4422         | fadd.s (a0)+,fp0
    .short 0xf227,0x6400
    .short 0xf21f,0x4400
    .short 0x5381               | subq.l #1,d1
    bne .Lotro
.Lfin:
    rts
    .size fbucle,.-fbucle
    .globl real
    .type real,@function
real:
    .short 0xf22f,0x4000,16      | fmove.l 16(sp),fp0
    .short 0xf22f,0x4423,12      | fmul.s 12(sp),fp0
    .short 0xf22f,0x5422,4       | fadd.d 4(sp),fp0
    .short 0xf227,0x7400         | fmove.d fp0,-(sp)
    .short 0xf21f,0x5400         | fmove.d (sp)+,fp0
    rts
    .size real,.-real
    .globl cmpf
    .type cmpf,@function
cmpf:
    .short 0xf22f,0x4400,4
    .short 0xf22f,0x4438,8       | fcmp.s 8(sp),fp0
    .short 0xf294,6              | fbolt .+6
    moveq #0, %d0
    rts
    moveq #1, %d0
    rts
    .size cmpf,.-cmpf
    .globl muchosf
    .type muchosf,@function
muchosf:
    .short 0xf227,0xe004         | fmovem.x fp2,-(sp)
    .short 0xf22f,0x5400,16      | fmove.d a,fp0
    .short 0xf22f,0x5423,24      | fmul.d b,fp0
    .short 0xf22f,0x5480,32      | fmove.d c,fp1
    .short 0xf22f,0x54a3,40      | fmul.d d,fp1
    .short 0xf200,0x0422         | fadd.x fp1,fp0
    .short 0xf22f,0x5480,48
    .short 0xf22f,0x54a3,56
    .short 0xf200,0x0422
    .short 0xf22f,0x5500,64      | fmove.d g,fp2
    .short 0xf22f,0x5523,72      | fmul.d h,fp2
    .short 0xf200,0x0822         | fadd.x fp2,fp0
    .short 0xf22f,0x5480,80
    .short 0xf22f,0x44a3,88      | fmul.s j,fp1
    .short 0xf200,0x0422
    .short 0xf21f,0xd020         | fmovem.x (sp)+,fp2
    rts
    .size muchosf,.-muchosf
    .globl longitud
    .type longitud,@function
longitud:
    move.l (4,%sp), %a0
.Lsigue:
    .short 0x4a18               | tst.b (a0)+
    bne .Lsigue
    move.l %a0, %d0
    sub.l (4,%sp), %d0
    .short 0x5380               | subq.l #1,d0
    rts
    .size longitud,.-longitud
    .globl marco
    .type marco,@function
marco:
    .short 0x4e56,0xffd8        | link a6,#-40
    moveq #0, %d0
    moveq #0, %d1
.Llena:
    .short 0x2d81,0x0cd8        | move.l d1,(-40,a6,d0.l*4)
    .short 0xd2ae,8             | add.l 8(a6),d1
    .short 0x5280               | addq.l #1,d0
    .short 0x0c80,0,10          | cmpi.l #10,d0
    bne .Llena
    moveq #0, %d0
    moveq #0, %d1
    .short 0x41ee,0xffd8        | lea -40(a6),a0
.Lsuma:
    .short 0xd098               | add.l (a0)+,d0
    .short 0x5281               | addq.l #1,d1
    .short 0x0c81,0,10          | cmpi.l #10,d1
    bne .Lsuma
    .short 0x4e5e               | unlk a6
    rts
    .size marco,.-marco
