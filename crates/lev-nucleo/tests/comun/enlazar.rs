//! Convierte en ejecutable un objeto ELF de 32 bits (byte de más peso primero) sin referencias externas, para los
//! procesadores que `lld` no enlaza. Se hace sobre el propio archivo: cada sección recibe su dirección.

pub fn enlazar(mut b: Vec<u8>) -> Vec<u8> {
    let u32_ = |b: &[u8], p: usize| u32::from_be_bytes(b[p..p + 4].try_into().unwrap());
    let u16_ = |b: &[u8], p: usize| u16::from_be_bytes(b[p..p + 2].try_into().unwrap());
    fn pon(b: &mut [u8], p: usize, v: u32) { b[p..p + 4].copy_from_slice(&v.to_be_bytes()) }
    fn mezcla(b: &mut [u8], p: usize, masc: u32, v: u32) {
        let w = u32::from_be_bytes(b[p..p + 4].try_into().unwrap());
        pon(b, p, w & !masc | v & masc);
    }
    assert!(b[..6] == *b"\x7fELF\x01\x02" && u16_(&b, 16) == 1, "se esperaba un objeto ELF de 32 bits");
    let (maquina, tabla, n) = (u16_(&b, 18), u32_(&b, 32) as usize, u16_(&b, 48) as usize);
    let sec = |i: usize, campo: usize| tabla + 40 * i + 4 * campo;
    // Tipo, marcas, dirección, posición, tamaño, enlace e información.
    let lee = |b: &[u8], i: usize| [1, 2, 3, 4, 5, 6, 7].map(|k| u32_(b, sec(i, k)));
    let (mut dir, mut segs) = (0x10000u32, vec![]);
    // Primero el código, después las constantes y al final lo que se escribe, con lo que empieza a cero justo detrás.
    for (permisos, vacio) in [(4, false), (0, false), (1, false), (1, true)] {
        if !vacio { dir = dir.next_multiple_of(0x1000) }
        for i in 1..n {
            let [tipo, marcas, _, pos, tam, ..] = lee(&b, i);
            if marcas & 2 == 0 || marcas & 5 != permisos || tam == 0 || (tipo == 8) != vacio { continue }
            pon(&mut b, sec(i, 3), dir);
            let en_archivo = if tipo == 8 { 0 } else { tam };
            segs.push([1, pos, dir, dir, en_archivo, tam, 4 | permisos >> 2 | (permisos & 1) << 1, 0x1000]);
            dir = (dir + tam).next_multiple_of(8);
        }
    }
    let simtab = (1..n).find(|i| lee(&b, *i)[0] == 2).expect("sin símbolos");
    let [_, _, _, spos, stam, ..] = lee(&b, simtab);
    for p in (spos as usize..(spos + stam) as usize).step_by(16).skip(1) {
        let s = u16_(&b, p + 14) as usize;
        assert!(s != 0, "símbolo externo");
        if s < n { let v = u32_(&b, p + 4) + lee(&b, s)[2]; pon(&mut b, p + 4, v) }
    }
    for i in 1..n {
        let [tipo, _, _, pos, tam, _, a] = lee(&b, i);
        if tipo != 4 { continue }
        let [_, marcas, base, dpos, ..] = lee(&b, a as usize);
        for r in (pos as usize..(pos + tam) as usize).step_by(12).filter(|_| marcas & 2 != 0) {
            let (en, info, mas) = (u32_(&b, r), u32_(&b, r + 4), u32_(&b, r + 8));
            let v = u32_(&b, spos as usize + 16 * (info >> 8) as usize + 4).wrapping_add(mas);
            let (p, lejos) = ((dpos + en) as usize, v.wrapping_sub(base + en));
            match (if maquina == 18 { 2 } else { maquina }, info & 255) {
                (2, 3 | 23) | (4, 1) => pon(&mut b, p, v),
                (2, 7) => mezcla(&mut b, p, 0x3fff_ffff, lejos >> 2),
                (2, 8) => mezcla(&mut b, p, 0x3f_ffff, ((lejos as i32) >> 2) as u32),
                (2, 9) => mezcla(&mut b, p, 0x3f_ffff, v >> 10),
                (2, 12) => mezcla(&mut b, p, 0x3ff, v),
                (4, 4) => pon(&mut b, p, lejos),
                (4, 5) => { assert!(i16::try_from(lejos as i32).is_ok()); b[p..p + 2].copy_from_slice(&(lejos as u16).to_be_bytes()) }
                (m, t) => panic!("reubicación {t} de la máquina {m}"),
            }
        }
        // Ya aplicadas: que nadie las vuelva a leer.
        pon(&mut b, sec(i, 1), 0);
    }
    let inicio = (spos as usize..(spos + stam) as usize).step_by(16).find(|p| {
        let nombres = lee(&b, lee(&b, simtab)[5] as usize)[3] as usize;
        b[nombres + u32_(&b, *p) as usize..].starts_with(b"_start\0")
    }).map(|p| u32_(&b, p + 4)).expect("falta _start");
    b.resize(b.len().next_multiple_of(4), 0);
    let cabeceras = b.len() as u32;
    pon(&mut b, 16, 0x0002_0000 | u32::from(maquina));
    pon(&mut b, 24, inicio);
    pon(&mut b, 28, cabeceras);
    pon(&mut b, 40, 52 << 16 | 32);
    let cuantas = segs.len() as u16;
    b[44..46].copy_from_slice(&cuantas.to_be_bytes());
    b.extend(segs.into_iter().flatten().flat_map(u32::to_be_bytes));
    b
}
