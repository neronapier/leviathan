//! Uso: luna <5.1…5.5> corre <archivo> | vuelca <archivo> <salida> [s]
use luna_core::{version::LuaVersion::*, vm::Vm};
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let v = match &a[0][..] { "5.1" => Lua51, "5.2" => Lua52, "5.3" => Lua53, "5.4" => Lua54, _ => Lua55 };
    let mut vm = Vm::new(v);
    let p = if a[1] == "corre" { format!("assert(loadfile({:?}))()", a[2]) } else {
        format!("local f = assert(loadfile({:?})) local o = io.open({:?}, 'wb') o:write(string.dump(f, {})) o:close()", a[2], a[3], a.get(4).is_some())
    };
    if let Err(e) = vm.eval(&p) {
        eprintln!("{}", vm.error_text(&e));
        std::process::exit(1);
    }
}
