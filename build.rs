fn main() {
    // Unicorn usa operaciones atómicas de 16 bytes, que GCC resuelve en libatomic.
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux") {
        println!("cargo:rustc-link-arg=-Wl,--no-as-needed");
        println!("cargo:rustc-link-arg=-latomic");
    }
    println!("cargo:rerun-if-changed=build.rs");
}
