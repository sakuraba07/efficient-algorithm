//! Link LAPACK/BLAS: Accelerate on macOS, OpenBLAS (found with pkg-config) elsewhere.
use std::process::Command;

fn main() {
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("macos") {
        println!("cargo:rustc-link-lib=framework=Accelerate");
        return;
    }
    let out = Command::new("pkg-config")
        .args(["--libs-only-L", "openblas"])
        .output()
        .expect("pkg-config not found (run inside `nix develop`)");
    for tok in String::from_utf8_lossy(&out.stdout).split_whitespace() {
        if let Some(dir) = tok.strip_prefix("-L") {
            println!("cargo:rustc-link-search=native={dir}");
        }
    }
    println!("cargo:rustc-link-lib=openblas");
}
