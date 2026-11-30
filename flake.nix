{
  description = "Practical variants of Lean-verified algorithms: Lean 4 proofs + Rust implementations + benchmarks";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs =
    { self, nixpkgs }:
    let
      # aarch64-linux: NixOS VM on the M1 Pro (development, Lean)
      # aarch64-darwin: macOS native (benchmarks of record; Accelerate/AMX available)
      systems = [
        "aarch64-linux"
        "aarch64-darwin"
        "x86_64-linux"
      ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
    in
    {
      devShells = forAllSystems (
        pkgs:
        let
          inherit (pkgs) lib stdenv;
          python = pkgs.python3.withPackages (
            ps: with ps; [
              numpy
              scipy
              pandas
              matplotlib
            ]
          );
        in
        {
          default = pkgs.mkShell {
            packages =
              with pkgs;
              [
                # Lean 4: elan follows lean/lean-toolchain; Mathlib via `lake exe cache get`
                elan

                # Rust (pinned through flake.lock)
                rustc
                cargo
                clippy
                rustfmt
                rust-analyzer

                # Baselines callable from Rust (FFI via bindgen)
                flint
                gmp
                pkg-config
                llvmPackages.libclang

                # Measurement & analysis
                hyperfine
                python
                ruff
                jq

                # Repository / CI
                gh
              ]
              ++ lib.optionals stdenv.hostPlatform.isLinux [
                openblas
                perf
              ];
            # Accelerate on darwin comes from the default Apple SDK in stdenv.

            env = {
              LIBCLANG_PATH = "${pkgs.llvmPackages.libclang.lib}/lib";
              RUST_SRC_PATH = "${pkgs.rustPlatform.rustLibSrc}";
            };

            shellHook = ''
              echo "efficient-algorithm devshell (${stdenv.hostPlatform.system})"
              echo "  rustc $(rustc --version | cut -d' ' -f2), flint ${pkgs.flint.version}, python ${python.pythonVersion}"
            '';
          };
        }
      );

      formatter = forAllSystems (pkgs: pkgs.nixfmt);
    };
}
