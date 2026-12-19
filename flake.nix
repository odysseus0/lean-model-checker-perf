{
  description = "lean-perf-bench: what makes Lean programs fast or slow";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/d9479961b0aad699cf4ab2f6b5b4d8751dabeaea";

  outputs =
    { self, nixpkgs }:
    let
      forAll = nixpkgs.lib.genAttrs [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
      ];
      releasedElan = pkgs: pkgs.elan.overrideAttrs { patches = [ ]; };
      tools = pkgs: toolsWith pkgs (releasedElan pkgs);
      imageTools = pkgs: toolsWith pkgs pkgs.elan;
      toolsWith =
        pkgs: elan:
        [
          pkgs.python314
          pkgs.uv
          elan
          pkgs.rustup
          pkgs.clang
          pkgs.git
        ]
        ++ pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [
          pkgs.perf
          pkgs.systemd
        ];
      env =
        pkgs:
        {
          UV_PYTHON = pkgs.python314.interpreter;
          UV_PYTHON_DOWNLOADS = "never";
          UV_PYTHON_PREFERENCE = "only-system";
          CC = "clang";
        }
        // pkgs.lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux {
          LD_LIBRARY_PATH = pkgs.lib.makeLibraryPath [
            pkgs.stdenv.cc.cc.lib
            pkgs.zlib
          ];
        };
    in
    {
      devShells = forAll (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
        in
        {
          default = pkgs.mkShell {
            packages = tools pkgs;
            env = env pkgs;
            shellHook = "unset PYTHONPATH";
          };
        }
      );

      packages = forAll (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          bench = pkgs.writeShellApplication {
            name = "bench";
            runtimeInputs = tools pkgs;
            runtimeEnv = env pkgs;
            text = ''
              unset PYTHONPATH
              uv sync --locked --quiet
              exec uv run --locked lean-perf-bench "$@"
            '';
          };
        in
        {
          inherit bench;
          default = bench;
        }
        // nixpkgs.lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux {
          image = pkgs.dockerTools.buildLayeredImage {
            name = "lean-perf-bench";
            tag = "latest";
            contents = (imageTools pkgs) ++ [
              bench
              pkgs.bashInteractive
              pkgs.coreutils
              pkgs.cacert
            ];
            config = {
              Cmd = [ "bash" ];
              WorkingDir = "/artifact";
              Env = [ "SSL_CERT_FILE=${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt" ];
            };
          };
        }
      );

      apps = forAll (system: {
        bench = {
          type = "app";
          program = "${self.packages.${system}.bench}/bin/bench";
        };
        default = self.apps.${system}.bench;
      });
    };
}
