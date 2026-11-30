# AGENTS.md

コーディングエージェント向けの作業規約。プロジェクトの概要と環境の詳細は `README.md` を参照。

## 目的と方針

- Lean 4 で機械検証された新しいアルゴリズム・計算量の成果から、近似やハードウェアの性質を使って実用的な変種を作れるかを検証する。
- **扱う外部成果は Lean で機械検証済みのものに限る**（主な情報源は Palomar）。未検証の主張を事実として扱わない。
- 「Lean で検証済み」が保証するのは、形式化された命題が証明されていることだけ。論文の主張や実用上の意味との対応は別に確認する。

## よく使うコマンド

```sh
nix develop                      # 開発環境（direnv を使うなら direnv allow）
cd lean && lake build            # Lean のビルド
cd lean && lake exe cache get    # Mathlib のビルド済みキャッシュの取得（ビルド前に必要）
survey/scripts/fetch.sh          # Palomar と whataifound のデータの再取得
survey/scripts/build_index.sh    # survey/data/index.md の再生成
nix develop -c gh run list       # CI の結果確認（gh は devShell の中でのみ使える）
```

## Lean の規約

- 全ファイルを `module` で始め、import は `public import` にする（Mathlib の推奨で、Palomar の登録条件でもある）。
- 宣言は `EfficientAlgorithm` 名前空間の下に置く。CI の公理監査はこの名前空間を対象にする。
- **`sorry`、`admit`、`native_decide`、独自の `axiom` は禁止。** CI（`.github/workflows/lean.yml`）は、`propext` / `Classical.choice` / `Quot.sound` 以外の公理に依存する宣言があると失敗する。
- 1行は100文字以内（Mathlib の linter）。Mathlib の著作権ヘッダー検査は `lakefile.toml` で無効にしてある。
- Lake のパッケージ名に `lean` は使えない（予約語）。パッケージ名は `EfficientAlgorithm`。

## 実装と計測の規約

- 実装言語は Rust。比較対象（ベースライン）は FLINT（FFI 経由）、Linux では OpenBLAS、macOS では Accelerate。
- **報告や論文に使う数値は macOS ネイティブ（aarch64-darwin）で測る。** NixOS VM では AMX（Accelerate）が使えず、仮想化による揺らぎも入るため、VM での計測値は「参考値」と明記する。
- 比較は素朴な実装ではなく、最先端の実用実装を相手に行う。
- 計測では、マシン、コンパイラの版、最適化フラグ、反復回数を記録する。ホスト名などの個人を特定しうる情報は記録しない（`uname -a` ではなく `uname -srm`）。
- 計測中は重い処理（Lean のビルドなど）を並行させない。

## 環境の制約と落とし穴

- 開発用の VM（aarch64-linux）はメモリ 7 GB、4 コア。Mathlib のフルビルドや大きな外部証明の再検証はしない。キャッシュの取得を前提にする。
- ツールは `flake.nix` の devShell で管理する。システムに直接インストールされている前提にしない。新しいツールが必要なら `flake.nix` に追加する。
- CI は GitHub Actions の標準ランナー（公開リポジトリ：4 vCPU、16 GB）。

## ディレクトリ

| パス | 内容 |
|---|---|
| `lean/` | Lean 4 + Mathlib のプロジェクト |
| `lean-sparsestack/` | 上流の SparseStack 証明に依存する別パッケージ（Lean v4.33 固定）。`Vendor/` は上流からの移植（MIT、出典をヘッダーに記載） |
| `research/` | 題材ごとの研究ノート。結論・根拠・計測の出典ファイルを書く |
| `crates/` | Rust の実装。CI（`.github/workflows/rust.yml`）で fmt、clippy（警告はエラー）、テスト |
| `bench/results/` | 計測結果。VM の結果はファイル名に `vm` を含め、参考値として扱う |
| `survey/catalog.md` | Lean 検証済み成果のカタログ。**手作業で評価している** |
| `survey/data/` | 取得データと自動生成の索引。**手で編集しない**（スクリプトで再生成する） |

## 文書とコードの言語

- 解説やカタログなどの文書は日本語。
- コード、コードコメント、Lean の docstring、コミットメッセージは英語。
