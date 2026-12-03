# efficient-algorithm

漸近的には優れているが実用にならない「銀河アルゴリズム」を、多コア・SIMD・キャッシュなどのハードウェアの性質や
誤差の許容を使って、**実用的な変種**に落とし込めるかを検証するプロジェクト。

対象は、Lean 4 で機械検証済みか、査読済みの成果のうち、一般の研究活動や社会で広く使われる計算に役立つもの。
「実用的」かどうかは、最先端の実用実装との実測で判定する。

## 構成

```
flake.nix / flake.lock   開発環境（aarch64-linux / aarch64-darwin / x86_64-linux）
lean/                    Lean 4 + Mathlib（パッケージ名 EfficientAlgorithm。版は lean-toolchain と lake-manifest.json で固定）
lean-sparsestack/        SparseStack の問題ごとの証明つきパラメータ（上流の証明に合わせて Lean v4.33）
survey/                  Lean 検証済み成果のカタログ（survey/catalog.md）。査読済みの候補の評価は research/05
research/                題材ごとの研究ノート（結論と根拠）
analysis/                解析スクリプト（Python）
crates/                  Rust の実装（crates/sketchls：スケッチ前処理つき最小二乗法、crates/sparsemul：疎多項式乗算）
bench/                   計測スクリプトと結果（正式な数値は macOS ネイティブ）
```

## これまでの結果

| 題材 | 結論 | ノート |
|---|---|---|
| 01. ⟨9,10,11⟩ を 640 回の乗算で | 実用にならない（加算を 1/6 にしても Strassen–Winograd に負ける） | `research/01-fmm-9x10x11.md` |
| 02. SparseStack の定数 | **実用域に到達**：問題ごとの証明つきパラメータで、悪条件の最小二乗法を `dgels` より 2.6〜2.9 倍速く、擬似乱数を含めた保証つきで解く（M1 Pro） | `research/02-sparsestack-certificates.md` |
| 03. 再乱択化 Walsh SRHT | 実用にならない（不等式そのものの定数が大きい） | `research/03-srht-certificates.md` |
| 04. 出力サイズに依存する疎多項式乗算 | **実用域に到達**：衝突の多い多変数の積で、FLINT の疎多項式乗算より 1 スレッドで 2.5〜27 倍、6 スレッドで 2.2〜18 倍速い（M1 Pro、法が NTT 素数の場合。任意の語長の法でも 1.7〜14 倍）。整数係数（FLINT の `fmpz_mpoly_mul` が相手）でも 1 スレッドで 1.8〜19 倍。衝突の少ない積では古典的な方法に自動で切り替え、ほとんどの入力で FLINT と同等以上。多コアでの効きは FLINT に及ばない。正しさの核（巡回畳み込み、指数の復元、検算の誤り確率）は Lean で証明済み | `research/04-sparse-polynomial-multiplication.md` |
| 05. 題材の選別（2026-12） | AI が証明した漸近的な成果、ソートの壁を破る最短経路、モジュラ合成は見送り | `research/05-screening-2026-12.md` |
| 06. 出力が疎な行列積（圧縮行列積） | **見送り**：打ち消しがない限り、圧縮して計算する方法の演算回数は通常の方法を下回らない。実際の行列 16 個では 576 倍〜130 万倍多い | `research/06-output-sensitive-sparse-matrix-product.md` |
| 07. 実用性の障壁（定数つきコストモデルの検証） | 題材 04 の実測で、自分の方式は定数 1 つで 16% 以内に当たるが、FLINT のヒープ法は 3.6 倍外れる入力がある。相手をモデルにせず、「族の演算回数の下界 × 単価の下限」と相手の実測を比べる形に改めた | `research/07-barrier-model-test.md` |
| 08. 内側の次元が小さい行列積 | **見送り**：07 の 5 段の判定を実装の前に当てた。既知のスキーム（Hopcroft–Kerr の繰り返しが最良）の損益分岐は k ≈ 128〜512 で、k ≤ √n がメモリに入る範囲はその手前にある（VM、参考値）。内側を 4 つ以上に分ける既知のスキームは、2 つに分けるものの繰り返しに支配される | `research/08-rectangular-small-inner-dimension.md` |

## 環境

```sh
direnv allow        # 以後はディレクトリに入るだけで有効になる（.envrc: use flake）
# または
nix develop
```

| 用途 | 内容 |
|---|---|
| Lean | `elan`（ツールチェーンは `lean/lean-toolchain` に従う）。Mathlib は `lake exe cache get` でビルド済みキャッシュを取得 |
| 実装 | Rust（rustc, cargo, clippy, rustfmt, rust-analyzer）。版は `flake.lock` で固定 |
| ベースライン | FLINT（mod p 行列乗算など、FFI 経由）。Linux では OpenBLAS、macOS では Accelerate |
| 計測・解析 | hyperfine、perf（Linux のみ）、Python（numpy, scipy, pandas, matplotlib）、ruff、jq |
| リポジトリ | gh（GitHub CLI。CI の確認など） |

### 計測についての方針

- **開発と Lean の作業**は NixOS VM（aarch64-linux）で行う。
- **論文などに載せる計測**は **macOS ネイティブ**（`nix develop`、aarch64-darwin）で行う。
  VM では AMX（Accelerate）が使えず、仮想化による揺らぎも入るため。
- VM のメモリは 7GB なので、Mathlib のフルビルドや大きな外部証明の再検証はできない。キャッシュの取得を前提にする。

### Lean

```sh
cd lean
lake exe cache get   # Mathlib のビルド済みキャッシュを取得
lake build
```

### Rust から FLINT を使う

devShell は `pkg-config` と `LIBCLANG_PATH` を設定済みなので、`build.rs` で
`pkg-config` クレートを使って `flint` をリンクできる。バインディングを自動生成するなら `bindgen` も使える。

## 計算資源の使い分け（Lean）

| 場面 | 実行場所 |
|---|---|
| 日々の証明開発 | VM、または **macOS ネイティブ**（メモリを VM の 7 GB に縛られない。`cd lean && lake exe cache get` で準備） |
| 回帰チェック | **GitHub Actions**（`.github/workflows/lean.yml`）。`lean/` を変更して push すると、`lake build` と公理の監査が走る |
| 16 GB を超える重い検証 | 必要になった時点で larger runner やクラウドの大メモリ VM を検討する |

公理の監査では、`EfficientAlgorithm` 名前空間の宣言が `propext` / `Classical.choice` / `Quot.sound` 以外の公理に
依存していると CI が失敗する（`sorry`、`native_decide`、独自の公理を検出する）。

`flake.nix` を変更したときは `.github/workflows/nix.yml` が全システム向けの評価（`nix flake check --all-systems`）を行う。

## ライセンス

MIT（`LICENSE` を参照）。`survey/data/` の取得データは各提供元のライセンスに従う（Palomar: CC0、whataifound.org: CC BY 4.0）。
