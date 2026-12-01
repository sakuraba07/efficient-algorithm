# Lean で検証済みのアルゴリズム・計算量成果カタログ

作成日: 2026-11-30（データ取得: `data/FETCHED_AT`）

## 目的

AI の関与で次々に出ている新しいアルゴリズムや計算量の成果のうち、**Lean 4 で機械的に検証されたもの**を集め、
「近似やハードウェアの性質を使えば実用化できる余地があるか」を見積もるための地図にする。

## 収録基準

1. **Lean 4 で機械検証済みであること**（必須）
   - 主な情報源は [Palomar](https://palomar-registry.org/)。固定したコミットで、宣言された公理のもと、記録された命題を Lean カーネルが検査済みのものだけが登録される。
   - Palomar に未登録でも、組織が Lean の形式化と Comparator の設定を公開しているものは §F に分けて載せる（検証の主体は公開元）。
2. 分野は、計算量（MSC 68Q）、アルゴリズム（68W）、数値解析（65）、計算機科学の離散数学（68R）。
3. AI の関与は必須にしない。ただし分かる範囲で記録する（Palomar の概要、[whataifound.org](https://whataifound.org/) の autonomy 等級）。

> **対象の拡大（2026-12-01）**: プロジェクトの題材は「Lean 4 で検証済み、または査読済み」の成果に広げた。
> このカタログは引き続き **Lean で検証済みの成果**の一覧とし、査読済みの候補の評価は
> `research/05-screening-2026-12.md` にまとめる。

> **注意**: Lean で検証されていても、保証されるのは「形式化された命題が証明されている」ことだけ。
> その命題が論文の主張や実用上の意味と一致するかは別問題で、個別に確認が要る。

## 評価の軸

| 軸 | 意味 |
|---|---|
| 改善の種類 | `有限` 有限サイズの構成・下限 / `定数` 定数の改善 / `多項式` 多項式の指数の改善 / `log` log 因子の改善 / `下限` 下限・困難性 / `基盤` 既知の結果の形式化 |
| 計算モデル | 双線形計算量、算術回路、word-RAM、I/O（pebble game）、浮動小数点など |
| 実用性 | ★★★ そのまま実装・計測できる / ★★ 技法の転用や定数次第 / ★ 理論のみ（銀河的） / — アルゴリズムではない |
| AI | 公開元が AI の関与を明記しているか（whataifound の等級があれば併記） |

---

## A. 有限サイズの構成と下限（実用に最も近い）

最初から有限で具体的なので、銀河的になりようがない。下限があれば「これ以上は削れない」ことも分かる。

| 成果 | 種類 | 実用性 | AI | 出典 |
|---|---|---|---|---|
| ⟨9,10,11⟩ 行列乗算を **640 回**の乗算で（従来の Lille カタログ最良は 644）。標数0の任意の体で成立 | 有限 | ★★★ | 記載なし（Quantavane 社） | [PALOMAR-2026-11-14-000005](https://palomar-registry.org/entry?id=PALOMAR-2026-11-14-000005&version=1) |
| ⟨9,11,11⟩ 行列乗算を **708 回**の乗算で | 有限 | ★★★ | 記載なし（同上） | [PALOMAR-2026-11-14-000006](https://palomar-registry.org/entry?id=PALOMAR-2026-11-14-000006&version=1) |
| ⟨4,2,4⟩ のテンソルランクは**ちょうど 26**（任意の体） | 有限・下限 | ★★ | AI モデルが実施、人間の査読なし | [PALOMAR-2026-11-26-000064](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000064&version=1) |
| ⟨3,2,7⟩ のテンソルランクは**ちょうど 35**（任意の体） | 有限・下限 | ★★ | 同上 | [PALOMAR-2026-11-29-000120](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000120&version=1) |
| ⟨3,2,5k+2⟩ のランクは 24k+11 以上（任意の体） | 下限 | ★★ | 同上 | [PALOMAR-2026-11-30-000043](https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000043&version=1) |
| 3×3 行列乗算の双線形計算量は 21 以上（任意の体） | 下限 | ★★ | 記載なし | [PALOMAR-2026-10-13-000009](https://palomar-registry.org/entry?id=PALOMAR-2026-10-13-000009&version=1) |
| GF(2) 上の多項式乗算に必要な AND ゲート数：0〜4 項でそれぞれ **0, 1, 3, 6, 9**（XOR は無料、非線形な配線の再利用を許す） | 有限・下限 | ★★★ | ai-assisted（whataifound） | [PALOMAR-2026-09-21-000005](https://palomar-registry.org/entry?id=PALOMAR-2026-09-21-000005&version=1)、[arXiv 2608.30238](https://arxiv.org/abs/2608.30238) |
| 3 ビット整数の積の下位 3 ビット（mod 8）を AND ゲート 6 個で | 有限 | ★★ | 記載なし | [PALOMAR-2026-11-09-000020](https://palomar-registry.org/entry?id=PALOMAR-2026-11-09-000020&version=1) |

**見立て**
- 行列乗算の構成は、少ない乗算回数で**加算回数・係数の大きさ・メモリアクセス**を無視している。実機での速さはこれら次第なので、「乗算回数以外のコストを含めて選び直す・探し直す」余地がある。
- 整数や mod p など**厳密演算**で使えば、Strassen 系の弱点である数値不安定性を避けられる。
- GF(2) の乗算ゲート数は、**ビットスライス実装の暗号**（GHASH などの繰り上がりなし乗算や S-box）や**秘密計算・ゼロ知識証明（AND ゲートが高コスト）**に直結する。

## B. ハードウェアを意識した計算量（I/O モデル）

| 成果 | 種類 | 実用性 | AI | 出典 |
|---|---|---|---|---|
| Hong–Kung の red-blue pebble game：分割補題、**FFT と行列乗算の I/O 下限**（定数を明示。原論文の不備も修正） | 下限 | ★★（基準として） | 記載なし | [PALOMAR-2026-09-30-000014](https://palomar-registry.org/entry?id=PALOMAR-2026-09-30-000014&version=1) |
| 非因果的な eikonal スキームの adaptive narrow band 法の計算量（準線形） | 多項式 | ★★ | 記載なし | [PALOMAR-2026-11-13-000011](https://palomar-registry.org/entry?id=PALOMAR-2026-11-13-000011&version=1) |

**見立て**: キャッシュの容量 S に対する通信量の下限なので、「実装が理論上の最適にどこまで近いか」を測る物差しになる。
M1 のキャッシュ階層でのブロッキング設計を、Lean の下限と並べて評価する研究の土台になりうる。

## C. 近似・乱択の数値線形代数と数値計算

| 成果 | 種類 | 実用性 | AI | 出典 |
|---|---|---|---|---|
| 再乱択化 SRHT による部分空間埋め込み（幅 k ≤ C r/ε²） | 定数 | ★★ | 記載なし | [PALOMAR-2026-09-07-000001](https://palomar-registry.org/entry?id=PALOMAR-2026-09-07-000001&version=1) |
| 2回の乱択による Walsh 型サブサンプル Hadamard 埋め込み（**定数を明示**：M ≤ [8192(1+432/δ)+1] d/ε²） | 定数 | ★★ | 記載なし | [PALOMAR-2026-09-09-000003](https://palomar-registry.org/entry?id=PALOMAR-2026-09-09-000003&version=1) |
| SparseStack の定数の改善（s < 26.35 q/ε、m < 176.9 (d+q)/ε²） | 定数 | ★★★ | 記載なし | [PALOMAR-2026-09-20-000005](https://palomar-registry.org/entry?id=PALOMAR-2026-09-20-000005&version=1) |
| Nelson–Nguyen 規模の疎な部分空間埋め込み（3種） | 定数 | ★★ | 記載なし | [PALOMAR-2026-08-23-000004](https://palomar-registry.org/entry?id=PALOMAR-2026-08-23-000004&version=1) |
| Batson–Spielman–Srivastava のスパース化定理 | 基盤 | ★★ | 記載なし | [PALOMAR-2026-10-14-000002](https://palomar-registry.org/entry?id=PALOMAR-2026-10-14-000002&version=1) |
| **対数精度**の浮動小数点で複素 Schur 分解を **O(n³ log² n)** で（乱択、失敗確率を明示） | 多項式 | ★★ | 記載なし | [PALOMAR-2026-11-23-000003](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000003&version=1) |
| 数値線形代数の20問題の解決（乱択ピボット Cholesky や LU の損失 2^r・4^r が鋭いことなど） | 下限・定数 | ★★ | 記載なし | [PALOMAR-2026-11-21-000005](https://palomar-registry.org/entry?id=PALOMAR-2026-11-21-000005&version=1) |
| 再始動つき Minimal Polynomial Extrapolation（非線形不動点反復の加速）の確率的収束 | 定数 | ★★ | 記載なし | [PALOMAR-2026-08-20-000009](https://palomar-registry.org/entry?id=PALOMAR-2026-08-20-000009&version=1) |
| Kung–Traub 予想（記憶なしの求根法の収束次数の上限は 2^(n−1)） | 下限 | ★（最適性の確認） | 記載なし | [PALOMAR-2026-09-20-000006](https://palomar-registry.org/entry?id=PALOMAR-2026-09-20-000006&version=1) |
| 3ブロック ADMM が収束しない反例 | 反例 | — | 記載なし | [PALOMAR-2026-11-30-000022](https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000022&version=1) |
| OneTwo Sobol' 表（65,536 点）の4次元射影の品質を厳密に確定 | 有限 | ★★★ | 記載なし | [PALOMAR-2026-09-05-000004](https://palomar-registry.org/entry?id=PALOMAR-2026-09-05-000004&version=1) |

**見立て**: 定数が明示されているので、「理論保証つきの最小のスケッチサイズ」を実装し、経験的に必要なサイズとの差を測れる。
低精度演算（FP16 や bfloat16）と組み合わせたとき保証がどう崩れるかは未開拓で、近似とハードウェアを結ぶテーマの候補になる。
Schur 分解の結果は精度のビット数を計算量に入れているので、混合精度の理論の足場になる。

## D. 漸近的な改善（銀河的になりやすい）

| 成果 | 種類 | 実用性 | AI | 出典 |
|---|---|---|---|---|
| ω ≤ 9/4（OpenAI の証明を全ての体、全ての環へ拡張したもの） | 多項式 | ★ | 元の証明は ai-led | [PALOMAR-2026-10-08-000005](https://palomar-registry.org/entry?id=PALOMAR-2026-10-08-000005&version=1)、[PALOMAR-2026-10-11-000007](https://palomar-registry.org/entry?id=PALOMAR-2026-10-11-000007&version=1) |
| ω < 2.3710449（laser method の再帰レベル間での抽出の共有） | 多項式 | ★ | ai-led | [PALOMAR-2026-10-07-000007](https://palomar-registry.org/entry?id=PALOMAR-2026-10-07-000007&version=1) |
| 3SUM と APSP の指数の改善（Alman–Vassilevska Williams の改良） | 多項式 | ★ | Claude Fable 5 が全て記述 | [PALOMAR-2026-10-08-000003](https://palomar-registry.org/entry?id=PALOMAR-2026-10-08-000003&version=1) |
| 決定的なほぼ線形時間 m^(1+o(1)) の最小費用流 | 多項式 | ★ | 記載なし | [PALOMAR-2026-11-26-000009](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000009&version=1) |
| 決定的な素因数分解（最小素因数）を N^(o(1)) 時間で | 多項式 | ★ | 要確認 | [PALOMAR-2026-10-28-000015](https://palomar-registry.org/entry?id=PALOMAR-2026-10-28-000015&version=1) |
| 剰余演算だけで gcd を (3+o(1)) log a / log log a 回で求める（Euclid は約 1.44 log₂ a 回） | log | ★ | 記載なし | [PALOMAR-2026-10-23-000012](https://palomar-registry.org/entry?id=PALOMAR-2026-10-23-000012&version=1) |
| グラフ同型の準多項式時間アルゴリズム（Babai）を単一テープ TM で | 基盤 | ★ | 記載なし | [PALOMAR-2026-10-29-000015](https://palomar-registry.org/entry?id=PALOMAR-2026-10-29-000015&version=1) |

**追記（2026-12-01）**: 形式化された命題を読み直した結果、この節の成果には実装できる有限の構成がない
（定数が存在量化されている、または計算モデルが実機のコストと対応しない）。詳細は `research/05-screening-2026-12.md`。
gcd の結果は「導出の長さ」の上界で、対を見つけるコストを数えないモデルなので、高速な gcd にはならない。

**見立て**: そのまま実装する意味は薄い。ただし gcd の結果は「剰余演算を何回呼ぶか」というモデルでの改善なので、
多倍長 gcd での実際のコストに意味があるかは検討の余地がある（おそらく ★ のまま）。

## E. 研究の基盤として使える形式化（既知の結果）

自分たちで Lean による証明を書くときに再利用できる、**コストモデルつきの形式化**。

| 内容 | 再利用できる点 | 出典 |
|---|---|---|
| Strassen 法、O(M(n)) での逆行列、高速行列乗算による nested dissection | **演算ごとにコストを課す writer モナド**による算術コストモデル | [PALOMAR-2026-11-21-000018](https://palomar-registry.org/entry?id=PALOMAR-2026-11-21-000018&version=1) |
| 平面分離定理と nested dissection（word-RAM 上の線形時間プログラム） | 明示的な word-RAM のモデル | [PALOMAR-2026-11-21-000007](https://palomar-registry.org/entry?id=PALOMAR-2026-11-21-000007&version=1) |
| Mucha–Sankowski による完全マッチング・最大マッチング（word-RAM） | 乱択アルゴリズムの word-RAM での扱い | [PALOMAR-2026-11-22-000024](https://palomar-registry.org/entry?id=PALOMAR-2026-11-22-000024&version=1) |
| Chazelle の線形時間多角形三角形分割 | 実数 RAM のプログラムと停止ステップ数の証明 | [PALOMAR-2026-10-05-000003](https://palomar-registry.org/entry?id=PALOMAR-2026-10-05-000003&version=1) |
| ソーティングネットワークの大きさの Van Voorhis 漸化式 | 比較器ネットワークのモデル | [PALOMAR-2026-11-28-000100](https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000100&version=1) |
| 左シフト型 binary GCD（Shallit–Sorenson）の解析 | ビット演算アルゴリズムの正しさと最悪入力 | [PALOMAR-2026-10-22-000018](https://palomar-registry.org/entry?id=PALOMAR-2026-10-22-000018&version=1) |

## F. Lean の形式化つきだが Palomar 未登録（組織による公開）

検証の主体は公開元。Palomar での独立した再検査はまだない。

> **この表は古い（2026-12-01）**: openai/math は 2026-11-24 に更新され、#107 は「すべての体で ω = 9/4」、
> #109 と #130 は指数 1/2 + o(1) に改められている。下の表は更新前の内容のまま。

| 成果 | 種類 | 実用性 | 公開元 |
|---|---|---|---|
| 厳密 DFT を O(n (log n)^(1−δ)) で、δ = 10⁻¹³ | log | ★ | [openai/math #130](https://github.com/openai/math/blob/main/lean/docs/130.md) |
| 有限フーリエ変換の線形回路の大きさは N (log N)^(1/2+o(1))（同じオーダーの下限も証明）。[第三者が M1 Max でビルドを確認](https://lilting.ch/en/articles/finite-fourier-transform-logarithmic-exponent-openai) | log・下限 | ★（係数の大きさに制限がないモデル） | [openai/math #379](https://github.com/openai/math)（2026-11-24 追加） |
| 整数乗算を O(n (log n)^(1−κ)) で、κ = 2⁻¹⁸²（多テープ TM） | log | ★ | [openai/math #109](https://github.com/openai/math/blob/main/lean/docs/109.md) |
| ω ≤ 9/4（複素数体上） | 多項式 | ★ | [openai/math #107](https://github.com/openai/math/blob/main/lean/docs/107.md) |
| 強多項式時間の線形計画法（Smale の第9問題） | 多項式 | 要調査 | [openai/math #380](https://github.com/openai/math)（Lean は「一部の結果」、範囲は要確認） |
| ETH の否定（k-CNF の数え上げを 2^(n/(log n)^(1/2+o(1))) で） | 指数 | ★ | [openai/math #378](https://github.com/openai/math/blob/main/lean/docs/378.md)、[anthropics/formal-math/eth](https://github.com/anthropics/formal-math/tree/main/eth)（ai-led） |

---

## 深掘りの状況

| 候補 | 状況 |
|---|---|
| A: 中サイズの行列乗算の構成（⟨9,10,11⟩ など） | 済：実用にならない（`research/01-fmm-9x10x11.md`） |
| C: 定数を明示したスケッチ（SparseStack・SRHT） | 済：SparseStack は実用域に到達、SRHT は実用にならない（`research/02`、`research/03`） |
| A: GF(2) 乗算の AND ゲート数 | 未着手。4 項までの最適値（9 ゲート）は Karatsuba 型で達成済みなので、新しい実装上の利得は小さい見込み |
| B: I/O 下限 | 未着手。実装の評価の物差しとして使う |
| D・F: 漸近的な改善 | 済：実装できる構成がない（`research/05-screening-2026-12.md`） |
| （査読済み）出力サイズに依存する疎多項式乗算 | **実用域に到達**（`research/04-sparse-polynomial-multiplication.md`） |

## 更新方法

```sh
survey/scripts/fetch.sh        # Palomar と whataifound からデータを再取得
survey/scripts/build_index.sh  # data/index.md（全件の索引）を再生成
```

このカタログ本体（`catalog.md`）は手作業で評価している。新しい登録は `data/index.md` の差分から拾う。

## 他の情報源

- [whataifound.org](https://whataifound.org/)：組織を横断した AI 成果の登録所（検証の等級と autonomy の等級）
- [ProofAtlas](https://www.proofatlas.ai/)、[vibemathed](https://vibemathed.com/)、[MathDB](https://mathdb.com/)
- [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)：未解決問題の Lean による定式化
- [anthropics/formal-math](https://github.com/anthropics/formal-math)：Anthropic による形式化（ETH、3SUM/APSP など）
