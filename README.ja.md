# 政府債務の動学・横断性条件・r − g の Lean による形式化

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24735048.svg)](https://doi.org/10.5281/zenodo.24735048)

[English README](README.md)

このリポジトリは、政府債務比率の動学について、横断性条件（非ポンジ条件）の働きが
金利 `r` と成長率 `g` の大小によってどう変わるかを、Lean 4 と Mathlib で証明する。
`r > g` のとき、横断性条件は債務比率が発散しないことと同値であり、今日の債務の価値を一意に決める。
`r < g` のとき、黒字が一定でゼロでなければ、横断性条件はどの初期債務についても成り立たない。

- ブループリント（数学の文章による主張と証明、Lean の宣言との対応、依存関係の図）は
  https://zaisei-net.github.io/debt-dynamics-lean/blueprint/ にある。
- API 文書は https://zaisei-net.github.io/debt-dynamics-lean/docs/ にある。
- 主張（証明を除いたもの）は、[`Challenge.lean`](Challenge.lean) と、定義のファイル
  [`DebtDynamics/Defs.lean`](DebtDynamics/Defs.lean)、
  [`DebtDynamics/Math/SeqBounded.lean`](DebtDynamics/Math/SeqBounded.lean) にある。
- 主要な定理の説明と、対応する文献は [`DebtDynamics/MainTheorems.lean`](DebtDynamics/MainTheorems.lean) にある。

## モデル

時間は離散で、`t = 0, 1, 2, …` と進む。記号の意味は次のとおりである。

- `b t` は債務残高の対 GDP 比（債務比率）を表す。負の値は、政府が純資産を持つことを意味する。
- `s t` は第 `t` 期のプライマリー黒字の対 GDP 比を表す。負の値は赤字を意味する。
- `a = (1 + r) / (1 + g)` は、債務が利子で増える倍率 `1 + r` を、GDP が増える倍率 `1 + g` で割った値である。
  `a > 1`、`a < 1`、`a = 1` は、それぞれ `r > g`、`r < g`、`r = g` に当たる。

債務比率は `b (t+1) = a * b t - s (t+1)` に従う。初期債務 `b 0` は任意の実数とする。
割引因子を `q t = a^(-t)` と定める。`q t * b t` は第 `t` 期の債務の現在価値を表す。

定理で使う条件は次の三つである。

- 有界：ある `M` があって、すべての `t` で `|x t| ≤ M` が成り立つ。
- 横断性条件：`q t * b t → 0`（`t → ∞`）が成り立つ。
- 異時点間の予算制約：`b 0 = Σ_{k≥1} q k * s k` が成り立つ（級数が収束し、和が `b 0` に等しい）。

対応する Lean の定義の名前は、`IsDebtPath`、`discount`、`SeqBounded` である。

## 定理

| Lean の名前 | 仮定 | 主張 |
|---|---|---|
| `T1_pv_identity` | `a > 0` | `q t * b t = b 0 - Σ_{k=1}^{t} q k * s k` が成り立つ。 |
| `T2_summable` | `a > 1`、`s` は有界 | 級数 `Σ_{k≥1} q k * s k` は収束する。 |
| `T2_tfae` | `a > 1`、`s` は有界 | 債務比率が有界であること、横断性条件、異時点間の予算制約の三つは同値である。 |
| `T2_diverge` | `a > 1`、`s` は有界、`b` は有界でない | `\|b t\|` は無限大に発散する。 |
| `T3_converge` | `0 < a < 1`、すべての `t` で `s t = c` | どの `b 0` から始めても、`b t` は `-c / (1 - a)` に収束する。特に `b` は有界である。 |
| `T3_no_transversality` | `0 < a < 1`、すべての `t` で `s t = c ≠ 0` | どの `b 0` についても、横断性条件は成り立たない。 |
| `T4_formula` | `a = 1` | `b t = b 0 - Σ_{k=1}^{t} s k` が成り立つ。 |
| `T4_bounded_iff` | `a = 1` | `b` が有界であることと、部分和 `Σ_{k=1}^{t} s k` が有界であることは同値である。 |
| `T1var_pv_identity` | すべての `t` で `a t > 0` | `a` が時間とともに変わる場合にも、`T1_pv_identity` と同じ恒等式が成り立つ。割引因子は `q t = 1 / (a 0 ⋯ a (t-1))` である。 |
| `T2var_tfae` | ある `c > 1` があって、すべての `t` で `a t ≥ c`、`s` は有界 | `a` が時間とともに変わる場合にも、`T2_tfae` の同値が成り立つ。`a t` の上限は問わない。 |
| `T2var_diverge` | 同上、`b` は有界でない | `a` が時間とともに変わる場合にも、`\|b t\|` は無限大に発散する。 |

### 定理の意味

- `T1_pv_identity` は、`r` と `g` の大小によらない会計恒等式である。
- `r > g` のとき（`T2_summable`、`T2_tfae`、`T2_diverge`）、横断性条件は追加の仮定ではない。
  横断性条件は債務比率が発散しないことと同値であり、今日の債務を将来の黒字の現在価値として一意に決める。
  債務比率は、有界か発散かのどちらかになる。
- `r < g` のとき（`T3_converge`、`T3_no_transversality`）、黒字が一定なら債務比率は有限の水準に落ち着く。
  一定の赤字を続けても同じである。しかし黒字が 0 でなければ、横断性条件はどの経路でも成り立たない。
  したがって、横断性条件によって今日の債務を決める議論は使えない。
- `r = g` のとき（`T4_formula`、`T4_bounded_iff`）、債務比率が有界かどうかは、黒字の累積が有界かどうかだけで決まる。

## 検証の仕組み

GitHub の CI（自動検査、設定は [`.github/workflows/ci.yml`](.github/workflows/ci.yml)）が、変更のたびに次の五つを確かめる。

1. ライブラリがビルドでき、`sorry`（証明を省いた箇所の印）が残っていないこと。
2. 主要な11の定理が依存する公理が、Lean の標準の三つ（`propext`、`Classical.choice`、`Quot.sound`）
   だけであること。確認には `#print axioms` を使う（[`scripts/Axioms.lean`](scripts/Axioms.lean)）。
3. ライブラリの定理が、`Challenge.lean` の主張とまったく同じ主張を、上の公理だけで証明していること。
   確認には `lake comparator` を使う（設定は [`comparator.json`](comparator.json)）。
4. プロジェクト全体の証明を、Lean のカーネル（証明を最終的に検査する小さな核の部分）が受理すること。
   確認には `lake check` を使う。
5. ブループリントに書いた Lean の名前が、すべて実在すること。確認には `checkdecls` を使う（[`CheckDecls.lean`](CheckDecls.lean)）。
   あわせて、ブループリントと API 文書を生成する。

3 と 4 により、`Challenge.lean` の主張が正しいことは、証明の中身を読まなくても確かめられる。
ただしこれは、Lean のカーネルと、主張が使う Mathlib の定義を信頼することが前提である。
`lake comparator` と `lake check` は bubblewrap を使うので、Linux でしか動かない。

## 作成の過程

- 著者（ガミシ）は、モデル、示すべき定理（`r` と `g` の大小に応じた結果と、`a` が時間とともに変わる場合への拡張）、
  満たすべき検証の条件を指定した。
- AI のエージェントである Claude Code（Anthropic）は、Lean の主張と証明、CI の設定、ブループリント、
  README の初稿を書いた。
- 著者は、Lean の主張が意図した数学的内容と一致することを確かめた。README の文章にも手を入れ、公開を判断した。
- 証明の正しさは、上の検証の仕組みで機械的に確かめている。なお、専門家による査読は経ていない。

## ゼロでの割り算などの扱い

Mathlib では、数学では定義されない演算にも、便宜上の値を割り当てている。たとえば `x / 0 = 0`、`0⁻¹ = 0` である。
こうした値は「ジャンク値」と呼ばれる。主張がジャンク値に依存すると、Lean では証明できても、
数学としては意味のない主張になりうる。このリポジトリの主張は、ジャンク値に依存していない。理由は次のとおりである。

- 割引因子 `q t = (a ^ t)⁻¹` は、`a > 0` を仮定した定理にだけ現れる。時間依存の割引因子も、
  すべての `t` で `a t > 0` を仮定した定理にだけ現れる。したがって、0 の逆数は現れない。
- 定常値 `-c / (1 - a)` は、`a < 1` を仮定した定理にだけ現れる。したがって、0 での割り算は現れない。
- 無限和は、収束することを主張に含む形（`HasSum`、`Summable`）で書いている。Mathlib の無限和の記号 `∑'` は、
  発散する級数に 0 を割り当てるので、使う場合は収束を主張に含める形で使う。

## モデルの仮定

このモデルは、すべての定理に共通して次のことを仮定している。

- 時間は離散で、期間は無限に続く。
- 債務比率、黒字比率、`a` はすべて実数であり、確率的には変動しない。
- 推移式は線形であり、金利は債務の水準に依存しない。
- `a > 0` である。この条件は、`1 + r` と `1 + g` が同じ符号であることと同値である。
  経済学で通常想定する `r > -1` かつ `g > -1` のもとでは、`a > 0` は常に成り立つ。

各定理に固有の仮定は、定理の表の「仮定」の列に書いた。

なお、推移式は `s 1` から使うので、`s 0` はモデルに現れない。そのため、「`s` は有界」という仮定のもとで、
`s 0` の値は結論に影響しない。

## 今後の課題

### 実証

このリポジトリは、あくまで理論的な結果を形式化したものであり、実証的な検討は行っていない。
定理は `r` と `g` の大小を仮定として置いたうえでの主張であり、現実の経済で `r > g` と `r < g` の
どちらが成り立つかについては何も述べていない。
また、モデルの `r` をどの実際の金利（国債の利回り、平均調達金利、資本収益率など）に、
`g` をどの成長率（名目 GDP 成長率など）に対応させるかも扱っていない。
定理を現実の財政に当てはめるには、こうした対応づけと実証的な検討が必要であり、今後の課題としたい。

### 拡張

次の場合は今回の形式化では扱っておらず、今後の取り組みとしたい。

- `a t` が確率的に変動する場合を扱いたい。この場合の債務比率の振る舞いには、
  Kesten の確率的な差分方程式の理論が使えると考えられる。
- 金利が債務の水準に依存する非線形の場合を扱いたい。
- 連続時間のモデルに拡張したい。
- `0 < a < 1` で黒字が一定でない場合を扱いたい。
- `r > g` が一様には成り立たない場合を扱いたい。たとえば、すべての `t` で `a t > 1` だが、
  `a t → 1` となる場合である。今の `T2var_tfae` は、ある `c > 1` があってすべての `t` で `a t ≥ c` となることを仮定している。
- 横断性条件を、家計の最適化や均衡の条件から導きたい。

## 文献

各定理と文献との対応、文献からの変更点は、[`MainTheorems.lean`](DebtDynamics/MainTheorems.lean) の各定理の説明（docstring）に書いた。
主な文献は次の四つである。

- [HF86] J. D. Hamilton and M. A. Flavin, "On the Limitations of Government Borrowing: A Framework for
  Empirical Testing", American Economic Review 76(4), 1986, 808-819.
- [Boh95] H. Bohn, "The Sustainability of Budget Deficits in a Stochastic Economy",
  Journal of Money, Credit and Banking 27(1), 1995, 257-271.
- [Esc10] J. Escolano, "A Practical Guide to Public Debt Dynamics, Fiscal Sustainability, and Cyclical
  Adjustment of Budgetary Aggregates", IMF Technical Notes and Manuals 10/02, 2010.
- [Bla19] O. Blanchard, "Public Debt and Low Interest Rates", American Economic Review 109(4), 2019, 1197-1229.

[Boh95] と異なり、このモデルは確率的でなく、確率的な割引因子を持たない。

## 関連する取り組み

Lean による経済学と金融の形式化には、次のものがある。

- LeanEconomics/MonetaryEconomics は、Cochrane『The Fiscal Theory of the Price Level』（2023）を章ごとに形式化している。
  その第6章の部分（`Cochrane/FiscalConstraints/FiscalConstraints/RvsG.lean`、2026-10-20 公開）は、債務比率の推移式について、
  `r > g` で有界な解が一意で黒字の現在価値に等しいこと、横断性条件がそれと同値であること、`r < g` と `r = g` の場合を、
  連続時間と離散時間の両方で証明している。名目債務による物価の決定と、確率的な黒字の場合も扱う。
  このリポジトリの `a` が一定の場合の結果（T2、T3、T4）は、その離散時間版と実質的に同じである。
- MathEconLib（matheconlib/matheconlib）は、経済学のための共有ライブラリを目指している。
  現在の対象はミクロ経済学が中心である。
- geometrikz/econlib は、ミクロ経済学とマクロ経済学の理論を広く形式化している。
  家計や計画者の最適化問題での横断性条件、リカードの等価定理、課税平準化を扱う。
- LeanEconomics/LeanEconomics は、マクロ経済学のモデル（動的計画法、Krusell–Smith モデル、Diamond の世代重複モデル、
  消費・貯蓄のモデル）を形式化している。家計の最適化問題での横断性条件を扱う。MathEconLib の動的計画法の部分は、ここから移植された。
- formal-applied-math/formal-mathfin は、確率的な割引キャッシュフローによる企業価値の評価で、
  横断性条件と無限和の収束が同値であることを示している。このリポジトリの、横断性条件と
  異時点間の予算制約の同値に構造が近い。ただし対象は企業価値である。
- marcodelpin/tollens は、歳出削減の後に債務比率が上がる条件を、整数の算術で確かめている。
- EconCSLib という名前のプロジェクトは二つある（gametheoryinlean/EconCSLib と、
  AppliedModelingLib に改名した nikhgarg/EconCSLib）。どちらも、経済学と計算機科学の境界領域を対象にしている。

このリポジトリの公開の時点では、上記の RvsG.lean を見落としていた。2026-12-20 に LeanEconomics の組織の
すべてのリポジトリを調べて見つけた。2026-12-24 に調べ直し、`a` が時間とともに変わる場合の結果の一部
（T1var と、T2var_tfae のうち横断性条件と予算制約の同値）も、LeanEconomics の組織の別のファイルで
証明されていることが分かった。v0.1.2 では、これらをこのリポジトリに固有の結果としていた。
比べた結果、このリポジトリに固有に残るのは次の三点であり、どれも数学として新しい内容ではない。定理ごとの対応は [docs/先行研究との対応.md](docs/先行研究との対応.md) にまとめた。

- `a` が時間とともに変わる場合の離散時間の結果のうち、有界性に関わる部分
  （T2var_tfae の有界性と横断性条件の同値、T2var_diverge）
- `r < g` で黒字が一定でゼロでないとき、横断性条件が成り立たないことの離散時間版（T3_no_transversality）。
  RvsG.lean には連続時間版がある。
- 有界性、横断性条件、異時点間の予算制約を一つの同値にまとめた形（T2_tfae）

調べたのは次のものである。網羅を保証するものではない。

- GitHub の Lean のコードの検索（transversality、no-Ponzi、government debt、public debt、
  debt ratio、fiscal sustainability、intertemporal budget、budget constraint）
- MathEconLib、econlib、EconCSLib（二つ）の全ファイルの語句の検索。LeanEconomics は 2026-12-20 に同じ方法で調べた。
- LeanEconomics の組織のすべてのリポジトリの clone と語句の検索（2026-12-20）と、
  定理名、ファイルの見出し、主張の形による検索（2026-12-24）
- 証明支援系（Lean、Coq、Isabelle）による政府債務の形式化のウェブ検索

## ビルド

Lean は `v4.36.0`、Mathlib は `v4.36.0` を使う。版は `lean-toolchain`、`lakefile.toml`、`lake-manifest.json` で固定している。
次のコマンドを順に実行する。\
1行目は、Mathlib のビルド済みのファイルを取得する。\
2行目は、ライブラリをビルドする。\
3行目は、主要な定理が依存する公理を表示する。

```sh
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

## ライセンスと引用

ライセンスは Apache-2.0 である（[LICENSE](LICENSE)）。引用の仕方は [CITATION.cff](CITATION.cff) に書いている。
このリポジトリは Zenodo に保存している。DOI は次のとおりである。

- [10.5281/zenodo.24735048](https://doi.org/10.5281/zenodo.24735048)：すべての版に共通する DOI であり、常に最新の版を指す。
- [10.5281/zenodo.24735049](https://doi.org/10.5281/zenodo.24735049)：v0.1.0 に固有の DOI である。
- [10.5281/zenodo.25432863](https://doi.org/10.5281/zenodo.25432863)：v0.1.1 に固有の DOI である。
- [10.5281/zenodo.25454993](https://doi.org/10.5281/zenodo.25454993)：v0.1.2 に固有の DOI である。
- [10.5281/zenodo.25597202](https://doi.org/10.5281/zenodo.25597202)：v0.1.3 に固有の DOI である。
