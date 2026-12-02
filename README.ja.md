# 政府債務の動学・横断性条件・r − g の Lean による形式化

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24735048.svg)](https://doi.org/10.5281/zenodo.24735048)

[English README](README.md)

政府債務の横断性条件（非ポンジ条件）が成り立つかどうか、またそれが今日の債務の価値を
一意に決めるかどうかが、金利 `r` と成長率 `g` の大小でどう変わるかを、Lean 4 + Mathlib で
機械検証した定理として示す。

- ブループリント（数学の文章による主張と証明、Lean の宣言との対応、依存関係の図）：
  https://zaisei-net.github.io/debt-dynamics-lean/blueprint/
- API 文書：https://zaisei-net.github.io/debt-dynamics-lean/docs/
- 信用すべき主張：[`Challenge.lean`](Challenge.lean)（主張だけで証明は sorry）と、定義のファイル
  [`DebtDynamics/Defs.lean`](DebtDynamics/Defs.lean)、
  [`DebtDynamics/Math/SeqBounded.lean`](DebtDynamics/Math/SeqBounded.lean)
- 説明と文献付きの主要定理：[`DebtDynamics/MainTheorems.lean`](DebtDynamics/MainTheorems.lean)

## モデル

離散時間 `t = 0, 1, 2, …` で、

- `b t`：債務残高の対 GDP 比（債務比率）。負なら政府が純資産を持つ。
- `s t`：第 `t` 期のプライマリー黒字の対 GDP 比（負なら赤字）。
- `a = (1 + r) / (1 + g)`：利子・成長比。

債務比率は `b (t+1) = a * b t - s (t+1)` に従う（`IsDebtPath`）。初期債務 `b 0` は任意。
割引因子は `q t = a^(-t)`（`discount`）で、`q t * b t` は第 `t` 期の債務の現在価値。
数列が「有界」とは、ある `M` があって全期間で絶対値が `M` 以下であること（`SeqBounded`）。

## 定理

| 名前 | 仮定 | 主張の平易な説明 |
|---|---|---|
| `T1_pv_identity` | `a > 0` | 第 `t` 期の債務の現在価値は、初期債務から第1〜`t` 期の黒字の現在価値の合計を引いたものに等しい。`r` と `g` の大小によらない会計恒等式。 |
| `T2_summable` | `a > 1`、`s` は有界 | 将来の黒字の現在価値の合計 `Σ_{k≥1} a^(-k) s k` は収束する。 |
| `T2_tfae` | `a > 1`、`s` は有界 | (i) 債務比率は有界、(ii) 横断性条件 `q t * b t → 0`、(iii) 今日の債務は将来の黒字の現在価値の合計に等しい、の3つは同値。`r > g` では横断性条件は「債務が発散しない」と同じ内容で、今日の債務の価値を黒字の経路から一意に決める。 |
| `T2_diverge` | `a > 1`、`s` は有界、`b` は有界でない | 債務比率の絶対値は無限大に発散する。`r > g` では「有界」か「発散」かのどちらかしかない。 |
| `T3_converge` | `0 < a < 1`、黒字は一定値 `c` | どの初期債務からでも債務比率は `-c / (1 - a)` に収束する（特に有界）。一定の赤字を続けても債務比率は有限の水準に落ち着く。 |
| `T3_no_transversality` | `0 < a < 1`、黒字は一定値 `c ≠ 0` | どの初期債務についても横断性条件は成り立たない。`r < g` では、債務が有界でも横断性条件は満たされず、横断性条件によって今日の債務の価値を決める議論は使えない。 |
| `T4_formula` | `a = 1` | 債務比率は初期債務から黒字の累積を引いたもの。 |
| `T4_bounded_iff` | `a = 1` | 債務比率が有界であることと、黒字の累積が有界であることは同値。 |
| `T1var_pv_identity` | すべての `t` で `a t > 0` | 利子・成長比が時間とともに変わる場合の T1。`q t = 1 / (a 0 ⋯ a (t-1))`。 |
| `T2var_tfae` | ある `c > 1` ですべての `t` で `a t ≥ c`、`s` は有界 | 時間依存の場合の T2 の同値。`a t` に上限は課していない。 |
| `T2var_diverge` | 同上、`b` は有界でない | 時間依存の場合の発散。 |

## 検証の仕組み

CI（[`.github/workflows/ci.yml`](.github/workflows/ci.yml)）で次を毎回確かめる。

1. `lake build` が通り、ライブラリに `sorry` がないこと。
2. 主要な11の定理の `#print axioms`（[`scripts/Axioms.lean`](scripts/Axioms.lean)）が、
   `propext`、`Classical.choice`、`Quot.sound` だけであること。
3. `lake comparator`（設定は [`comparator.json`](comparator.json)）：ライブラリが
   `Challenge.lean` の主張とまったく同じ主張を、上の公理だけで証明し、カーネルが受理すること。
   読者は `Challenge.lean` と定義のファイルを読めば足り、証明の中身を信用する必要はない。
4. `lake check`：プロジェクト全体をカーネルで再検査する。
5. ブループリントのビルド（ブループリントに書いた Lean の名前がすべて実在することを
   `checkdecls` で確認）と API 文書の生成。

## ジャンク値の確認

Mathlib は一部の演算を全域に定義している（`x / 0 = 0`、`0⁻¹ = 0` など）。主張はこうした値に
依存していない：`discount a t = (a ^ t)⁻¹` は `a > 0`（または `a = 1`）の下でだけ、
`discountVar` は `a t > 0`（または `a t ≥ c > 1`）の下でだけ、定常値 `-c / (1 - a)` は `a < 1` の下でだけ現れる。
無限和は `HasSum` / `Summable` で書き、発散すると値が `0` になる `∑'` を裸では使っていない。

## 置いた仮定

- 時間は離散で、期間は無限。
- 債務比率・黒字比率・利子成長比はすべて実数で、確率的な変動はない。
- 推移式は線形。金利は債務水準に依存しない。
- `a > 0`。
- T2：`a > 1`、黒字比率は有界（`s 0` はモデルに現れないので結論には影響しない）。
- T2'：ある定数 `c > 1` があって、すべての期で `a t ≥ c`。
- T3：`0 < a < 1`、黒字比率は全期間で一定。
- T4：`a = 1`。
- (iii) の級数は `HasSum` で表す。級数が収束し、和が `b 0` であることを同時に表す。

## 証明していないこと

- モデルの `r` をどの実際の金利（国債の利回り、平均調達金利、資本収益率など）に、
  `g` をどの成長率（名目 GDP 成長率など）に対応させるかは、形式化の対象外。
  定理は「`a` がこう定まるなら」という条件付きの主張であり、現実の経済で `r > g` か `r < g` かについては何も言わない。
- 確率的な `a t`（Kesten 型の結果）、金利が債務に依存する非線形の場合、連続時間のモデル。
- `0 < a < 1` で黒字が一定でない場合、一様でない `r > g`（`a t → 1`）の場合。
- 横断性条件を家計の最適化や均衡条件から導くこと。

## 文献

各定理と文献との対応、文献からの変更点は、[`MainTheorems.lean`](DebtDynamics/MainTheorems.lean) の
各定理の docstring に書いた。主な文献は Hamilton–Flavin (1986)、Bohn (1995)、
Escolano (2010, IMF)、Blanchard (2019)。書誌は [README.md](README.md) を参照。

## 関連する取り組み

経済学の Lean による形式化として、geometrikz/econlib（マクロ経済学を含む広範なライブラリ）、
EconCSLib、EconLib4 がある。2026-12-02 に調べた範囲では、政府債務についての上記の同値関係を
形式化したものは見つからなかった（網羅を保証するものではない）。調べたのは、GitHub のリポジトリと
Lean コードの検索（横断性条件、非ポンジ条件、政府債務、財政の持続可能性、異時点間の予算制約）、
econlib・EconCSLib・EconLib4 の中身、証明支援系によるマクロ経済学の形式化のウェブ検索。

## ライセンスと引用

Apache-2.0（[LICENSE](LICENSE)）。引用は [CITATION.cff](CITATION.cff) を参照。
Zenodo に保存済み：DOI [10.5281/zenodo.24735048](https://doi.org/10.5281/zenodo.24735048)
（全版共通。v0.1.0 は [10.5281/zenodo.24735049](https://doi.org/10.5281/zenodo.24735049)）。
