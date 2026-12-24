# Government debt dynamics, transversality and r - g in Lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24735048.svg)](https://doi.org/10.5281/zenodo.24735048)

[日本語版 README](README.ja.md)

This repository proves in Lean 4 and Mathlib how, for the dynamics of the government debt ratio,
the role of the transversality (no-Ponzi) condition depends on whether the interest rate `r` is
above or below the growth rate `g`.
When `r > g`, transversality is equivalent to the debt ratio not diverging, and it uniquely
determines the value of today's debt.
When `r < g` and the surplus is constant and nonzero, transversality fails for every initial debt.

- The blueprint (informal statements and proofs, correspondence with the Lean declarations,
  dependency graph) is at https://zaisei-net.github.io/debt-dynamics-lean/blueprint/.
- The API documentation is at https://zaisei-net.github.io/debt-dynamics-lean/docs/.
- The statements (without proofs) are in [`Challenge.lean`](Challenge.lean) and the definition files
  [`DebtDynamics/Defs.lean`](DebtDynamics/Defs.lean) and
  [`DebtDynamics/Math/SeqBounded.lean`](DebtDynamics/Math/SeqBounded.lean).
- Explanations of the main theorems and the corresponding literature are in
  [`DebtDynamics/MainTheorems.lean`](DebtDynamics/MainTheorems.lean).

## Model

Time is discrete and runs `t = 0, 1, 2, ...`. The symbols mean the following.

- `b t` is the ratio of government debt to GDP (the debt ratio). A negative value means that the
  government holds net assets.
- `s t` is the primary surplus in period `t` as a ratio to GDP. A negative value means a deficit.
- `a = (1 + r) / (1 + g)` is the factor by which debt grows through interest, `1 + r`, divided by
  the factor by which GDP grows, `1 + g`. `a > 1`, `a < 1` and `a = 1` correspond to `r > g`,
  `r < g` and `r = g`, respectively.

The debt ratio follows `b (t+1) = a * b t - s (t+1)`. The initial debt `b 0` is an arbitrary real number.
The discount factor is defined as `q t = a^(-t)`. `q t * b t` is the present value of debt in period `t`.

The theorems use the following three conditions.

- Bounded: there is an `M` such that `|x t| ≤ M` for all `t`.
- Transversality: `q t * b t → 0` (as `t → ∞`).
- Intertemporal budget constraint: `b 0 = Σ_{k≥1} q k * s k` (the series converges and its sum equals `b 0`).

The names of the corresponding Lean definitions are `IsDebtPath`, `discount` and `SeqBounded`.

## Main theorems

| Lean name | Assumptions | Statement |
|---|---|---|
| `T1_pv_identity` | `a > 0` | `q t * b t = b 0 - Σ_{k=1}^{t} q k * s k`. |
| `T2_summable` | `a > 1`, `s` bounded | The series `Σ_{k≥1} q k * s k` converges. |
| `T2_tfae` | `a > 1`, `s` bounded | The following three are equivalent: the debt ratio is bounded; transversality; the intertemporal budget constraint. |
| `T2_diverge` | `a > 1`, `s` bounded, `b` unbounded | `\|b t\|` diverges to infinity. |
| `T3_converge` | `0 < a < 1`, `s t = c` for all `t` | From any `b 0`, `b t` converges to `-c / (1 - a)`. In particular, `b` is bounded. |
| `T3_no_transversality` | `0 < a < 1`, `s t = c ≠ 0` for all `t` | Transversality fails for every `b 0`. |
| `T4_formula` | `a = 1` | `b t = b 0 - Σ_{k=1}^{t} s k`. |
| `T4_bounded_iff` | `a = 1` | `b` is bounded if and only if the partial sums `Σ_{k=1}^{t} s k` are bounded. |
| `T1var_pv_identity` | `a t > 0` for all `t` | When `a` varies over time, the same identity as `T1_pv_identity` holds. The discount factor is `q t = 1 / (a 0 ⋯ a (t-1))`. |
| `T2var_tfae` | there is `c > 1` with `a t ≥ c` for all `t`, `s` bounded | When `a` varies over time, the equivalence of `T2_tfae` holds. `a t` may be unbounded above. |
| `T2var_diverge` | same, `b` unbounded | When `a` varies over time, `\|b t\|` diverges to infinity. |

### What the theorems mean

- `T1_pv_identity` is an accounting identity that holds whether `r` is above or below `g`.
- When `r > g` (`T2_summable`, `T2_tfae`, `T2_diverge`), transversality is not an additional assumption.
  Transversality is equivalent to the debt ratio not diverging, and it uniquely determines today's debt
  as the present value of future surpluses. The debt ratio is either bounded or divergent.
- When `r < g` (`T3_converge`, `T3_no_transversality`), the debt ratio settles at a finite level if the
  surplus is constant. The same holds under a constant deficit. But if the surplus is nonzero,
  transversality fails on every path. Hence the argument that determines today's debt through
  transversality cannot be used.
- When `r = g` (`T4_formula`, `T4_bounded_iff`), whether the debt ratio is bounded depends only on whether
  the cumulative surplus is bounded.

## How the results are checked

Continuous integration on GitHub (configured in [`.github/workflows/ci.yml`](.github/workflows/ci.yml))
checks the following five things on every change.

1. The library builds, and no `sorry` (the marker for an omitted proof) remains.
2. The 11 main theorems depend only on the three standard axioms of Lean (`propext`,
   `Classical.choice`, `Quot.sound`). This is checked with `#print axioms` ([`scripts/Axioms.lean`](scripts/Axioms.lean)).
3. The library proves exactly the statements of `Challenge.lean`, using only the axioms above.
   This is checked with `lake comparator` (configured in [`comparator.json`](comparator.json)).
4. The Lean kernel (the small core that finally checks proofs) accepts the proofs of the whole project.
   This is checked with `lake check`.
5. Every Lean name written in the blueprint exists. This is checked with `checkdecls`
   ([`CheckDecls.lean`](CheckDecls.lean)). The blueprint and the API documentation are also generated.

By 3 and 4, the correctness of the statements in `Challenge.lean` can be confirmed without reading the proofs.
This presupposes trust in the Lean kernel and in the Mathlib definitions that the statements use.
`lake comparator` and `lake check` use bubblewrap and therefore run only on Linux.

## How this was made

- The author (gamishi) specified the model, the theorems to be proved (the results depending on whether
  `r` is above or below `g`, and the extension to `a` varying over time), and the verification requirements.
- Claude Code (Anthropic), an AI agent, wrote the Lean statements and proofs, the CI configuration,
  the blueprint and the first draft of the READMEs.
- The author checked that the Lean statements match the intended mathematical content, edited the text
  of the READMEs, and decided to publish.
- The correctness of the proofs is checked mechanically by the pipeline above. Note that the work has
  not been reviewed by experts.

## Division by zero and similar operations

Mathlib assigns conventional values even to operations that are undefined in mathematics, for example
`x / 0 = 0` and `0⁻¹ = 0`. Such values are called "junk values". A statement that depends on junk values
may be provable in Lean yet meaningless as mathematics. The statements in this repository do not depend
on junk values, for the following reasons.

- The discount factor `q t = (a ^ t)⁻¹` appears only in theorems that assume `a > 0`. The time-varying
  discount factor likewise appears only in theorems that assume `a t > 0` for all `t`. Hence no inverse
  of 0 appears.
- The steady state `-c / (1 - a)` appears only in theorems that assume `a < 1`. Hence no division by 0 appears.
- Infinite sums are written in forms that include convergence in the statement (`HasSum`, `Summable`).
  Mathlib's infinite-sum notation `∑'` assigns 0 to a divergent series, so where it is used, convergence is part of the statement.

## Assumptions of the model

The model assumes the following for all theorems.

- Time is discrete, and the horizon is infinite.
- The debt ratio, the surplus ratio and `a` are all real numbers and do not vary stochastically.
- The law of motion is linear, and the interest rate does not depend on the level of debt.
- `a > 0`. This condition is equivalent to `1 + r` and `1 + g` having the same sign.
  Under `r > -1` and `g > -1`, as economics usually assumes, `a > 0` always holds.

The assumptions specific to each theorem are given in the "Assumptions" column of the table.

Note that the law of motion is used from `s 1` on, so `s 0` does not appear in the model. Hence, under the
assumption "`s` is bounded", the value of `s 0` does not affect the conclusions.

## Future work

### Empirical work

This repository formalizes theoretical results only and does not undertake empirical analysis.
The theorems are statements that take the relative size of `r` and `g` as an assumption, and they say
nothing about whether `r > g` or `r < g` holds in actual economies.
Nor do they address which actual interest rate (government bond yields, average effective interest rate,
return on capital, and so on) the model's `r` corresponds to, or which growth rate (nominal GDP growth,
and so on) `g` corresponds to.
Applying the theorems to actual public finances requires such a correspondence and empirical analysis,
which we leave for future work.

### Extensions

The following cases are not treated in this formalization, and we intend to address them in future work.

- The case where `a t` varies stochastically. Kesten's theory of stochastic difference equations is
  expected to apply to the behavior of the debt ratio in this case.
- The nonlinear case where the interest rate depends on the level of debt.
- An extension to continuous-time models.
- The case `0 < a < 1` with a non-constant surplus.
- The case where `r > g` does not hold uniformly, for example `a t > 1` for all `t` but `a t → 1`.
  The current `T2var_tfae` assumes that there is `c > 1` with `a t ≥ c` for all `t`.
- Deriving transversality from household optimization or equilibrium conditions.

## Literature

The correspondence between each theorem and the literature, and the deviations from the literature,
are described in the docstring of each theorem in [`MainTheorems.lean`](DebtDynamics/MainTheorems.lean).
The main references are the following four.

- [HF86] J. D. Hamilton and M. A. Flavin, "On the Limitations of Government Borrowing:
  A Framework for Empirical Testing", American Economic Review 76(4), 1986, 808-819.
- [Boh95] H. Bohn, "The Sustainability of Budget Deficits in a Stochastic Economy",
  Journal of Money, Credit and Banking 27(1), 1995, 257-271.
- [Esc10] J. Escolano, "A Practical Guide to Public Debt Dynamics, Fiscal Sustainability,
  and Cyclical Adjustment of Budgetary Aggregates", IMF Technical Notes and Manuals 10/02, 2010.
- [Bla19] O. Blanchard, "Public Debt and Low Interest Rates", American Economic Review 109(4),
  2019, 1197-1229.

Unlike [Boh95], the model is deterministic and has no stochastic discount factor.

## Related work

Lean formalizations of economics and finance include the following.

- LeanEconomics/MonetaryEconomics formalizes Cochrane, *The Fiscal Theory of the Price Level* (2023), chapter by
  chapter. Its Chapter 6 part (`Cochrane/FiscalConstraints/FiscalConstraints/RvsG.lean`, public since 2026-10-20)
  proves, for the law of motion of the debt ratio, that when `r > g` the bounded solution is unique and equals the
  present value of surpluses, that transversality is equivalent to this, and the cases `r < g` and `r = g`, in both
  continuous and discrete time. It also treats price-level determination by nominal debt and stochastic surpluses.
  The results of this repository for constant `a` (T2, T3, T4) are essentially the same as its discrete-time version.
- MathEconLib (matheconlib/matheconlib) aims to be a shared library for economics. Its current
  focus is microeconomics.
- geometrikz/econlib formalizes a broad range of micro- and macroeconomic theory. It treats
  transversality in household and planner optimization problems, Ricardian equivalence and tax smoothing.
- LeanEconomics/LeanEconomics formalizes macroeconomic models (dynamic programming, the Krusell-Smith model,
  Diamond's overlapping-generations model, consumption-saving models). It treats transversality in household
  optimization problems. The dynamic programming part of MathEconLib was ported from it.
- formal-applied-math/formal-mathfin shows, for firm valuation by stochastic discounted cash flows,
  that transversality is equivalent to convergence of the infinite sum. This is structurally close to the
  equivalence between transversality and the intertemporal budget constraint in this repository. Its object,
  however, is firm value.
- marcodelpin/tollens checks, in integer arithmetic, the conditions under which the debt ratio rises after
  a spending cut.
- Two projects are named EconCSLib (gametheoryinlean/EconCSLib, and nikhgarg/EconCSLib, renamed
  AppliedModelingLib). Both address the boundary between economics and computer science.

When this repository was published, we overlooked RvsG.lean above. We found it on 2026-12-20 by searching all
repositories of the LeanEconomics organization. We searched again on 2026-12-24 and found that part of the results
for a time-varying `a` (T1var, and the equivalence of transversality and the budget constraint in T2var_tfae) is also
proved in other files of the LeanEconomics organization. In v0.1.2 we had described these as specific to this
repository. After the comparison, what remains specific to this repository is the following three points, none of
which is new mathematics. The theorem-by-theorem correspondence is in
[docs/prior-work-correspondence.md](docs/prior-work-correspondence.md).

- The part of the discrete-time results for a time-varying `a` that concerns boundedness
  (the equivalence of boundedness and transversality in T2var_tfae, and T2var_diverge)
- The discrete-time version of the failure of transversality when `r < g` and the surplus is a nonzero constant
  (T3_no_transversality). RvsG.lean has the continuous-time version.
- The form that combines boundedness, transversality and the intertemporal budget constraint into one
  equivalence (T2_tfae)

We searched the following. This does not guarantee completeness.

- GitHub Lean code (transversality, no-Ponzi, government debt, public debt, debt ratio,
  fiscal sustainability, intertemporal budget, budget constraint)
- All files of MathEconLib, econlib and the two EconCSLib projects, by keyword. LeanEconomics was searched
  in the same way on 2026-12-20.
- All repositories of the LeanEconomics organization, cloned and searched by keyword (2026-12-20), and by theorem
  name, file header and form of statement (2026-12-24)
- The web, for formalizations of government debt in proof assistants (Lean, Coq, Isabelle)

## Building

Lean `v4.36.0` and Mathlib `v4.36.0` are used. The versions are pinned in `lean-toolchain`,
`lakefile.toml` and `lake-manifest.json`.
Run the following commands in order.\
The first line fetches prebuilt Mathlib files.\
The second line builds the library.\
The third line prints the axioms that the main theorems depend on.

```sh
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

## License and citation

The license is Apache-2.0 ([LICENSE](LICENSE)). How to cite is described in [CITATION.cff](CITATION.cff).
This repository is archived on Zenodo, with the following DOIs.

- [10.5281/zenodo.24735048](https://doi.org/10.5281/zenodo.24735048): the DOI common to all versions,
  which always points to the latest version.
- [10.5281/zenodo.24735049](https://doi.org/10.5281/zenodo.24735049): the DOI specific to v0.1.0.
- [10.5281/zenodo.25432863](https://doi.org/10.5281/zenodo.25432863): the DOI specific to v0.1.1.
- [10.5281/zenodo.25454993](https://doi.org/10.5281/zenodo.25454993): the DOI specific to v0.1.2.
- [10.5281/zenodo.25597202](https://doi.org/10.5281/zenodo.25597202): the DOI specific to v0.1.3.
