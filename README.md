# Government debt dynamics, transversality and r - g in Lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24735048.svg)](https://doi.org/10.5281/zenodo.24735048)

[日本語版 README](README.ja.md)

A Lean 4 + Mathlib formalization of when the government's transversality (no-Ponzi)
condition holds, and whether it determines today's debt, depending on the sign of
`r - g` (interest rate minus growth rate).

- Blueprint (informal statements and proofs, linked to Lean, with dependency graph):
  https://zaisei-net.github.io/debt-dynamics-lean/blueprint/
- API documentation: https://zaisei-net.github.io/debt-dynamics-lean/docs/
- Statements to trust: [`Challenge.lean`](Challenge.lean) and the definitions in
  [`DebtDynamics/Defs.lean`](DebtDynamics/Defs.lean),
  [`DebtDynamics/Math/SeqBounded.lean`](DebtDynamics/Math/SeqBounded.lean)
- Main theorems with explanations and references:
  [`DebtDynamics/MainTheorems.lean`](DebtDynamics/MainTheorems.lean)

## Model

Discrete time `t = 0, 1, 2, ...`:

- `b t`: government debt / GDP; `s t`: primary surplus / GDP;
- `a = (1 + r) / (1 + g)`: the factor by which debt grows through interest, `1 + r`, divided by
  the factor by which GDP grows, `1 + g`; `a > 1`, `a < 1`, `a = 1` correspond to `r > g`,
  `r < g`, `r = g`;
- law of motion `b (t+1) = a * b t - s (t+1)`, with `b 0` arbitrary (`IsDebtPath`);
- discount factor `q t = a ^ (-t)` (`discount`);
- bounded: `∃ M, ∀ t, |x t| ≤ M` (`SeqBounded`);
- transversality: `q t * b t → 0`;
- intertemporal budget constraint: `b 0 = Σ_{k≥1} q k * s k` (`HasSum`: the series converges to `b 0`).

## Main theorems

| Lean name | Assumptions | Statement |
|---|---|---|
| `T1_pv_identity` | `a > 0` | `q t * b t = b 0 - Σ_{k=1}^{t} q k * s k` (accounting identity) |
| `T2_summable` | `a > 1`, `s` bounded | `Σ_{k≥1} a^(-k) s k` converges |
| `T2_tfae` | `a > 1`, `s` bounded | equivalent: `b` bounded; transversality; intertemporal budget constraint |
| `T2_diverge` | `a > 1`, `s` bounded, `b` unbounded | `\|b t\| → ∞` |
| `T3_converge` | `0 < a < 1`, `s t = c` | `b t → -c / (1 - a)` from any `b 0`; `b` bounded |
| `T3_no_transversality` | `0 < a < 1`, `s t = c ≠ 0` | transversality fails for every `b 0` |
| `T4_formula` | `a = 1` | `b t = b 0 - Σ_{k=1}^{t} s k` |
| `T4_bounded_iff` | `a = 1` | `b` bounded iff the partial sums of `s` are bounded |
| `T1var_pv_identity` | `a t > 0` | the identity with `q t = 1 / (a 0 ⋯ a (t-1))` |
| `T2var_tfae` | `a t ≥ c > 1`, `s` bounded | the equivalence of `T2_tfae`, time-varying factor |
| `T2var_diverge` | same, `b` unbounded | `\|b t\| → ∞` |

Reading: with `r > g`, transversality is not an extra assumption; it is equivalent to the
debt ratio not exploding, and it pins down today's debt as the present value of future
surpluses. With `r < g` and a constant nonzero surplus, the debt ratio stays bounded but
transversality fails on every path, so it cannot be used to select today's debt.

## How the results are checked

Continuous integration ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) runs:

1. `lake build` of the library, and a check that it contains no `sorry`;
2. `#print axioms` for the 11 main theorems ([`scripts/Axioms.lean`](scripts/Axioms.lean)):
   each depends only on `propext`, `Classical.choice`, `Quot.sound`;
3. `lake comparator` with [`comparator.json`](comparator.json): the library proves exactly
   the statements of `Challenge.lean`, with only those axioms, and the kernel accepts the proofs;
4. `lake check`: the whole project is replayed through the kernel;
5. the blueprint build, including `lake exe checkdecls` ([`CheckDecls.lean`](CheckDecls.lean): every Lean name in the blueprint exists),
   and the API documentation.

`lake comparator` and `lake check` need `bubblewrap` and run on Linux.

## How this was made

- The author (gamishi) specified the content of the theorems (the model, T1-T4 and the
  time-varying extensions) and the verification requirements.
- The Lean statements and proofs, the CI configuration, the blueprint and the READMEs were
  written by Claude Code (Anthropic), an AI coding agent.
- The author checked that the Lean statements say what was intended and decided to publish.
- Correctness of the proofs is checked mechanically by the pipeline above. The work has not
  been reviewed by a human expert.

## Junk values

Mathlib totalizes some operations (for example `x / 0 = 0`, `0⁻¹ = 0`). The statements do not
rely on such values: `discount a t = (a ^ t)⁻¹` appears only under `a > 0` (or `a = 1`),
`discountVar` only under `a t > 0` (or `a t ≥ c > 1`), and the steady state `-c / (1 - a)`
only under `a < 1`. Infinite sums are stated with `HasSum`/`Summable`, never with a bare
`∑'` whose value would be `0` for a divergent series.

## Literature and deviations

- [HF86] J. D. Hamilton and M. A. Flavin, "On the Limitations of Government Borrowing:
  A Framework for Empirical Testing", American Economic Review 76(4), 1986, 808-819.
- [Boh95] H. Bohn, "The Sustainability of Budget Deficits in a Stochastic Economy",
  Journal of Money, Credit and Banking 27(1), 1995, 257-271.
- [Esc10] J. Escolano, "A Practical Guide to Public Debt Dynamics, Fiscal Sustainability,
  and Cyclical Adjustment of Budgetary Aggregates", IMF Technical Notes and Manuals 10/02, 2010.
- [Bla19] O. Blanchard, "Public Debt and Low Interest Rates", American Economic Review 109(4),
  2019, 1197-1229.

The correspondence of each theorem to the literature is in its docstring. Deviations:

- deterministic (no stochastic discount factor, unlike [Boh95]);
- linear law of motion: the interest rate does not depend on debt;
- a single factor `a = (1 + r)/(1 + g)`; which empirical interest rate and growth rate it
  corresponds to (government bond yields, average effective interest rate, return on
  capital, nominal GDP growth, ...) is outside the formalization;
- transversality is a property of the sequence `q t * b t`, not derived from household
  optimization or equilibrium;
- `T3` assumes a constant surplus; `T2'` assumes `a t ≥ c > 1` uniformly.

Not covered: stochastic `a t` (Kesten-type results), debt-dependent interest rates,
continuous time, `0 < a < 1` with non-constant surpluses, non-uniform `r > g`.

## Related work

Lean formalizations of economics and finance, for context:

- MathEconLib (matheconlib/matheconlib) aims to be a shared library for economics. Its current
  focus is microeconomics; we found no files on government debt.
- geometrikz/econlib formalizes a broad range of micro- and macroeconomic theory, including
  transversality in household and planner optimization, Ricardian equivalence and tax smoothing.
  It does not cover government debt-ratio dynamics or the role of `r` versus `g`.
- formal-applied-math/formal-mathfin proves, for stochastic discounted-cash-flow firm valuation,
  that transversality is equivalent to convergence of the infinite sum. This is structurally close
  to the equivalence between transversality and the intertemporal budget constraint here, but the
  object is firm value and the `r` versus `g` distinction is absent.
- marcodelpin/tollens checks, in integer arithmetic, when a spending cut raises the debt ratio.
  It does not treat dynamics.
- Two projects are named EconCSLib (gametheoryinlean/EconCSLib, and nikhgarg/EconCSLib, renamed
  AppliedModelingLib). Neither treats government debt.

In a search on 2026-12-19 we found no other formalization, for the government debt ratio, of the
equivalences above or of the failure of transversality when `r < g`. This is the result of a
search, not a guarantee. We searched GitHub Lean code (transversality, no-Ponzi, government debt,
public debt, debt ratio, fiscal sustainability, intertemporal budget, budget constraint); all files
of MathEconLib, econlib and both EconCSLib projects; and the web for proof-assistant (Lean, Coq,
Isabelle) formalizations of government debt.

## Building

Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).

```sh
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

## License and citation

Apache-2.0 ([LICENSE](LICENSE)). To cite, see [CITATION.cff](CITATION.cff).
Archived on Zenodo: DOI [10.5281/zenodo.24735048](https://doi.org/10.5281/zenodo.24735048)
(all versions; v0.1.0 is [10.5281/zenodo.24735049](https://doi.org/10.5281/zenodo.24735049)).
