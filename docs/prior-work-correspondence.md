# Correspondence with prior work: RvsG.lean in LeanEconomics/MonetaryEconomics

[日本語](先行研究との対応.md)

We compared the main theorems of this repository with
`Cochrane/FiscalConstraints/FiscalConstraints/RvsG.lean` in LeanEconomics/MonetaryEconomics (2026-12-20).
RvsG.lean is Robert Kirkby's formalization of Cochrane, *The Fiscal Theory of the Price Level* (2023), Chapter 6, §6.4.1.
Its discrete-time part was published in commit c2936b0 on 2026-10-20. We compared v0.1.1 of this repository with
MonetaryEconomics at 53837cf (2026-12-09).

## Notation

| This repository | RvsG.lean | Difference |
|---|---|---|
| `IsDebtPath a s b`: `b (t+1) = a * b t - s (t+1)` | `SolvesD γ w x`: `x (t+1) = γ * x t - w t` | The surplus index is shifted by one (`w t = s (t+1)`). The law of motion is the same. |
| `a = (1+r)/(1+g)` | `γ = (1+r)/(1+g)` (`gamma_gt_one_iff`) | Same. |
| `SeqBounded` | `BddD` | Same definition. |
| `discount a t * b t` (`a^(-t) b_t`) | `x t / γ ^ t` | Same. |
| `HasSum (fun k => discount a (k+1) * s (k+1)) (b 0)` | `x 0 = pvD γ w 0` | Same content. The former also states convergence of the sum. |

## Theorems

| This repository | RvsG.lean | Assessment |
|---|---|---|
| T1_pv_identity | `solvesD_sub` and others | An elementary identity, not a named theorem in RvsG.lean. |
| T2_summable | `summable_pvD` | Same. |
| T2_tfae | `bddD_iff`, `tvcD_iff`, `eq_pvD_of_bddD` | Same content. RvsG.lean splits it into two equivalences. |
| T2_diverge | `tendsto_abs_of_ne_D` | Same. |
| T3_converge | `abs_le_of_lt_one`, `tendsto_sub_D`, `steady_state_iff_D` | Boundedness is the same. The explicit limit follows by combining the three. |
| T3_no_transversality | `tvc_fails_of_neg` in continuous time | RvsG.lean has no discrete-time version. The argument is the same as in continuous time. |
| T4_formula, T4_bounded_iff | `eq_of_one`, `bddD_iff_one` | Same. |
| T1var_pv_identity, T2var_tfae, T2var_diverge | None in discrete time | RvsG.lean treats time-varying factors in continuous time, with two regimes and with finitely many regimes. |

RvsG.lean covers a wider range than this repository: price-level determination by nominal debt
(`nominal_determinacy_D`), price-level indeterminacy when `r < g` (`nominal_indeterminacy_D`), the continuous-time
versions, and stochastic surpluses.

## Method

- We read every theorem in the discrete-time sections (D5, D6) of RvsG.lean and compared hypotheses and conclusions.
- `git log -S` confirmed that the discrete-time theorems entered in c2936b0 (2026-10-20).
- We searched all `.lean` files of MonetaryEconomics for `SolvesD` and `pvD`, looking for a discrete-time version with
  time-varying factors.
