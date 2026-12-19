module

public import DebtDynamics.Identity
public import DebtDynamics.HighRate
public import DebtDynamics.LowRate
public import DebtDynamics.EqualRate

/-!
# Main theorems

The statements below are the ones checked against `Challenge.lean` by `lake comparator`
(see `comparator.json`). Each docstring gives the economic reading, the literature it
corresponds to, and how the formal statement deviates from it.

以下が主要定理である。`Challenge.lean`（主張だけのファイル）と同じ主張であることを
`lake comparator` で機械的に照合する。各定理の docstring に、経済学上の意味、
対応する文献、文献からの変更点を書く。

## Main statements

* `T1_pv_identity`: present-value identity (any `a > 0`).
* `T2_summable`, `T2_tfae`, `T2_diverge`: the case `r > g` (`a > 1`).
* `T3_converge`, `T3_no_transversality`: the case `r < g` (`0 < a < 1`) with a constant surplus.
* `T4_formula`, `T4_bounded_iff`: the case `r = g` (`a = 1`).
* `T1var_pv_identity`, `T2var_tfae`, `T2var_diverge`: a time-varying factor `a t`.

## Notation

* `b t`: government debt / GDP; `s t`: primary surplus / GDP;
  `a = (1 + r) / (1 + g)`: growth factor of debt through interest over growth factor of GDP.
* Law of motion `b (t+1) = a * b t - s (t+1)` (`IsDebtPath`), with `b 0` free.
* Discount factor `q t = a ^ (-t)` (`discount`).
* "Bounded" means `∃ M, ∀ t, |x t| ≤ M` (`SeqBounded`).
* Transversality (no-Ponzi) condition: `q t * b t → 0`.
* Intertemporal budget constraint: `b 0 = Σ_{k≥1} q k * s k`, stated with `HasSum`
  (the series converges and its sum is `b 0`).

## Implementation notes (deviations from the literature)

* Deterministic: `a`, `s`, `b` are real sequences, no uncertainty (unlike [Boh95]).
* Linear law of motion: the interest rate does not depend on the debt level.
* Ratios to GDP, with a single factor `a = (1 + r)/(1 + g)`; which empirical `r` and `g`
  this factor corresponds to is outside the formalization.
* Transversality is a property of the sequence `q t * b t`; it is not derived from
  household optimization or an equilibrium condition.

## References

* [HF86] J. D. Hamilton and M. A. Flavin, "On the Limitations of Government Borrowing:
  A Framework for Empirical Testing", American Economic Review 76(4), 1986, 808-819.
* [Boh95] H. Bohn, "The Sustainability of Budget Deficits in a Stochastic Economy",
  Journal of Money, Credit and Banking 27(1), 1995, 257-271.
* [Esc10] J. Escolano, "A Practical Guide to Public Debt Dynamics, Fiscal Sustainability,
  and Cyclical Adjustment of Budgetary Aggregates", IMF Technical Notes and Manuals 10/02, 2010.
* [Bla19] O. Blanchard, "Public Debt and Low Interest Rates", American Economic Review 109(4),
  2019, 1197-1229.

## Tags

government debt, fiscal sustainability, transversality condition, no-Ponzi condition,
intertemporal budget constraint, interest rate-growth differential
-/

@[expose] public section


namespace DebtDynamics

open Filter Topology

/-! ## T1: present-value identity -/

/-- **T1 (present-value identity).** If `a > 0`, then for every `t`,
`q t * b t = b 0 - Σ_{k=1}^{t} q k * s k`.

The present value of period-`t` debt equals initial debt minus the present value of
the surpluses of periods `1, …, t`. An accounting identity, whatever the sign of `r - g`.

第 `t` 期の債務の現在価値は、初期債務から第1〜`t` 期の黒字の現在価値を引いたものに等しい。

Literature: the standard accumulation identity behind the intertemporal budget
constraint, e.g. [HF86], [Esc10]. -/
theorem T1_pv_identity {a : ℝ} (ha : 0 < a) {s b : ℕ → ℝ} (hb : IsDebtPath a s b) (t : ℕ) :
    discount a t * b t = b 0 - ∑ k ∈ Finset.Icc 1 t, discount a k * s k := by
  exact pv_identity ha hb t

/-! ## T2: interest rate above the growth rate (`a > 1`) -/

/-- **T2, summability.** If `a > 1` and the surplus ratio is bounded, the present value of
surpluses `Σ_{k≥1} a^(-k) * s k` converges (absolutely). This makes condition (iii) of
`T2_tfae` meaningful.

`a > 1` で黒字比率が有界なら、黒字の現在価値の級数は収束する。 -/
theorem T2_summable {a : ℝ} (ha : 1 < a) {s : ℕ → ℝ} (hs : SeqBounded s) :
    Summable (fun k : ℕ => discount a (k + 1) * s (k + 1)) := by
  obtain ⟨M, hM⟩ := hs
  rw [discount_eq_var]
  exact summable_pv ha (fun _ => le_rfl) hM

/-- **T2 (`r > g`): three equivalent conditions.** If `a > 1` and the surplus ratio is
bounded, the following are equivalent for a debt path `b`:
* (i) the debt ratio is bounded;
* (ii) the transversality (no-Ponzi) condition `q t * b t → 0`;
* (iii) the intertemporal budget constraint `b 0 = Σ_{k≥1} a^(-k) * s k`
  (written with the index shifted by one, as `HasSum`).

So when `r > g` transversality is not an extra assumption: it says the same thing as
"the debt ratio does not explode", and it pins down today's debt as the present value
of future surpluses.

`r > g` では、(i) 債務比率が有界であること、(ii) 横断性条件、(iii) 異時点間の予算制約の三つは同値である。

Literature: (ii) ⇔ (iii) is the classical equivalence between the no-Ponzi condition and the
intertemporal budget constraint ([HF86], [Esc10]). The equivalence with (i) under
`r > g` and bounded surpluses is elementary but is usually left implicit.

Deviation: surpluses are assumed bounded; [Boh95] works with stochastic discounting. -/
theorem T2_tfae {a : ℝ} (ha : 1 < a) {s b : ℕ → ℝ} (hs : SeqBounded s)
    (hb : IsDebtPath a s b) :
    List.TFAE
      [ SeqBounded b,
        Tendsto (fun t => discount a t * b t) atTop (𝓝 0),
        HasSum (fun k : ℕ => discount a (k + 1) * s (k + 1)) (b 0) ] := by
  rw [discount_eq_var]
  exact tfae_var ha (fun _ => le_rfl) hs hb

/-- **T2 (`r > g`): divergence otherwise.** Under the assumptions of `T2_tfae`, if the debt
ratio is not bounded then `|b t| → ∞`. With `r > g` there is no middle ground: unless
initial debt equals the present value of future surpluses, the debt ratio explodes
(upwards or downwards).

`r > g` では、有界でない債務比率は必ず発散する。 -/
theorem T2_diverge {a : ℝ} (ha : 1 < a) {s b : ℕ → ℝ} (hs : SeqBounded s)
    (hb : IsDebtPath a s b) (hnb : ¬ SeqBounded b) :
    Tendsto (fun t => |b t|) atTop atTop := by
  exact tendsto_abs_atTop_var ha (fun _ => le_rfl) hs hb hnb

/-! ## T3: interest rate below the growth rate (`0 < a < 1`), constant surplus -/

/-- **T3 (i) (`r < g`, constant surplus): convergence.** If `0 < a < 1` and the surplus ratio
is a constant `c`, then from any initial debt the debt ratio converges to
`b* = -c / (1 - a)`; in particular it is bounded. A permanent constant deficit (`c < 0`)
leads to a finite positive debt ratio.

`r < g` で黒字が一定なら、どの初期債務からでも債務比率は `-c / (1 - a)` に収束する。

Literature: the convergence of the debt ratio under `r < g` is the starting point of the
discussion in [Bla19].

Deviation: the surplus is constant over time. -/
theorem T3_converge {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {c : ℝ} {b : ℕ → ℝ}
    (hb : IsDebtPath a (fun _ => c) b) :
    Tendsto b atTop (𝓝 (-c / (1 - a))) ∧ SeqBounded b := by
  exact ⟨const_surplus_tendsto ha0 ha1 hb, const_surplus_bounded ha0 ha1 hb⟩

/-- **T3 (ii) (`r < g`, constant surplus): transversality fails on every path.** If moreover
`c ≠ 0`, then for every initial debt, `q t * b t` does not tend to `0`.

With `r < g` the debt ratio stays bounded, yet the discount factor `a^(-t)` grows, so
transversality fails. Imposing transversality therefore cannot select a value of
today's debt: no choice of `b 0` satisfies it.

`r < g` では債務比率は有界なのに、横断性条件はどの初期債務についても成り立たない。
横断性条件を課して今日の債務の価値を決める議論は使えない。

Deviation: the surplus is constant and nonzero. -/
theorem T3_no_transversality {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {c : ℝ} (hc : c ≠ 0)
    {b : ℕ → ℝ} (hb : IsDebtPath a (fun _ => c) b) :
    ¬ Tendsto (fun t => discount a t * b t) atTop (𝓝 0) := by
  exact const_surplus_no_transversality ha0 ha1 hc hb

/-! ## T4: interest rate equal to the growth rate (`a = 1`) -/

/-- **T4 (`r = g`): debt is cumulated deficits.** If `a = 1`, then
`b t = b 0 - Σ_{k=1}^{t} s k`.

`r = g` では、債務比率の変化は黒字の単純な累積に等しい。 -/
theorem T4_formula {s b : ℕ → ℝ} (hb : IsDebtPath 1 s b) (t : ℕ) :
    b t = b 0 - ∑ k ∈ Finset.Icc 1 t, s k := by
  exact equal_rate_formula hb t

/-- **T4 (`r = g`): boundedness.** If `a = 1`, the debt ratio is bounded if and only if the
partial sums `t ↦ Σ_{k=1}^{t} s k` of the surpluses are bounded: surpluses and deficits
must offset each other in the long run.

`r = g` では、債務比率が有界であることと、黒字の累積が有界であることは同値である。 -/
theorem T4_bounded_iff {s b : ℕ → ℝ} (hb : IsDebtPath 1 s b) :
    SeqBounded b ↔ SeqBounded (fun t => ∑ k ∈ Finset.Icc 1 t, s k) := by
  exact equal_rate_bounded_iff hb

/-! ## Extensions: time-varying factor `a t` -/

/-- **T1' (present-value identity, time-varying factor).** If `a t > 0` for all `t`, then
`q t * b t = b 0 - Σ_{k=1}^{t} q k * s k` with `q t = 1 / (a 0 ⋯ a (t-1))`.

`a` が毎期変わっても、現在価値の恒等式は成り立つ。 -/
theorem T1var_pv_identity {a : ℕ → ℝ} (ha : ∀ t, 0 < a t) {s b : ℕ → ℝ}
    (hb : IsDebtPathVar a s b) (t : ℕ) :
    discountVar a t * b t = b 0 - ∑ k ∈ Finset.Icc 1 t, discountVar a k * s k := by
  exact pv_identity_var ha hb t

/-- **T2' (uniformly `r > g`, time-varying factor): three equivalent conditions.** If there is
`c > 1` with `a t ≥ c` for all `t` and the surplus ratio is bounded, then boundedness,
transversality and the intertemporal budget constraint are equivalent, as in `T2_tfae`.
No upper bound on `a t` is assumed.

一様に `r > g`（`a t ≥ c > 1`）なら、時間依存の場合も `T2_tfae` と同じ同値が成り立つ。

Deviation: the case `a t > 1` with `a t → 1` (non-uniform `r > g`) is not covered. -/
theorem T2var_tfae {a : ℕ → ℝ} {c : ℝ} (hc : 1 < c) (ha : ∀ t, c ≤ a t) {s b : ℕ → ℝ}
    (hs : SeqBounded s) (hb : IsDebtPathVar a s b) :
    List.TFAE
      [ SeqBounded b,
        Tendsto (fun t => discountVar a t * b t) atTop (𝓝 0),
        HasSum (fun k : ℕ => discountVar a (k + 1) * s (k + 1)) (b 0) ] := by
  exact tfae_var hc ha hs hb

/-- **T2' (uniformly `r > g`, time-varying factor): divergence otherwise.** Under the
assumptions of `T2var_tfae`, an unbounded debt path satisfies `|b t| → ∞`.

一様に `r > g` なら、有界でない債務比率は発散する。 -/
theorem T2var_diverge {a : ℕ → ℝ} {c : ℝ} (hc : 1 < c) (ha : ∀ t, c ≤ a t) {s b : ℕ → ℝ}
    (hs : SeqBounded s) (hb : IsDebtPathVar a s b) (hnb : ¬ SeqBounded b) :
    Tendsto (fun t => |b t|) atTop atTop := by
  exact tendsto_abs_atTop_var hc ha hs hb hnb

end DebtDynamics
