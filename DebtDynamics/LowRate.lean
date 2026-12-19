module

public import DebtDynamics.Identity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Interest rate below the growth rate, constant surplus (T3)

With `0 < a < 1` and `s t = c`, the steady state is `b* = -c / (1 - a)` and
`b t = b* + a^t * (b 0 - b*)`, which gives convergence and boundedness.
Moreover `q t * b t = a^(-t) * b* + (b 0 - b*)`; if `c ≠ 0` then `b* ≠ 0` and
`a^(-t) → ∞`, so `q t * b t` does not tend to `0`.

金利が成長率を下回り、黒字が一定の場合（T3）を扱う。

`0 < a < 1`、`s t = c`（一定）のとき、定常値 `b* = -c / (1 - a)` を使うと
`b t = b* + a^t * (b 0 - b*)` となる。ここから収束と有界性が従う。
さらに `q t * b t = a^(-t) * b* + (b 0 - b*)` なので、`b* ≠ 0`（`c ≠ 0`）なら
`a^(-t) → ∞` により `q t * b t` は0に収束しない。
-/

@[expose] public section


namespace DebtDynamics

open Filter Topology

section
variable {a c : ℝ} {b : ℕ → ℝ}

/-- Closed form with a constant surplus: `b t = b* + a^t * (b 0 - b*)`, `b* = -c / (1 - a)`. -/
theorem const_surplus_formula (ha1 : a ≠ 1) (hb : IsDebtPath a (fun _ => c) b) (t : ℕ) :
    b t = -c / (1 - a) + a ^ t * (b 0 - -c / (1 - a)) := by
  have h1a : (1 - a) ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  have hx : -c / (1 - a) * (1 - a) = -c := div_mul_cancel₀ _ h1a
  have hb' : ∀ t, b (t + 1) = a * b t - c := hb
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hb' t, ih, pow_succ]
    linear_combination (-1 : ℝ) * hx

theorem const_surplus_tendsto (ha0 : 0 < a) (ha1 : a < 1) (hb : IsDebtPath a (fun _ => c) b) :
    Tendsto b atTop (𝓝 (-c / (1 - a))) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).mul_const
    (b 0 - -c / (1 - a))).const_add (-c / (1 - a))
  rw [zero_mul, add_zero] at h
  exact h.congr fun t => (const_surplus_formula ha1.ne hb t).symm

theorem const_surplus_bounded (ha0 : 0 < a) (ha1 : a < 1) (hb : IsDebtPath a (fun _ => c) b) :
    SeqBounded b := by
  refine ⟨|-c / (1 - a)| + |b 0 - -c / (1 - a)|, fun t => ?_⟩
  rw [const_surplus_formula ha1.ne hb t]
  calc _ ≤ |-c / (1 - a)| + |a ^ t * (b 0 - -c / (1 - a))| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg ha0.le t)]
      exact add_le_add le_rfl
        (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha0.le ha1.le))

theorem const_surplus_no_transversality (ha0 : 0 < a) (ha1 : a < 1) (hc : c ≠ 0)
    (hb : IsDebtPath a (fun _ => c) b) :
    ¬ Tendsto (fun t => discount a t * b t) atTop (𝓝 0) := by
  intro h
  have hX : -c / (1 - a) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (sub_ne_zero.mpr ha1.ne')
  have h2 := (h.sub_const (b 0 - -c / (1 - a))).div_const (-c / (1 - a))
  have hinf : Tendsto (fun t : ℕ => a⁻¹ ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ ha0).mpr ha1)
  refine not_tendsto_nhds_of_tendsto_atTop hinf _ (h2.congr fun t => ?_)
  have hat : a ^ t ≠ 0 := pow_ne_zero t ha0.ne'
  rw [const_surplus_formula ha1.ne hb t, inv_pow]
  unfold discount
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hat, one_mul, add_sub_cancel_right, mul_div_assoc,
    div_self hX, mul_one]

end

end DebtDynamics
