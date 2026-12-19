module

public import DebtDynamics.Defs

/-!
# The present-value identity (T1 / T1')

`q t * b t = b 0 - Σ_{k=1}^{t} q k * s k`: an accounting identity, valid whatever the sign of `r - g`.

現在価値の恒等式を示す。これは `r` と `g` の大小によらない会計恒等式である。
-/

@[expose] public section


namespace DebtDynamics

/-- Present-value identity, time-varying factor. -/
theorem pv_identity_var {a : ℕ → ℝ} (ha : ∀ t, 0 < a t) {s b : ℕ → ℝ}
    (hb : IsDebtPathVar a s b) (t : ℕ) :
    discountVar a t * b t = b 0 - ∑ k ∈ Finset.Icc 1 t, discountVar a k * s k := by
  induction t with
  | zero => simp [discountVar_zero]
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (by omega), hb t, mul_sub, ← mul_assoc,
      discountVar_succ_mul ha, ih]
    rw [sub_sub]

/-- The identity with the sum written over `range`: `q t * b t = b 0 - Σ_{k<t} q (k+1) * s (k+1)`. -/
theorem pv_identity_var_range {a : ℕ → ℝ} (ha : ∀ t, 0 < a t) {s b : ℕ → ℝ}
    (hb : IsDebtPathVar a s b) (t : ℕ) :
    discountVar a t * b t =
      b 0 - ∑ k ∈ Finset.range t, discountVar a (k + 1) * s (k + 1) := by
  rw [pv_identity_var ha hb t, sum_Icc_one_eq_sum_range]

/-- Present-value identity, constant factor `a > 0`. -/
theorem pv_identity {a : ℝ} (ha : 0 < a) {s b : ℕ → ℝ} (hb : IsDebtPath a s b) (t : ℕ) :
    discount a t * b t = b 0 - ∑ k ∈ Finset.Icc 1 t, discount a k * s k := by
  rw [discount_eq_var]
  exact pv_identity_var (fun _ => ha) hb t

end DebtDynamics
