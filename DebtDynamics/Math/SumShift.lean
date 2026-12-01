module

public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Shifting the index of a finite sum

`Σ_{k=1}^{t} g k = Σ_{k=0}^{t-1} g (k+1)`.
-/

@[expose] public section


namespace DebtDynamics

/-- `Σ_{k ∈ [1, t]} g k = Σ_{k ∈ [0, t)} g (k + 1)`. -/
theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, g k = ∑ k ∈ Finset.range t, g (k + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

end DebtDynamics
