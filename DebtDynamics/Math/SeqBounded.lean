module

public import Mathlib.Basic.Real.Basic

/-!
# Bounded real sequences

A real sequence `x : ℕ → ℝ` is *bounded* if there is a constant `M` with `|x t| ≤ M` for all `t`.

実数列 `x` が有界であるとは、ある定数 `M` があって、すべての `t` で `|x t| ≤ M` となることをいう。
-/

@[expose] public section


namespace DebtDynamics

/-- A real sequence `x` is bounded: there is `M` with `|x t| ≤ M` for every `t`.

実数列 `x` が有界であることを表す。すなわち、ある `M` があって、すべての `t` で `|x t| ≤ M` が成り立つ。 -/
def SeqBounded (x : ℕ → ℝ) : Prop := ∃ M : ℝ, ∀ t, |x t| ≤ M

/-- A constant minus a bounded sequence is bounded. -/
theorem SeqBounded.const_sub {x : ℕ → ℝ} (h : SeqBounded x) (k : ℝ) :
    SeqBounded (fun t => k - x t) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨|k| + M, fun t => ?_⟩
  calc |k - x t| ≤ |k| + |x t| := abs_sub _ _
    _ ≤ |k| + M := add_le_add le_rfl (hM t)

/-- Any bound of a sequence is nonnegative. -/
theorem SeqBounded.bound_nonneg {x : ℕ → ℝ} {M : ℝ} (hM : ∀ t, |x t| ≤ M) : 0 ≤ M :=
  (abs_nonneg _).trans (hM 0)

end DebtDynamics
