module

public import DebtDynamics.Math.SeqBounded
public import DebtDynamics.Math.SumShift
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Government debt-ratio dynamics: definitions

Discrete time `t = 0, 1, 2, …`.
* `b t`: government debt as a ratio to GDP (negative means net assets).
* `s t`: primary surplus as a ratio to GDP in period `t` (negative means deficit).
* `a = (1 + r) / (1 + g)`: the factor by which debt grows through interest, `1 + r`, divided by
  the factor by which GDP grows, `1 + g` (`r` is the interest rate, `g` the growth rate).

The debt ratio follows `b (t+1) = a * b t - s (t+1)`. The discount factor is
`q t = a ^ (-t)`, so `q t * b t` is the present value of period-`t` debt.

時間は離散である。`b t` は債務残高の対 GDP 比、`s t` はプライマリー黒字の対 GDP 比を表す。
`a = (1 + r) / (1 + g)` は、債務が利子で増える倍率 `1 + r` を、GDP が増える倍率 `1 + g` で割った値である。
債務比率は `b (t+1) = a * b t - s (t+1)` に従う。
割引因子は `q t = a ^ (-t)` であり、`q t * b t` は第 `t` 期の債務の現在価値を表す。
-/

@[expose] public section


namespace DebtDynamics

/-- The debt path `b` satisfies the law of motion `b (t+1) = a * b t - s (t+1)` in every period,
given the factor `a = (1 + r) / (1 + g)` and the primary surplus ratios `s`.
The initial debt `b 0` is free. (`s 0` never enters.)

債務比率の経路 `b` が、`a = (1 + r) / (1 + g)` と黒字比率 `s` のもとで推移式
`b (t+1) = a * b t - s (t+1)` を毎期満たすことを表す。初期債務 `b 0` は自由に与えられる。 -/
def IsDebtPath (a : ℝ) (s b : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, b (t + 1) = a * b t - s (t + 1)

/-- The discount factor `q t = a ^ (-t)`: it converts a period-`t` value into a period-0
present value. It decreases in `t` when `a > 1` (`r > g`) and increases when `a < 1` (`r < g`).

割引因子 `q t = a ^ (-t)` を表す。第 `t` 期の値を第0期の現在価値に引き直す係数である。 -/
noncomputable def discount (a : ℝ) (t : ℕ) : ℝ := (a ^ t)⁻¹

/-- Law of motion with a time-varying factor
`a t = (1 + r_t) / (1 + g_t)` (the factor from period `t` to `t+1`):
`b (t+1) = a t * b t - s (t+1)`.

`a` が時間に依存する場合の推移式を表す。 -/
def IsDebtPathVar (a s b : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, b (t + 1) = a t * b t - s (t + 1)

/-- The time-varying discount factor `q t = 1 / (a 0 * a 1 * ⋯ * a (t-1))`, with `q 0 = 1`.

時間に依存する割引因子 `q t = 1 / (a 0 ⋯ a (t-1))`。 -/
noncomputable def discountVar (a : ℕ → ℝ) (t : ℕ) : ℝ := (∏ i ∈ Finset.range t, a i)⁻¹

/-! ## The constant case as a special case of the time-varying one -/

theorem isDebtPath_iff_var {a : ℝ} {s b : ℕ → ℝ} :
    IsDebtPath a s b ↔ IsDebtPathVar (fun _ => a) s b := Iff.rfl

theorem discount_eq_var (a : ℝ) : discount a = discountVar (fun _ => a) := by
  funext t
  simp [discount, discountVar, Finset.prod_const, Finset.card_range]

/-! ## Basic facts about the discount factor -/

section
variable {a : ℕ → ℝ}

theorem prod_range_pos (ha : ∀ t, 0 < a t) (t : ℕ) : 0 < ∏ i ∈ Finset.range t, a i :=
  Finset.prod_pos fun i _ => ha i

theorem discountVar_pos (ha : ∀ t, 0 < a t) (t : ℕ) : 0 < discountVar a t :=
  inv_pos.mpr (prod_range_pos ha t)

theorem discountVar_zero : discountVar a 0 = 1 := by simp [discountVar]

/-- `q (t+1) * a t = q t`. -/
theorem discountVar_succ_mul (ha : ∀ t, 0 < a t) (t : ℕ) :
    discountVar a (t + 1) * a t = discountVar a t := by
  unfold discountVar
  rw [Finset.prod_range_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (ha t).ne', mul_one]

/-- `(a 0 ⋯ a (t-1)) * q t = 1`. -/
theorem prod_mul_discountVar (ha : ∀ t, 0 < a t) (t : ℕ) :
    (∏ i ∈ Finset.range t, a i) * discountVar a t = 1 :=
  mul_inv_cancel₀ (prod_range_pos ha t).ne'

end

end DebtDynamics
