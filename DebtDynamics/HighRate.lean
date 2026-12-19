module

public import DebtDynamics.Identity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.TFAE
public import Mathlib.Tactic.Linarith

/-!
# Interest rate uniformly above the growth rate (T2 / T2')

Assume `a t ≥ c` for all `t`, for some `c > 1`, and `|s t| ≤ M`.
Outline of the proof:
1. `q t ≤ c^(-t)`, so the present value of surpluses `S = Σ_{k≥1} q k * s k` converges absolutely.
2. By the identity (T1'), `q t * b t → b 0 - S`.
3. Hence the transversality condition `q t * b t → 0` is equivalent to `b 0 = S`.
4. If `b` is bounded by `B`, then `|q t * b t| ≤ B c^(-t) → 0`.
5. Conversely, if transversality holds, it also holds for the path restarted at period `t`, so
   `b t` equals the present value (seen from `t`) of later surpluses and
   `|b t| ≤ Σ_j M c^(-(j+1))`, a bound independent of `t`.
6. If `b` is unbounded, then `b 0 - S ≠ 0` and `|b t| ≥ c^t * |q t * b t| → ∞`.

金利が成長率を一様に上回る場合を扱う。証明の流れは次のとおりである。
1. `q t ≤ c^(-t)` から、黒字の現在価値の級数 `S = Σ_{k≥1} q k * s k` は絶対収束する。
2. 恒等式（T1'）から `q t * b t → b 0 - S`。
3. よって横断性条件 `q t * b t → 0` と `b 0 = S` は同値である。
4. 有界なら `|q t * b t| ≤ B c^(-t) → 0` が成り立つ。
5. 逆に横断性条件が成り立つなら、第 `t` 期から始まる経路にも横断性条件が成り立つ。したがって
   `b t = Σ_{j≥1}（第 t 期から見た割引因子）* s (t+j)` であり、`|b t| ≤ Σ M c^(-(j+1))`（`t` によらない）が成り立つ。
6. 有界でなければ `b 0 - S ≠ 0` であり、`|b t| ≥ c^t * |q t * b t| → ∞` となる。
-/

@[expose] public section


namespace DebtDynamics

open Filter Topology

section
variable {a : ℕ → ℝ} {c : ℝ}

theorem pos_of_ge (hc : 1 < c) (ha : ∀ t, c ≤ a t) : ∀ t, 0 < a t :=
  fun t => lt_of_lt_of_le (zero_lt_one.trans hc) (ha t)

theorem pow_le_prod (hc : 1 < c) (ha : ∀ t, c ≤ a t) (t : ℕ) :
    c ^ t ≤ ∏ i ∈ Finset.range t, a i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (ha t) (zero_lt_one.trans hc).le
      (prod_range_pos (pos_of_ge hc ha) t).le

theorem inv_nonneg_of_one_lt (hc : 1 < c) : 0 ≤ c⁻¹ :=
  inv_nonneg.mpr (zero_lt_one.trans hc).le

theorem inv_lt_one_of_one_lt (hc : 1 < c) : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc

/-- `q t ≤ c^(-t)`. -/
theorem discountVar_le (hc : 1 < c) (ha : ∀ t, c ≤ a t) (t : ℕ) :
    discountVar a t ≤ c⁻¹ ^ t := by
  rw [inv_pow]
  exact inv_anti₀ (pow_pos (zero_lt_one.trans hc) t) (pow_le_prod hc ha t)

/-- The dominating geometric series `Σ M * c^(-(k+1))` converges. -/
theorem summable_bound (hc : 1 < c) (M : ℝ) :
    Summable (fun k : ℕ => M * c⁻¹ ^ (k + 1)) := by
  simp_rw [pow_succ]
  exact ((summable_geometric_of_lt_one (inv_nonneg_of_one_lt hc)
    (inv_lt_one_of_one_lt hc)).mul_right c⁻¹).mul_left M

theorem term_bound (hc : 1 < c) (ha : ∀ t, c ≤ a t) {s : ℕ → ℝ} {M : ℝ}
    (hM : ∀ t, |s t| ≤ M) (k : ℕ) :
    ‖discountVar a (k + 1) * s (k + 1)‖ ≤ M * c⁻¹ ^ (k + 1) := by
  have hq := discountVar_pos (pos_of_ge hc ha) (k + 1)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq, mul_comm]
  exact mul_le_mul (hM _) (discountVar_le hc ha _) hq.le (SeqBounded.bound_nonneg hM)

/-- The present value of surpluses converges. -/
theorem summable_pv (hc : 1 < c) (ha : ∀ t, c ≤ a t) {s : ℕ → ℝ} {M : ℝ}
    (hM : ∀ t, |s t| ≤ M) :
    Summable (fun k : ℕ => discountVar a (k + 1) * s (k + 1)) :=
  Summable.of_norm_bounded (summable_bound hc M) (term_bound hc ha hM)

/-- `q t * b t → b 0 - Σ_{k≥1} q k * s k`. -/
theorem tendsto_pv (hc : 1 < c) (ha : ∀ t, c ≤ a t) {s b : ℕ → ℝ} {M : ℝ}
    (hM : ∀ t, |s t| ≤ M) (hb : IsDebtPathVar a s b) :
    Tendsto (fun t => discountVar a t * b t) atTop
      (𝓝 (b 0 - ∑' k : ℕ, discountVar a (k + 1) * s (k + 1))) := by
  have h := ((summable_pv hc ha hM).hasSum.tendsto_sum_nat).const_sub (b 0)
  exact h.congr fun t => (pv_identity_var_range (pos_of_ge hc ha) hb t).symm

/-- Transversality is equivalent to the intertemporal budget constraint. -/
theorem transversality_iff_hasSum (hc : 1 < c) (ha : ∀ t, c ≤ a t) {s b : ℕ → ℝ} {M : ℝ}
    (hM : ∀ t, |s t| ≤ M) (hb : IsDebtPathVar a s b) :
    Tendsto (fun t => discountVar a t * b t) atTop (𝓝 0) ↔
      HasSum (fun k : ℕ => discountVar a (k + 1) * s (k + 1)) (b 0) := by
  have hT := tendsto_pv hc ha hM hb
  constructor
  · intro h0
    have h1 := tendsto_nhds_unique hT h0
    rw [(summable_pv hc ha hM).hasSum_iff]
    linarith
  · intro h
    rw [h.tsum_eq, sub_self] at hT
    exact hT

/-- A value given by the present-value series is bounded by a constant independent of the path. -/
theorem abs_le_of_hasSum (hc : 1 < c) (ha : ∀ t, c ≤ a t) {s : ℕ → ℝ} {M x : ℝ}
    (hM : ∀ t, |s t| ≤ M) (h : HasSum (fun k : ℕ => discountVar a (k + 1) * s (k + 1)) x) :
    |x| ≤ ∑' k : ℕ, M * c⁻¹ ^ (k + 1) := by
  rw [← h.tsum_eq, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (summable_bound hc M).hasSum (term_bound hc ha hM)

/-- A bounded debt path satisfies transversality. -/
theorem transversality_of_bounded (hc : 1 < c) (ha : ∀ t, c ≤ a t) {b : ℕ → ℝ}
    (hbd : SeqBounded b) :
    Tendsto (fun t => discountVar a t * b t) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hbd
  have hr : Tendsto (fun t : ℕ => B * c⁻¹ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg_of_one_lt hc)
      (inv_lt_one_of_one_lt hc)).const_mul B
  refine squeeze_zero_norm (fun t => ?_) hr
  have hq := discountVar_pos (pos_of_ge hc ha) t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq, mul_comm]
  exact mul_le_mul (hB t) (discountVar_le hc ha t) hq.le (SeqBounded.bound_nonneg hB)

/-- The discount factor seen from period `t`: `q'_j = (a 0 ⋯ a (t-1)) * q (t+j)`. -/
theorem discountVar_shift (ha : ∀ t, 0 < a t) (t j : ℕ) :
    discountVar (fun i => a (t + i)) j = (∏ i ∈ Finset.range t, a i) * discountVar a (t + j) := by
  unfold discountVar
  rw [Finset.prod_range_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (prod_range_pos ha t).ne',
    one_mul]

/-- A debt path satisfying transversality is bounded. -/
theorem bounded_of_transversality (hc : 1 < c) (ha : ∀ t, c ≤ a t) {s b : ℕ → ℝ} {M : ℝ}
    (hM : ∀ t, |s t| ≤ M) (hb : IsDebtPathVar a s b)
    (h0 : Tendsto (fun t => discountVar a t * b t) atTop (𝓝 0)) :
    SeqBounded b := by
  refine ⟨∑' k : ℕ, M * c⁻¹ ^ (k + 1), fun t => ?_⟩
  -- 第 `t` 期から始まる経路を考える。
  have ha' : ∀ j, c ≤ a (t + j) := fun j => ha (t + j)
  have hM' : ∀ j, |s (t + j)| ≤ M := fun j => hM (t + j)
  have hb' : IsDebtPathVar (fun j => a (t + j)) (fun j => s (t + j)) (fun j => b (t + j)) :=
    fun j => hb (t + j)
  have hshift : Tendsto (fun j : ℕ => t + j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left j t) tendsto_id
  have h1 : Tendsto (fun j => discountVar a (t + j) * b (t + j)) atTop (𝓝 0) :=
    h0.comp hshift
  have h2 := h1.const_mul (∏ i ∈ Finset.range t, a i)
  rw [mul_zero] at h2
  have h3 : Tendsto (fun j => discountVar (fun i => a (t + i)) j * b (t + j)) atTop (𝓝 0) := by
    refine h2.congr fun j => ?_
    rw [discountVar_shift (pos_of_ge hc ha), mul_assoc]
  have h4 := (transversality_iff_hasSum hc ha' hM' hb').mp h3
  exact abs_le_of_hasSum hc ha' hM' h4

/-- The three conditions are equivalent (time-varying factor). -/
theorem tfae_var (hc : 1 < c) (ha : ∀ t, c ≤ a t) {s b : ℕ → ℝ} (hs : SeqBounded s)
    (hb : IsDebtPathVar a s b) :
    List.TFAE
      [ SeqBounded b,
        Tendsto (fun t => discountVar a t * b t) atTop (𝓝 0),
        HasSum (fun k : ℕ => discountVar a (k + 1) * s (k + 1)) (b 0) ] := by
  obtain ⟨M, hM⟩ := hs
  tfae_have 1 → 2 := transversality_of_bounded hc ha
  tfae_have 2 → 3 := (transversality_iff_hasSum hc ha hM hb).mp
  tfae_have 3 → 1 := fun h =>
    bounded_of_transversality hc ha hM hb ((transversality_iff_hasSum hc ha hM hb).mpr h)
  tfae_finish

/-- An unbounded path diverges: `|b t| → ∞` (time-varying factor). -/
theorem tendsto_abs_atTop_var (hc : 1 < c) (ha : ∀ t, c ≤ a t) {s b : ℕ → ℝ}
    (hs : SeqBounded s) (hb : IsDebtPathVar a s b) (hnb : ¬ SeqBounded b) :
    Tendsto (fun t => |b t|) atTop atTop := by
  obtain ⟨M, hM⟩ := hs
  obtain ⟨L, hLdef⟩ : ∃ L, L = b 0 - ∑' k : ℕ, discountVar a (k + 1) * s (k + 1) := ⟨_, rfl⟩
  have hT := tendsto_pv hc ha hM hb
  rw [← hLdef] at hT
  have hL0 : L ≠ 0 := by
    intro h0
    rw [h0] at hT
    exact hnb (bounded_of_transversality hc ha hM hb hT)
  have hLpos : 0 < |L| := abs_pos.mpr hL0
  have hpos : 0 < |L| / 2 := half_pos hLpos
  have hev : ∀ᶠ t in atTop, |L| / 2 < |discountVar a t * b t| :=
    hT.abs.eventually (lt_mem_nhds (half_lt_self hLpos))
  have hcpow : Tendsto (fun t : ℕ => c ^ t * (|L| / 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const hpos
  refine tendsto_atTop_mono' atTop ?_ hcpow
  filter_upwards [hev] with t ht
  have hpos' := pos_of_ge hc ha
  have hbt : |b t| = (∏ i ∈ Finset.range t, a i) * |discountVar a t * b t| := by
    rw [abs_mul, abs_of_pos (discountVar_pos hpos' t), ← mul_assoc,
      prod_mul_discountVar hpos', one_mul]
  rw [hbt]
  exact mul_le_mul (pow_le_prod hc ha t) ht.le hpos.le (prod_range_pos hpos' t).le

end

end DebtDynamics
