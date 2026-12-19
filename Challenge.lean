module

public import DebtDynamics.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.TFAE

/-!
# Challenge: the main statements, without proofs

This file contains only the statements of the main theorems, each proved by `sorry`.
Together with the definition files below, it contains the statements without proofs. `lake comparator` (see `comparator.json`) checks that
`DebtDynamics.MainTheorems` proves exactly these statements, using only the axioms
`propext`, `Quot.sound` and `Classical.choice`, and that the proofs are accepted by the kernel.
The definitions used here (`IsDebtPath`, `discount`, `IsDebtPathVar`, `discountVar`,
`SeqBounded`) are in `DebtDynamics/Defs.lean` and `DebtDynamics/Math/SeqBounded.lean`.
Explanations and references are in the docstrings of `DebtDynamics.MainTheorems`.

このファイルには、主要定理の主張だけを置いた（証明はすべて sorry である）。主張（証明を除いたもの）は、
このファイルと定義のファイルにある。証明が同じ主張を標準の公理だけで示していることは、`lake comparator` が照合する。
-/

@[expose] public section


namespace DebtDynamics

open Filter Topology

theorem T1_pv_identity {a : ℝ} (ha : 0 < a) {s b : ℕ → ℝ} (hb : IsDebtPath a s b) (t : ℕ) :
    discount a t * b t = b 0 - ∑ k ∈ Finset.Icc 1 t, discount a k * s k := by
  sorry

theorem T2_summable {a : ℝ} (ha : 1 < a) {s : ℕ → ℝ} (hs : SeqBounded s) :
    Summable (fun k : ℕ => discount a (k + 1) * s (k + 1)) := by
  sorry

theorem T2_tfae {a : ℝ} (ha : 1 < a) {s b : ℕ → ℝ} (hs : SeqBounded s)
    (hb : IsDebtPath a s b) :
    List.TFAE
      [ SeqBounded b,
        Tendsto (fun t => discount a t * b t) atTop (𝓝 0),
        HasSum (fun k : ℕ => discount a (k + 1) * s (k + 1)) (b 0) ] := by
  sorry

theorem T2_diverge {a : ℝ} (ha : 1 < a) {s b : ℕ → ℝ} (hs : SeqBounded s)
    (hb : IsDebtPath a s b) (hnb : ¬ SeqBounded b) :
    Tendsto (fun t => |b t|) atTop atTop := by
  sorry

theorem T3_converge {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {c : ℝ} {b : ℕ → ℝ}
    (hb : IsDebtPath a (fun _ => c) b) :
    Tendsto b atTop (𝓝 (-c / (1 - a))) ∧ SeqBounded b := by
  sorry

theorem T3_no_transversality {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {c : ℝ} (hc : c ≠ 0)
    {b : ℕ → ℝ} (hb : IsDebtPath a (fun _ => c) b) :
    ¬ Tendsto (fun t => discount a t * b t) atTop (𝓝 0) := by
  sorry

theorem T4_formula {s b : ℕ → ℝ} (hb : IsDebtPath 1 s b) (t : ℕ) :
    b t = b 0 - ∑ k ∈ Finset.Icc 1 t, s k := by
  sorry

theorem T4_bounded_iff {s b : ℕ → ℝ} (hb : IsDebtPath 1 s b) :
    SeqBounded b ↔ SeqBounded (fun t => ∑ k ∈ Finset.Icc 1 t, s k) := by
  sorry

theorem T1var_pv_identity {a : ℕ → ℝ} (ha : ∀ t, 0 < a t) {s b : ℕ → ℝ}
    (hb : IsDebtPathVar a s b) (t : ℕ) :
    discountVar a t * b t = b 0 - ∑ k ∈ Finset.Icc 1 t, discountVar a k * s k := by
  sorry

theorem T2var_tfae {a : ℕ → ℝ} {c : ℝ} (hc : 1 < c) (ha : ∀ t, c ≤ a t) {s b : ℕ → ℝ}
    (hs : SeqBounded s) (hb : IsDebtPathVar a s b) :
    List.TFAE
      [ SeqBounded b,
        Tendsto (fun t => discountVar a t * b t) atTop (𝓝 0),
        HasSum (fun k : ℕ => discountVar a (k + 1) * s (k + 1)) (b 0) ] := by
  sorry

theorem T2var_diverge {a : ℕ → ℝ} {c : ℝ} (hc : 1 < c) (ha : ∀ t, c ≤ a t) {s b : ℕ → ℝ}
    (hs : SeqBounded s) (hb : IsDebtPathVar a s b) (hnb : ¬ SeqBounded b) :
    Tendsto (fun t => |b t|) atTop atTop := by
  sorry

end DebtDynamics
