module

public import DebtDynamics.Identity

/-!
# Interest rate equal to the growth rate (T4)

With `a = 1` every discount factor is `1`, so the identity (T1) reads
`b t = b 0 - Σ_{k=1}^{t} s k`.

金利と成長率が等しい場合（T4）を扱う。

`a = 1` では割引因子がすべて1なので、恒等式（T1）がそのまま
`b t = b 0 - Σ_{k=1}^{t} s k` になる。
-/

@[expose] public section


namespace DebtDynamics

section
variable {s b : ℕ → ℝ}

theorem equal_rate_formula (hb : IsDebtPath 1 s b) (t : ℕ) :
    b t = b 0 - ∑ k ∈ Finset.Icc 1 t, s k := by
  simpa [discount] using pv_identity one_pos hb t

theorem equal_rate_bounded_iff (hb : IsDebtPath 1 s b) :
    SeqBounded b ↔ SeqBounded (fun t => ∑ k ∈ Finset.Icc 1 t, s k) := by
  constructor
  · intro h
    have h' := h.const_sub (b 0)
    have e : (fun t => b 0 - b t) = (fun t => ∑ k ∈ Finset.Icc 1 t, s k) :=
      funext fun t => by rw [equal_rate_formula hb t, sub_sub_cancel]
    rwa [e] at h'
  · intro h
    have h' := h.const_sub (b 0)
    have e : (fun t => b 0 - ∑ k ∈ Finset.Icc 1 t, s k) = b :=
      funext fun t => (equal_rate_formula hb t).symm
    rwa [e] at h'

end

end DebtDynamics
