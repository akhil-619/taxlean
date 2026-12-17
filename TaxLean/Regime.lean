import TaxLean.Theorems

/-!
# Old vs new regime: how many deductions make the old regime worth it?

Model. A resident individual has income `i` under the new regime (s.202),
where most deductions are not allowed. Under the old regime the same person
can claim extra deductions/exemptions worth `d` in total (Chapter VIII-type
deductions, HRA, the extra standard deduction difference, and so on), so their
old-regime total income is `i - d`.

`oldNoWorse c i d` says: with deductions `d`, the old regime (category `c`)
costs no more than the new regime. `breakEven c i` is the smallest such `d`.

Everything here is about the encoded slab/rebate/surcharge/cess model
(`Model.lean`); special-rate income (capital gains etc.) is not included.
Not tax advice.
-/

namespace TaxLean

/-- Old regime with deductions `d` costs no more than the new regime. -/
def oldNoWorse (c : Category) (i d : Nat) : Bool :=
  decide (taxRupees c (i - d) ≤ taxRupees .newResident i)

/-- More deductions never make the old regime worse. -/
theorem oldNoWorse_mono (c : Category) {i d e : Nat} (hde : d ≤ e)
    (h : oldNoWorse c i d = true) : oldNoWorse c i e = true := by
  unfold oldNoWorse at *
  have h' := of_decide_eq_true h
  exact decide_eq_true (Nat.le_trans (tax_monotone c (by omega)) h')

/-- …equivalently, if the old regime loses at `d`, it also loses at every smaller `d`. -/
theorem oldWorse_below (c : Category) {i d e : Nat} (hed : e ≤ d)
    (h : oldNoWorse c i d = false) : oldNoWorse c i e = false := by
  cases he : oldNoWorse c i e
  · rfl
  · have := oldNoWorse_mono c hed he
    rw [this] at h
    exact h

/-- Up to ₹12 lakh the new regime is always at least as good: it costs ₹0. -/
theorem new_regime_free_upto_12L (c : Category) {i d : Nat} (h : i ≤ 1200000) :
    taxRupees .newResident i ≤ taxRupees c (i - d) := by
  rw [zero_tax_newResident_upto_12L h]
  exact Nat.zero_le _

/-- Binary search for the least `d ∈ [lo, hi]` with `oldNoWorse`,
assuming `oldNoWorse c i hi`. -/
def bsearch (c : Category) (i : Nat) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if oldNoWorse c i mid then bsearch c i fuel lo mid else bsearch c i fuel (mid + 1) hi
    else hi

/-- Smallest extra deduction at which the old regime is no worse than the new.
(`d = i` always works, since the old regime then has zero income.) -/
def breakEven (c : Category) (i : Nat) : Nat := bsearch c i 64 0 i

/-- What a break-even claim means, checkable for any concrete income:
at `d` the old regime is no worse, and with ₹1 less it is strictly worse.
(By `oldWorse_below`, it is then strictly worse for every smaller `d`.) -/
def isBreakEven (c : Category) (i d : Nat) : Bool :=
  oldNoWorse c i d && (d == 0 || !oldNoWorse c i (d - 1))

/-- A verified break-even point is exactly minimal. -/
theorem isBreakEven_spec (c : Category) {i d : Nat} (h : isBreakEven c i d = true) :
    oldNoWorse c i d = true ∧ ∀ e, e < d → oldNoWorse c i e = false := by
  unfold isBreakEven at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  refine ⟨h.1, fun e he => ?_⟩
  rcases h.2 with h0 | h1
  · omega
  · exact oldWorse_below c (by omega) h1

end TaxLean
