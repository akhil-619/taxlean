import TaxLean.Model

namespace TaxLean

/-- A function on natural numbers is monotone. (Core Lean has no `Monotone`
for arbitrary relations without Mathlib.) -/
def Mono (f : Nat → Nat) : Prop := ∀ {a b : Nat}, a ≤ b → f a ≤ f b

theorem band_mono (lo hi : Nat) : Mono (band lo hi) := by
  intro a b h
  unfold band
  omega

theorem newSlabTax_le_12L {i : Nat} (h : i ≤ 1200000) :
    newSlabTax i ≤ 60000 * rupee := by
  unfold newSlabTax band rupee
  omega

theorem oldSlabTax_le_5L (e : Nat) (he : e = 250000 ∨ e = 300000 ∨ e = 500000)
    {i : Nat} (h : i ≤ 500000) : oldSlabTax e i ≤ 12500 * rupee := by
  rcases he with rfl | rfl | rfl <;> (unfold oldSlabTax band rupee; omega)

theorem newSlabTax_le_excess_above_50L {i : Nat} (h : 5000000 < i) :
    newSlabTax i ≤ (i - 1200000) * rupee := by
  unfold newSlabTax band rupee
  omega

theorem newSlabTax_mono : Mono newSlabTax := by
  intro a b h
  unfold newSlabTax band
  omega

theorem oldSlabTax_mono (e : Nat) : Mono (oldSlabTax e) := by
  intro a b h
  unfold oldSlabTax band
  omega

theorem slabTax_mono (c : Category) : Mono (slabTax c) := by
  intro a b h
  cases c <;> simp only [slabTax]
  · exact newSlabTax_mono h
  · exact newSlabTax_mono h
  · exact oldSlabTax_mono 250000 h
  · exact oldSlabTax_mono 300000 h
  · exact oldSlabTax_mono 500000 h
  · exact oldSlabTax_mono 250000 h

theorem taxAfterRebate_newResident (i : Nat) :
    taxAfterRebate .newResident i =
      if i ≤ 1200000 then 0
      else min (newSlabTax i) ((i - 1200000) * rupee) := by
  unfold taxAfterRebate rebate slabTax
  by_cases h : i ≤ 1200000
  · have hs := newSlabTax_le_12L h
    simp only [if_pos h, Nat.min_eq_left hs]
    omega
  · simp only [if_neg h]
    by_cases h2 : newSlabTax i > (i - 1200000) * rupee
    · simp only [if_pos h2]
      have hle : (i - 1200000) * rupee ≤ newSlabTax i := Nat.le_of_lt h2
      simp only [Nat.min_eq_right hle]
      omega
    · have hle : newSlabTax i ≤ (i - 1200000) * rupee := Nat.le_of_not_gt h2
      simp only [if_neg h2, Nat.min_eq_left hle]
      omega

theorem taxAfterRebate_newNonResident (i : Nat) :
    taxAfterRebate .newNonResident i = newSlabTax i := by
  simp [taxAfterRebate, rebate, slabTax]

theorem taxAfterRebate_oldResidentBelow60 (i : Nat) :
    taxAfterRebate .oldResidentBelow60 i =
      if i ≤ 500000 then 0 else oldSlabTax 250000 i := by
  unfold taxAfterRebate rebate slabTax
  by_cases h : i ≤ 500000
  · have hs := oldSlabTax_le_5L 250000 (Or.inl rfl) h
    simp only [if_pos h, Nat.min_eq_left hs]
    omega
  · simp only [if_neg h, Nat.sub_zero]

theorem taxAfterRebate_oldResidentSenior (i : Nat) :
    taxAfterRebate .oldResidentSenior i =
      if i ≤ 500000 then 0 else oldSlabTax 300000 i := by
  unfold taxAfterRebate rebate slabTax
  by_cases h : i ≤ 500000
  · have hs := oldSlabTax_le_5L 300000 (Or.inr (Or.inl rfl)) h
    simp only [if_pos h, Nat.min_eq_left hs]
    omega
  · simp only [if_neg h, Nat.sub_zero]

theorem taxAfterRebate_oldResidentSuperSenior (i : Nat) :
    taxAfterRebate .oldResidentSuperSenior i =
      if i ≤ 500000 then 0 else oldSlabTax 500000 i := by
  unfold taxAfterRebate rebate slabTax
  by_cases h : i ≤ 500000
  · have hs := oldSlabTax_le_5L 500000 (Or.inr (Or.inr rfl)) h
    simp only [if_pos h, Nat.min_eq_left hs]
    omega
  · simp only [if_neg h, Nat.sub_zero]

theorem taxAfterRebate_oldNonResident (i : Nat) :
    taxAfterRebate .oldNonResident i = oldSlabTax 250000 i := by
  simp [taxAfterRebate, rebate, slabTax]

theorem taxAfterRebate_eq_slabTax_of_gt_50L (c : Category) {i : Nat} (h : 5000000 < i) :
    taxAfterRebate c i = slabTax c i := by
  cases c
  · rw [taxAfterRebate_newResident]
    have hnot : ¬ i ≤ 1200000 := by omega
    rw [if_neg hnot, Nat.min_eq_left (newSlabTax_le_excess_above_50L h)]
    rfl
  · rw [taxAfterRebate_newNonResident]; rfl
  · rw [taxAfterRebate_oldResidentBelow60, if_neg (by omega : ¬ i ≤ 500000)]; rfl
  · rw [taxAfterRebate_oldResidentSenior, if_neg (by omega : ¬ i ≤ 500000)]; rfl
  · rw [taxAfterRebate_oldResidentSuperSenior, if_neg (by omega : ¬ i ≤ 500000)]; rfl
  · rw [taxAfterRebate_oldNonResident]; rfl

theorem taxAfterRebate_mono (c : Category) : Mono (taxAfterRebate c) := by
  intro a b h
  cases c
  · rw [taxAfterRebate_newResident, taxAfterRebate_newResident]
    by_cases ha : a ≤ 1200000
    · rw [if_pos ha]
      split <;> omega
    · rw [if_neg ha]
      by_cases hb : b ≤ 1200000
      · omega
      · rw [if_neg hb]
        have hs : newSlabTax a ≤ newSlabTax b := newSlabTax_mono h
        have he : (a - 1200000) * rupee ≤ (b - 1200000) * rupee := by unfold rupee; omega
        omega
  · rw [taxAfterRebate_newNonResident, taxAfterRebate_newNonResident]
    exact newSlabTax_mono h
  · rw [taxAfterRebate_oldResidentBelow60, taxAfterRebate_oldResidentBelow60]
    by_cases ha : a ≤ 500000
    · rw [if_pos ha]; split <;> omega
    · rw [if_neg ha]
      by_cases hb : b ≤ 500000
      · omega
      · rw [if_neg hb]
        exact oldSlabTax_mono 250000 h
  · rw [taxAfterRebate_oldResidentSenior, taxAfterRebate_oldResidentSenior]
    by_cases ha : a ≤ 500000
    · rw [if_pos ha]; split <;> omega
    · rw [if_neg ha]
      by_cases hb : b ≤ 500000
      · omega
      · rw [if_neg hb]
        exact oldSlabTax_mono 300000 h
  · rw [taxAfterRebate_oldResidentSuperSenior, taxAfterRebate_oldResidentSuperSenior]
    by_cases ha : a ≤ 500000
    · rw [if_pos ha]; split <;> omega
    · rw [if_neg ha]
      by_cases hb : b ≤ 500000
      · omega
      · rw [if_neg hb]
        exact oldSlabTax_mono 500000 h
  · rw [taxAfterRebate_oldNonResident, taxAfterRebate_oldNonResident]
    exact oldSlabTax_mono 250000 h

end TaxLean
