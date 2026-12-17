import TaxLean.Surcharge

/-!
# Monotonicity of the whole computation

Final result: `taxPayable_mono` / `taxRupees_mono` — for every category, the
amount payable never decreases when total income increases.
-/

namespace TaxLean

/-! ## Old regime above ₹50 lakh (generic over the basic exemption `e`) -/

section OldGeneric

variable (c : Category) (e : Nat) (he : e = 250000 ∨ e = 300000 ∨ e = 500000)
  (hslab : ∀ i, slabTax c i = oldSlabTax e i)
  (hsur : ∀ i t, surcharge c i t = surchargeOld c i t)

include he hslab hsur in
theorem old_piece10_eq_piece15 :
    piece10 (oldSlabTax e) 10000000 = piece15 (oldSlabTax e) 10000000 := by
  rw [← grossTax_old_piece10 c e he hslab hsur (i := 10000000) (by omega) (Nat.le_refl _),
      ← grossTax_old_piece15 c e he hslab hsur (i := 10000000) (Nat.le_refl _) (by omega)]

include he hslab hsur in
theorem old_piece15_eq_piece25 :
    piece15 (oldSlabTax e) 20000000 = piece25 (oldSlabTax e) 20000000 := by
  rw [← grossTax_old_piece15 c e he hslab hsur (i := 20000000) (by omega) (Nat.le_refl _),
      ← grossTax_old_piece25 c e he hslab hsur (i := 20000000) (Nat.le_refl _) (by omega)]

include he hslab hsur in
theorem old_piece25_eq_piece37 :
    piece25 (oldSlabTax e) 50000000 = piece37 (oldSlabTax e) 50000000 := by
  rw [← grossTax_old_piece25 c e he hslab hsur (i := 50000000) (by omega) (Nat.le_refl _),
      ← grossTax_old_piece37 c e he hslab hsur (i := 50000000) (Nat.le_refl _)]

include he hslab hsur in
theorem grossTax_old_step (i : Nat) (h5 : 5000000 ≤ i) :
    grossTax c i ≤ grossTax c (i + 1) := by
  have hm : Mono (oldSlabTax e) := oldSlabTax_mono e
  have P10 := @grossTax_old_piece10 c e he hslab hsur
  have P15 := @grossTax_old_piece15 c e he hslab hsur
  have P25 := @grossTax_old_piece25 c e he hslab hsur
  have P37 := @grossTax_old_piece37 c e he hslab hsur
  by_cases hi10 : i + 1 ≤ 10000000
  · rw [P10 h5 (by omega), P10 (by omega) hi10]
    exact piece10_mono hm (by omega : i ≤ i + 1)
  · by_cases hi10' : i = 10000000
    · subst hi10'
      rw [P10 (by omega) (Nat.le_refl _), P15 (by omega) (by omega),
        old_piece10_eq_piece15 c e he hslab hsur]
      exact piece15_mono hm (by omega : 10000000 ≤ 10000000 + 1)
    · by_cases hi20 : i + 1 ≤ 20000000
      · rw [P15 (by omega) (by omega), P15 (by omega) hi20]
        exact piece15_mono hm (by omega : i ≤ i + 1)
      · by_cases hi20' : i = 20000000
        · subst hi20'
          rw [P15 (by omega) (Nat.le_refl _), P25 (by omega) (by omega),
            old_piece15_eq_piece25 c e he hslab hsur]
          exact piece25_mono hm (by omega : 20000000 ≤ 20000000 + 1)
        · by_cases hi50 : i + 1 ≤ 50000000
          · rw [P25 (by omega) (by omega), P25 (by omega) hi50]
            exact piece25_mono hm (by omega : i ≤ i + 1)
          · by_cases hi50' : i = 50000000
            · subst hi50'
              rw [P25 (by omega) (Nat.le_refl _), P37 (by omega),
                old_piece25_eq_piece37 c e he hslab hsur]
              exact piece37_mono hm (by omega : 50000000 ≤ 50000000 + 1)
            · rw [P37 (by omega), P37 (by omega)]
              exact piece37_mono hm (by omega : i ≤ i + 1)

end OldGeneric

/-- Gross tax (income-tax after rebate + surcharge) is non-decreasing above ₹50L,
for every category. -/
theorem grossTax_mono_above (c : Category) {a b : Nat} (ha : 5000000 ≤ a) (hab : a ≤ b) :
    grossTax c a ≤ grossTax c b := by
  cases c
  · exact grossTax_newResident_mono_above ha hab
  · exact grossTax_newNonResident_mono_above ha hab
  · exact mono_of_step (f := grossTax .oldResidentBelow60) (n := 5000000)
      (grossTax_old_step .oldResidentBelow60 250000 (Or.inl rfl) (fun _ => rfl) (fun _ _ => rfl))
      ha hab
  · exact mono_of_step (f := grossTax .oldResidentSenior) (n := 5000000)
      (grossTax_old_step .oldResidentSenior 300000 (Or.inr (Or.inl rfl)) (fun _ => rfl)
        (fun _ _ => rfl)) ha hab
  · exact mono_of_step (f := grossTax .oldResidentSuperSenior) (n := 5000000)
      (grossTax_old_step .oldResidentSuperSenior 500000 (Or.inr (Or.inr rfl)) (fun _ => rfl)
        (fun _ _ => rfl)) ha hab
  · exact mono_of_step (f := grossTax .oldNonResident) (n := 5000000)
      (grossTax_old_step .oldNonResident 250000 (Or.inl rfl) (fun _ => rfl) (fun _ _ => rfl))
      ha hab

/-! ## Up to ₹50 lakh there is no surcharge -/

theorem surcharge_zero_upto_50L (c : Category) {i : Nat} (h : i ≤ 5000000) (t : Nat) :
    surcharge c i t = 0 := by
  cases c <;> simp [surcharge, surchargeNew, surchargeOld, h]

theorem grossTax_eq_taxAfterRebate_upto_50L (c : Category) {i : Nat} (h : i ≤ 5000000) :
    grossTax c i = taxAfterRebate c i := by
  unfold grossTax
  dsimp only
  rw [surcharge_zero_upto_50L c h, Nat.add_zero]

/-- **Gross tax is non-decreasing in income, for every category.** -/
theorem grossTax_mono (c : Category) : Mono (grossTax c) := by
  intro a b hab
  by_cases hb : b ≤ 5000000
  · rw [grossTax_eq_taxAfterRebate_upto_50L c (Nat.le_trans hab hb),
      grossTax_eq_taxAfterRebate_upto_50L c hb]
    exact taxAfterRebate_mono c hab
  · by_cases ha : 5000000 ≤ a
    · exact grossTax_mono_above c ha hab
    · have h1 : grossTax c a ≤ grossTax c 5000000 := by
        rw [grossTax_eq_taxAfterRebate_upto_50L c (by omega),
          grossTax_eq_taxAfterRebate_upto_50L c (Nat.le_refl _)]
        exact taxAfterRebate_mono c (by omega)
      exact Nat.le_trans h1 (grossTax_mono_above c (Nat.le_refl _) (by omega))

/-! ## Cess, rounding and the final amount -/

theorem totalBeforeRounding_mono (c : Category) : Mono (totalBeforeRounding c) := by
  intro a b hab
  have h := grossTax_mono c hab
  unfold totalBeforeRounding cess
  omega

theorem roundToTenRupees_mono : Mono roundToTenRupees := by
  intro a b h
  unfold roundToTenRupees
  split <;> split <;> omega

/-- **Headline: the amount payable never decreases when income increases**
(every category, every income level). -/
theorem taxPayable_mono (c : Category) : Mono (taxPayable c) := by
  intro a b h
  exact roundToTenRupees_mono (totalBeforeRounding_mono c h)

theorem taxRupees_mono (c : Category) : Mono (taxRupees c) := by
  intro a b h
  exact Nat.div_le_div_right (taxPayable_mono c h)

end TaxLean
