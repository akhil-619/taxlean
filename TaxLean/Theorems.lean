import TaxLean.Monotone

/-!
# Headline theorems

Plain-English statements of what is machine-checked about the encoded model.
Amounts in `taxRupees` are whole rupees; `i` is total income in rupees.
These are facts about the model in `Model.lean`, whose legal readings are
cited in `SOURCES.md`. Not tax advice.
-/

namespace TaxLean

/-! ## 1. Tax never falls when income rises -/

/-- For every category, more income never means less tax payable. -/
theorem tax_monotone (c : Category) {a b : Nat} (h : a ≤ b) :
    taxRupees c a ≤ taxRupees c b :=
  taxRupees_mono c h

/-! ## 2. Cess -/

/-- Health and Education Cess is 4% of income-tax plus surcharge. -/
theorem cess_four_percent (c : Category) (i : Nat) :
    cess c i = grossTax c i * 4 / 100 := rfl

theorem total_is_tax_plus_cess (c : Category) (i : Nat) :
    totalBeforeRounding c i = grossTax c i + grossTax c i * 4 / 100 := rfl

/-! ## 3. Zero-tax thresholds -/

private theorem taxRupees_of_grossTax_zero (c : Category) {i : Nat}
    (h : grossTax c i = 0) : taxRupees c i = 0 := by
  unfold taxRupees taxPayable totalBeforeRounding cess
  rw [h]
  decide

/-- New regime, resident: no tax at all up to ₹12 lakh (s.156(2)(a) rebate). -/
theorem zero_tax_newResident_upto_12L {i : Nat} (h : i ≤ 1200000) :
    taxRupees .newResident i = 0 := by
  apply taxRupees_of_grossTax_zero
  rw [grossTax_eq_taxAfterRebate_upto_50L _ (by omega), taxAfterRebate_newResident, if_pos h]

/-- Old regime, resident below 60: no tax up to ₹5 lakh (s.156(1) rebate). -/
theorem zero_tax_oldResidentBelow60_upto_5L {i : Nat} (h : i ≤ 500000) :
    taxRupees .oldResidentBelow60 i = 0 := by
  apply taxRupees_of_grossTax_zero
  rw [grossTax_eq_taxAfterRebate_upto_50L _ (by omega), taxAfterRebate_oldResidentBelow60,
    if_pos h]

/-- Old regime, resident 60 to 80: no tax up to ₹5 lakh. -/
theorem zero_tax_oldResidentSenior_upto_5L {i : Nat} (h : i ≤ 500000) :
    taxRupees .oldResidentSenior i = 0 := by
  apply taxRupees_of_grossTax_zero
  rw [grossTax_eq_taxAfterRebate_upto_50L _ (by omega), taxAfterRebate_oldResidentSenior,
    if_pos h]

/-- Old regime, resident 80 or over: no tax up to ₹5 lakh. -/
theorem zero_tax_oldResidentSuperSenior_upto_5L {i : Nat} (h : i ≤ 500000) :
    taxRupees .oldResidentSuperSenior i = 0 := by
  apply taxRupees_of_grossTax_zero
  rw [grossTax_eq_taxAfterRebate_upto_50L _ (by omega), taxAfterRebate_oldResidentSuperSenior,
    if_pos h]

/-- Non-residents get no rebate: at ₹12 lakh a new-regime non-resident pays
₹62,400 where a resident pays nothing. -/
theorem nonResident_no_rebate_at_12L :
    taxRupees .newResident 1200000 = 0 ∧ taxRupees .newNonResident 1200000 = 62400 := by
  decide

/-! ## 4. Earning more, paying more than the extra income

### 4a. The old-regime ₹5 lakh cliff (no marginal relief on the s.156(1) rebate) -/

/-- Old regime, resident below 60: at ₹5,00,000 tax is ₹0; at ₹5,00,001 it is
₹13,000. One extra rupee of income costs ₹13,000 of tax. -/
theorem cliff_oldResidentBelow60_at_5L :
    taxRupees .oldResidentBelow60 500000 = 0 ∧
    taxRupees .oldResidentBelow60 500001 = 13000 := by
  decide

/-- …and the cliff is not a single point: every income above ₹5 lakh pays at
least ₹13,000. -/
theorem oldResidentBelow60_above_5L {i : Nat} (h : 500000 < i) :
    13000 ≤ taxRupees .oldResidentBelow60 i := by
  have h1 : taxRupees .oldResidentBelow60 500001 = 13000 := by decide
  rw [← h1]
  exact tax_monotone _ (by omega)

/-- Old regime, resident 60 to 80: ₹0 at ₹5,00,000, ₹10,400 at ₹5,00,001. -/
theorem cliff_oldResidentSenior_at_5L :
    taxRupees .oldResidentSenior 500000 = 0 ∧
    taxRupees .oldResidentSenior 500001 = 10400 := by
  decide

theorem oldResidentSenior_above_5L {i : Nat} (h : 500000 < i) :
    10400 ≤ taxRupees .oldResidentSenior i := by
  have h1 : taxRupees .oldResidentSenior 500001 = 10400 := by decide
  rw [← h1]
  exact tax_monotone _ (by omega)

/-- Residents aged 80 or over have no cliff: their basic exemption is already
₹5 lakh, so slab tax just above ₹5 lakh is tiny. -/
theorem no_cliff_oldResidentSuperSenior_at_5L :
    taxRupees .oldResidentSuperSenior 500001 = 0 ∧
    taxRupees .oldResidentSuperSenior 510000 = 2080 := by
  decide

/-- The same cliffs stated at a valid input: total income is rounded to the
nearest ₹10 under s.516, so the first income above ₹5 lakh is ₹5,00,010. -/
theorem cliff_at_5L_after_rounding :
    taxRupees .oldResidentBelow60 500000 = 0 ∧
    taxRupees .oldResidentBelow60 500010 = 13000 ∧
    taxRupees .oldResidentSenior 500010 = 10400 ∧
    taxRupees .oldResidentSuperSenior 500010 = 0 := by
  decide

/-! ### 4b. New regime, just above ₹12 lakh: marginal relief + cess = 104% -/

/-- Between ₹12 lakh and ₹12.7 lakh, s.156(2)(b) marginal relief makes the
income-tax exactly equal to the income above ₹12 lakh. -/
theorem newResident_marginal_relief_zone {i : Nat}
    (h1 : 1200000 < i) (h2 : i ≤ 1270000) :
    grossTax .newResident i = (i - 1200000) * rupee := by
  rw [grossTax_eq_taxAfterRebate_upto_50L _ (by omega), taxAfterRebate_newResident,
    if_neg (by omega)]
  apply Nat.min_eq_right
  unfold newSlabTax band rupee
  omega

/-- …so, after the 4% cess, every extra rupee earned in that zone costs ₹1.04:
the total before rounding is 104% of the income above ₹12 lakh. -/
theorem newResident_pays_104_percent_of_excess {i : Nat}
    (h1 : 1200000 < i) (h2 : i ≤ 1270000) :
    totalBeforeRounding .newResident i =
      (i - 1200000) * rupee + (i - 1200000) * rupee * 4 / 100 := by
  rw [total_is_tax_plus_cess, newResident_marginal_relief_zone h1 h2]

/-- Concretely: earning ₹70,000 more than ₹12 lakh costs ₹72,800 in tax. -/
theorem newResident_12L_to_12_7L :
    taxRupees .newResident 1200000 = 0 ∧ taxRupees .newResident 1270000 = 72800 := by
  decide

/-! ### 4c. Surcharge thresholds: marginal relief + cess = 104% again -/

/-- New regime, ₹50L → ₹50.1L: ₹10,000 more income, ₹10,400 more tax. -/
theorem newResident_surcharge_50L :
    taxRupees .newResident 5010000 = taxRupees .newResident 5000000 + 10400 := by
  decide

/-- New regime, ₹1cr → ₹1.01cr: ₹1,00,000 more income, ₹1,04,000 more tax. -/
theorem newResident_surcharge_1cr :
    taxRupees .newResident 10100000 = taxRupees .newResident 10000000 + 104000 := by
  decide

/-- New regime, ₹2cr → ₹2.01cr (the new regime's last surcharge threshold:
its surcharge stops at 25%): ₹1,00,000 more income, ₹1,04,000 more tax. -/
theorem newResident_surcharge_2cr :
    taxRupees .newResident 20100000 = taxRupees .newResident 20000000 + 104000 := by
  decide

/-- Old regime, ₹5cr → ₹5.01cr (37% surcharge band, old regime only):
₹1,00,000 more income, ₹1,04,000 more tax. -/
theorem oldResidentBelow60_surcharge_5cr :
    taxRupees .oldResidentBelow60 50100000 = taxRupees .oldResidentBelow60 50000000 + 104000 := by
  decide

end TaxLean
