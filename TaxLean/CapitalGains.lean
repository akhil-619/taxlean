import TaxLean.Theorems

/-!
# Equity capital gains under the new regime (ss. 196, 198, 156)

Scope (kept deliberately narrow so every number is defensible):
* Resident individual, new regime (s.202).
* `o` = ordinary (slab-rate) income, `s` = short-term gains on STT-paid listed
  equity (s.196: 20%), `l` = long-term gains on STT-paid listed equity
  (s.198: 12.5% on the part above ₹1,25,000). All in rupees.
* Assume `o ≥ ₹4,00,000`, so the basic-exemption shortfall rules in
  s.196(2) / s.198(3) never apply, and `o + s + l ≤ ₹50,00,000`, so there is
  no surcharge.

Rebate, s.156(2)-(3): total income `o + s + l` decides whether the rebate
(up to ₹60,000, with marginal relief above ₹12 lakh) applies, but s.156(3)
caps it at the income-tax "as per the rates provided in section 202(1)",
i.e. at the slab tax on `o`.

s.156(2)(b) compares "the income-tax payable on such total income" with the
income above ₹12 lakh. Whether that phrase includes the special-rate tax on
capital gains is not settled by the text, so both readings are modelled:
`Reading.inclSpecial` and `Reading.slabOnly`.
-/

namespace TaxLean

inductive Reading where
  | inclSpecial  -- "income-tax payable" includes tax on capital gains
  | slabOnly     -- it means only the slab-rate tax
  deriving DecidableEq, Repr

/-- s.196 (20%) + s.198 (12.5% above ₹1,25,000), in micro-rupees. -/
def cgSpecialTax (s l : Nat) : Nat :=
  s * 200000 + (l - 125000) * 125000

/-- Rebate under s.156(2)-(3), in micro-rupees. -/
def cgRebate (r : Reading) (o s l : Nat) : Nat :=
  let normal := newSlabTax o
  let t := o + s + l
  if t ≤ 1200000 then min normal (60000 * rupee)
  else
    let payable := match r with
      | .inclSpecial => normal + cgSpecialTax s l
      | .slabOnly => normal
    let excess := (t - 1200000) * rupee
    if excess < payable then min (payable - excess) normal else 0

/-- Final tax in whole rupees (after 4% cess and ₹10 rounding, s.516). -/
def cgTaxRupees (r : Reading) (o s l : Nat) : Nat :=
  let tax := newSlabTax o + cgSpecialTax s l - cgRebate r o s l
  roundToTenRupees (tax + tax * 4 / 100) / rupee

/-- Sanity: with no capital gains the model agrees with the main engine
at every income from ₹4L to ₹50L in steps of ₹10,000 (both readings). -/
theorem cg_agrees_with_engine :
    ((List.range 461).map (fun k => 400000 + k * 10000)).all
      (fun o => cgTaxRupees .inclSpecial o 0 0 == taxRupees .newResident o &&
                cgTaxRupees .slabOnly o 0 0 == taxRupees .newResident o) = true := by
  decide +kernel

/-! ## Finding 1: the ₹12 lakh "zero tax" doesn't cover capital gains -/

/-- ₹12L of salary: ₹0. ₹10L of salary + ₹2L of short-term equity gains
(same total income): ₹41,600. The rebate wipes out the slab tax but cannot
touch the 20% tax on the gains (s.156(3)). -/
theorem twelve_lakh_with_stcg :
    cgTaxRupees .inclSpecial 1200000 0 0 = 0 ∧
    cgTaxRupees .inclSpecial 1000000 200000 0 = 41600 ∧
    cgTaxRupees .slabOnly 1000000 200000 0 = 41600 := by
  decide +kernel

/-! ## Finding 2: "tax-free" long-term gains that cost ₹62,400 -/

/-- Salary of exactly ₹12L plus long-term equity gains of `l`, where
₹60,000 ≤ `l` ≤ ₹1,25,000. The gains themselves are below the ₹1,25,000
threshold, so s.198 charges them nothing, but they push total income over
₹12 lakh, the marginal relief runs out, and the full slab tax of ₹60,000
(+ cess) becomes payable: **₹62,400**, under both readings. -/
theorem taxfree_ltcg_costs_62400 (r : Reading) {l : Nat}
    (h1 : 60000 ≤ l) (h2 : l ≤ 125000) :
    cgTaxRupees r 1200000 0 l = 62400 := by
  have hs : cgSpecialTax 0 l = 0 := by unfold cgSpecialTax; omega
  have hn : newSlabTax 1200000 = 60000 * rupee := by decide
  have hr : cgRebate r 1200000 0 l = 0 := by
    unfold cgRebate
    simp only [hs, hn]
    cases r <;> simp only [Nat.add_zero] <;> rw [if_neg (by omega), if_neg (by unfold rupee; omega)]
  unfold cgTaxRupees
  simp only [hs, hn, hr]
  decide

/-- The two ends of that range, concretely. -/
theorem ltcg_examples :
    cgTaxRupees .inclSpecial 1200000 0 0 = 0 ∧
    cgTaxRupees .inclSpecial 1200000 0 30000 = 31200 ∧
    cgTaxRupees .inclSpecial 1200000 0 60000 = 62400 ∧
    cgTaxRupees .inclSpecial 1200000 0 125000 = 62400 := by
  decide +kernel

/-! ## Finding 3: an unclear phrase in s.156(2)(b) is worth ₹31,200 -/

/-- Salary ₹11L + short-term equity gains ₹1.5L (total ₹12.5L). If
"income-tax payable" in s.156(2)(b) includes the tax on the gains, the person
pays ₹52,000; if it means slab tax only, ₹83,200. The text doesn't say which. -/
theorem reading_matters :
    cgTaxRupees .inclSpecial 1100000 150000 0 = 52000 ∧
    cgTaxRupees .slabOnly 1100000 150000 0 = 83200 := by
  decide +kernel

end TaxLean
