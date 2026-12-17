/-!
# Income-tax computation, India, tax year 2026-27 (FY 2026-27)

Machine-readable model of the income-tax payable by an *individual* on ordinary
(slab-rate) total income under the Income-tax Act, 2025, as amended by the
Finance Act, 2026 (Act No. 4 of 2026, assented 30 March 2026; checked against the e-Gazette text).

Sources for each rule are recorded in `SOURCES.md`. Section numbers below refer
to the Income-tax Act, 2025 unless stated otherwise.

## Units

All money amounts are in **micro-rupees**: 1 rupee = `1_000_000` units.
Working in micro-rupees keeps every percentage in the Act (5%, 10%, 15%, 20%,
25%, 30%) an exact integer multiplication: `r%` of `d` rupees is `d * r * 10000`
micro-rupees. The only division in the model is the final rounding to a
multiple of ₹10 under section 516.

## Scope and assumptions

* Taxpayer is an individual; `Category` covers the six cases that matter for
  the slab computation: new-regime resident / non-resident, old-regime resident
  below 60 / 60 to 80 / 80 or more, and old-regime non-resident.
* `i` is **total income** in rupees, after all deductions and exemptions, and
  already rounded to the nearest ₹10 as section 516 requires for total income.
* Only ordinary slab-rate income is modelled. Special-rate incomes (capital
  gains under ss. 196-198, winnings under s. 194, etc.) are out of scope.
* Agricultural income is not modelled.
* Rebate under s. 156 and marginal relief are modelled as the Act states them.
  Surcharge marginal relief uses the formula in section 3 / Paragraph F of the
  Finance Act, 2026: tax plus surcharge on income above a threshold shall not
  exceed tax plus surcharge at the threshold plus the income above the
  threshold.
-/

namespace TaxLean

/-- Micro-rupees per rupee. -/
def rupee : Nat := 1_000_000

/-- The six individual categories relevant to the slab computation. -/
inductive Category where
  | newResident
  | newNonResident
  | oldResidentBelow60
  | oldResidentSenior          -- 60 years or more, less than 80
  | oldResidentSuperSenior     -- 80 years or more
  | oldNonResident
  deriving DecidableEq, Repr

/-- Amount of income falling in the band `[lo, hi]`, in rupees
(saturating subtraction: zero when `i < lo`). -/
def band (lo hi i : Nat) : Nat := min i hi - lo

/-- Slab tax under the new regime, section 202(1) (all individuals).
In micro-rupees. -/
def newSlabTax (i : Nat) : Nat :=
  (band 400000 800000 i * 5
    + band 800000 1200000 i * 10
    + band 1200000 1600000 i * 15
    + band 1600000 2000000 i * 20
    + band 2000000 2400000 i * 25
    + (i - 2400000) * 30) * 10000

/-- Slab tax under the old regime with basic exemption `e`, Paragraph A of
Part I-B of the First Schedule to the Finance Act, 2026 (rates for tax year
2026-27). In micro-rupees. -/
def oldSlabTax (e : Nat) (i : Nat) : Nat :=
  (band e 500000 i * 5
    + band 500000 1000000 i * 20
    + (i - 1000000) * 30) * 10000

/-- Slab income-tax before rebate, surcharge and cess. In micro-rupees. -/
def slabTax : Category → Nat → Nat
  | .newResident => newSlabTax
  | .newNonResident => newSlabTax
  | .oldResidentBelow60 => oldSlabTax 250000
  | .oldResidentSenior => oldSlabTax 300000
  | .oldResidentSuperSenior => oldSlabTax 500000
  | .oldNonResident => oldSlabTax 250000

/-- Rebate under section 156, given slab tax `s` on total income `i`.
In micro-rupees. -/
def rebate (c : Category) (i s : Nat) : Nat :=
  match c with
  | .newResident =>
      if i ≤ 1200000 then min s (60000 * rupee)
      else if s > (i - 1200000) * rupee then
        s - (i - 1200000) * rupee
      else 0
  | .newNonResident => 0
  | .oldResidentBelow60 =>
      if i ≤ 500000 then min s (12500 * rupee) else 0
  | .oldResidentSenior =>
      if i ≤ 500000 then min s (12500 * rupee) else 0
  | .oldResidentSuperSenior =>
      if i ≤ 500000 then min s (12500 * rupee) else 0
  | .oldNonResident => 0

/-- Income-tax after rebate under section 156. In micro-rupees. -/
def taxAfterRebate (c : Category) (i : Nat) : Nat :=
  let s := slabTax c i
  s - rebate c i s

/-- Surcharge for the new regime, including marginal relief.
(Section 3(4)(b) Table Sl. No. 10 and section 3(5), Finance Act, 2026.)
In micro-rupees. -/
def surchargeNew (c : Category) (i tax : Nat) : Nat :=
  if i ≤ 5000000 then 0
  else if i ≤ 10000000 then
    min (tax * 10 / 100) (slabTax c 5000000 + (i - 5000000) * rupee - tax)
  else if i ≤ 20000000 then
    let u := slabTax c 10000000 + slabTax c 10000000 * 10 / 100
    min (tax * 15 / 100) (u + (i - 10000000) * rupee - tax)
  else
    let u := slabTax c 20000000 + slabTax c 20000000 * 15 / 100
    min (tax * 25 / 100) (u + (i - 20000000) * rupee - tax)

/-- Surcharge for the old regime, including marginal relief.
(Section 3(4) and Paragraph F, Table 1 Sl. No. 1 and Table 2, Finance Act, 2026.)
In micro-rupees. -/
def surchargeOld (c : Category) (i tax : Nat) : Nat :=
  if i ≤ 5000000 then 0
  else if i ≤ 10000000 then
    min (tax * 10 / 100) (slabTax c 5000000 + (i - 5000000) * rupee - tax)
  else if i ≤ 20000000 then
    let u := slabTax c 10000000 + slabTax c 10000000 * 10 / 100
    min (tax * 15 / 100) (u + (i - 10000000) * rupee - tax)
  else if i ≤ 50000000 then
    let u := slabTax c 20000000 + slabTax c 20000000 * 15 / 100
    min (tax * 25 / 100) (u + (i - 20000000) * rupee - tax)
  else
    let u := slabTax c 50000000 + slabTax c 50000000 * 25 / 100
    min (tax * 37 / 100) (u + (i - 50000000) * rupee - tax)

/-- Surcharge on income-tax. In micro-rupees. -/
def surcharge (c : Category) (i tax : Nat) : Nat :=
  match c with
  | .newResident => surchargeNew c i tax
  | .newNonResident => surchargeNew c i tax
  | .oldResidentBelow60 => surchargeOld c i tax
  | .oldResidentSenior => surchargeOld c i tax
  | .oldResidentSuperSenior => surchargeOld c i tax
  | .oldNonResident => surchargeOld c i tax

/-- Income-tax plus surcharge. In micro-rupees. -/
def grossTax (c : Category) (i : Nat) : Nat :=
  let t := taxAfterRebate c i
  t + surcharge c i t

/-- Health and Education Cess at 4% of income-tax plus surcharge
(section 3(15), Finance Act, 2026). In micro-rupees. -/
def cess (c : Category) (i : Nat) : Nat :=
  grossTax c i * 4 / 100

/-- Income-tax plus surcharge plus cess, before rounding. In micro-rupees. -/
def totalBeforeRounding (c : Category) (i : Nat) : Nat :=
  grossTax c i + cess c i

/-- Section 516: round an amount in micro-rupees to the nearest multiple of
₹10 (10,000,000 micro-rupees), rounding halves upward. -/
def roundToTenRupees (x : Nat) : Nat :=
  if x % 10000000 ≥ 5000000 then
    (x / 10000000 + 1) * 10000000
  else
    (x / 10000000) * 10000000

/-- Amount payable, in micro-rupees, rounded under section 516. -/
def taxPayable (c : Category) (i : Nat) : Nat :=
  roundToTenRupees (totalBeforeRounding c i)

/-- Amount payable in whole rupees. -/
def taxRupees (c : Category) (i : Nat) : Nat :=
  taxPayable c i / rupee

end TaxLean
