import TaxLean.Regime
/-! Scan (not a proof): bands of total income in ₹24L–₹5cr where the old-regime
break-even (resident below 60) falls below ₹7,70,000, at ₹1,000 steps, with the
lowest value in each band. Run: `lake env lean tools/work3/breakeven_scan.lean`.
Expected: (5003000, 5963000, 377273), (10003000, 10982000, 367394),
(20003000, 21697000, 267371). The three minima are proved in `breakEven_dips`. -/
open TaxLean
def dipBands (lo hi : Nat) : List (Nat × Nat × Nat) := Id.run do
  let mut out : List (Nat × Nat × Nat) := []
  let mut start : Option Nat := none
  let mut mn := 1000000000
  for k in [0:(hi-lo)/1000+1] do
    let i := lo + k*1000
    let b := breakEven .oldResidentBelow60 i
    if b < 770000 then
      if start.isNone then start := some i; mn := b
      if b < mn then mn := b
    else
      match start with
      | some s => out := out ++ [(s, i - 1000, mn)]; start := none
      | none => pure ()
  return out
#eval dipBands 2400000 50000000
