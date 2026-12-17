import TaxLean.Act.Data

/-!
# Every cross-reference in the Income-tax Act, 2025 resolves (with named exceptions)

`Data.lean` (generated) holds, for each of the 553 sections/schedules, the list of its
provisions and the list of references (from anywhere in the Act) that point into it.
Provision IDs such as `"202(2)(a)(iv)"` are encoded as natural numbers by `code` below.

Everything here is checked by the Lean kernel itself (`decide +kernel`); no unproved steps, no compiled-code shortcuts.
What is *not* proved: that the parser read the website text correctly. Findings still need
human confirmation against the gazette.
-/

namespace TaxLean.Act

/-- The ID encoding used by the generator: big-endian bytes of the (ASCII) ID string. -/
def code (s : String) : Nat := s.toList.foldl (fun acc c => acc * 256 + c.toNat) 0

def Group.ok (g : Group) : Bool := g.refs.all fun r => g.provs.contains r.2

def allProvisions : List Nat := groups.flatMap Group.provs
def allRefs : List (Nat × Nat) := groups.flatMap Group.refs

-- Kernel-checked, one chunk of 50 sections at a time.
theorem ok0 : groups0.all Group.ok = true := by decide +kernel
theorem ok1 : groups1.all Group.ok = true := by decide +kernel
theorem ok2 : groups2.all Group.ok = true := by decide +kernel
theorem ok3 : groups3.all Group.ok = true := by decide +kernel
theorem ok4 : groups4.all Group.ok = true := by decide +kernel
theorem ok5 : groups5.all Group.ok = true := by decide +kernel
theorem ok6 : groups6.all Group.ok = true := by decide +kernel
theorem ok7 : groups7.all Group.ok = true := by decide +kernel
theorem ok8 : groups8.all Group.ok = true := by decide +kernel
theorem ok9 : groups9.all Group.ok = true := by decide +kernel
theorem ok10 : groups10.all Group.ok = true := by decide +kernel
theorem ok11 : groups11.all Group.ok = true := by decide +kernel

theorem groups_ok : groups.all Group.ok = true := by
  simp only [groups, List.all_append, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11,
    Bool.and_self]

/-- **Headline.** Every reference that the parser resolved points to a provision that exists
in the section or schedule it names. -/
theorem every_reference_resolves :
    ∀ g ∈ groups, ∀ r ∈ g.refs, r.2 ∈ g.provs := by
  intro g hg r hr
  have h := List.all_eq_true.mp groups_ok g hg
  have h2 := List.all_eq_true.mp h r hr
  simpa using h2

theorem every_reference_resolves' : ∀ r ∈ allRefs, r.2 ∈ allProvisions := by
  intro r hr
  obtain ⟨g, hg, hr'⟩ := List.mem_flatMap.mp hr
  exact List.mem_flatMap.mpr ⟨g, hg, every_reference_resolves g hg r hr'⟩

/-- The findings F1–F3 really are broken: their targets are not provisions of the Act. -/
theorem known_broken_are_broken_bool :
    knownBroken.all (fun r => !allProvisions.contains r.2) = true := by decide +kernel

theorem known_broken_are_broken : ∀ r ∈ knownBroken, r.2 ∉ allProvisions := by
  intro r hr
  have h := List.all_eq_true.mp known_broken_are_broken_bool r hr
  simpa using h

/-- The findings, spelled out with readable IDs. -/
theorem findings_named : knownBroken =
    [ (code "36(9)", code "32(1)(h)")    -- F1
    , (code "71(2)", code "70(zd)")      -- F2
    , (code "71(2)", code "70(zf)")      -- F2
    , (code "71(3)", code "70(ze)") ]    -- F3
    := by decide +kernel

/-- What the intended targets would be: these do exist. -/
theorem intended_targets_exist :
    [code "32(h)", code "70(1)(zd)", code "70(1)(zf)", code "70(1)(ze)"].all
      (fun c => allProvisions.contains c) = true := by decide +kernel

theorem counts : allProvisions.length = 8191 ∧ allRefs.length = 3742 ∧
    knownBroken.length = 4 ∧ parserGaps.length = 7 := by decide +kernel

end TaxLean.Act
