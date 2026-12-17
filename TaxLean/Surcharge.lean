import TaxLean.Proofs

namespace TaxLean

theorem min_mono {f g : Nat → Nat} (hf : Mono f) (hg : Mono g) :
    Mono (fun x => min (f x) (g x)) := by
  intro a b h
  have h1 := hf h
  have h2 := hg h
  have hx : min (f a) (g a) ≤ f b := Nat.le_trans (Nat.min_le_left _ _) h1
  have hy : min (f a) (g a) ≤ g b := Nat.le_trans (Nat.min_le_right _ _) h2
  exact Nat.le_min.mpr ⟨hx, hy⟩

theorem add_min_sub (s a C : Nat) (h : s ≤ C) :
    s + min a (C - s) = min (s + a) C := by
  by_cases ha : a ≤ C - s
  · have hs : s + a ≤ C := by omega
    rw [Nat.min_eq_left ha, Nat.min_eq_left hs]
  · have hle : C - s ≤ a := Nat.le_of_not_ge ha
    have hs : C ≤ s + a := by omega
    rw [Nat.min_eq_right hle, Nat.min_eq_right hs]
    omega

theorem inc_mono_10 {a b : Nat} (h : a ≤ b) : a + a * 10 / 100 ≤ b + b * 10 / 100 := by omega
theorem inc_mono_15 {a b : Nat} (h : a ≤ b) : a + a * 15 / 100 ≤ b + b * 15 / 100 := by omega
theorem inc_mono_25 {a b : Nat} (h : a ≤ b) : a + a * 25 / 100 ≤ b + b * 25 / 100 := by omega
theorem inc_mono_37 {a b : Nat} (h : a ≤ b) : a + a * 37 / 100 ≤ b + b * 37 / 100 := by omega

theorem slabTax_linear_bound (c : Category) {T i : Nat} (hT : 5000000 ≤ T) (h : T ≤ i) :
    slabTax c i ≤ slabTax c T + (i - T) * rupee := by
  cases c
  · simp only [slabTax]; unfold newSlabTax band rupee; omega
  · simp only [slabTax]; unfold newSlabTax band rupee; omega
  · simp only [slabTax]; unfold oldSlabTax band rupee; omega
  · simp only [slabTax]; unfold oldSlabTax band rupee; omega
  · simp only [slabTax]; unfold oldSlabTax band rupee; omega
  · simp only [slabTax]; unfold oldSlabTax band rupee; omega

theorem taxAfterRebate_eq_slabTax_of_ge_50L (c : Category) {i : Nat} (h : 5000000 ≤ i) :
    taxAfterRebate c i = slabTax c i := by
  cases c
  · rw [taxAfterRebate_newResident]
    have hnot : ¬ i ≤ 1200000 := by omega
    rw [if_neg hnot]
    apply Nat.min_eq_left
    unfold newSlabTax band rupee
    omega
  · rw [taxAfterRebate_newNonResident]; rfl
  · rw [taxAfterRebate_oldResidentBelow60, if_neg (by omega : ¬ i ≤ 500000)]; rfl
  · rw [taxAfterRebate_oldResidentSenior, if_neg (by omega : ¬ i ≤ 500000)]; rfl
  · rw [taxAfterRebate_oldResidentSuperSenior, if_neg (by omega : ¬ i ≤ 500000)]; rfl
  · rw [taxAfterRebate_oldNonResident]; rfl

def piece10 (s : Nat → Nat) (i : Nat) : Nat :=
  min (s i + s i * 10 / 100) (s 5000000 + (i - 5000000) * rupee)

def piece15 (s : Nat → Nat) (i : Nat) : Nat :=
  min (s i + s i * 15 / 100)
    ((s 10000000 + s 10000000 * 10 / 100) + (i - 10000000) * rupee)

def piece25 (s : Nat → Nat) (i : Nat) : Nat :=
  min (s i + s i * 25 / 100)
    ((s 20000000 + s 20000000 * 15 / 100) + (i - 20000000) * rupee)

def piece37 (s : Nat → Nat) (i : Nat) : Nat :=
  min (s i + s i * 37 / 100)
    ((s 50000000 + s 50000000 * 25 / 100) + (i - 50000000) * rupee)

theorem offset_mono (K C : Nat) : Mono (fun x => K + (x - C) * rupee) := by
  intro a b h
  unfold rupee
  change K + (a - C) * 1000000 ≤ K + (b - C) * 1000000
  omega

theorem piece10_mono {s : Nat → Nat} (hs : Mono s) : Mono (piece10 s) := by
  intro a b h
  unfold piece10
  have h1 : s a + s a * 10 / 100 ≤ s b + s b * 10 / 100 := inc_mono_10 (hs h)
  have h2 : s 5000000 + (a - 5000000) * rupee ≤ s 5000000 + (b - 5000000) * rupee := by
    unfold rupee; omega
  exact min_mono (f := fun x => s x + s x * 10 / 100)
    (g := fun x => s 5000000 + (x - 5000000) * rupee)
    (show Mono (fun x => s x + s x * 10 / 100) from fun hxy => inc_mono_10 (hs hxy))
    (offset_mono (s 5000000) 5000000) h

theorem piece15_mono {s : Nat → Nat} (hs : Mono s) : Mono (piece15 s) := by
  intro a b h
  unfold piece15
  have h1 : s a + s a * 15 / 100 ≤ s b + s b * 15 / 100 := inc_mono_15 (hs h)
  have h2 : (s 10000000 + s 10000000 * 10 / 100) + (a - 10000000) * rupee
      ≤ (s 10000000 + s 10000000 * 10 / 100) + (b - 10000000) * rupee := by
    unfold rupee; omega
  exact min_mono (f := fun x => s x + s x * 15 / 100)
    (g := fun x => (s 10000000 + s 10000000 * 10 / 100) + (x - 10000000) * rupee)
    (show Mono (fun x => s x + s x * 15 / 100) from fun hxy => inc_mono_15 (hs hxy))
    (offset_mono (s 10000000 + s 10000000 * 10 / 100) 10000000) h

theorem piece25_mono {s : Nat → Nat} (hs : Mono s) : Mono (piece25 s) := by
  intro a b h
  unfold piece25
  have h1 : s a + s a * 25 / 100 ≤ s b + s b * 25 / 100 := inc_mono_25 (hs h)
  have h2 : (s 20000000 + s 20000000 * 15 / 100) + (a - 20000000) * rupee
      ≤ (s 20000000 + s 20000000 * 15 / 100) + (b - 20000000) * rupee := by
    unfold rupee; omega
  exact min_mono (f := fun x => s x + s x * 25 / 100)
    (g := fun x => (s 20000000 + s 20000000 * 15 / 100) + (x - 20000000) * rupee)
    (show Mono (fun x => s x + s x * 25 / 100) from fun hxy => inc_mono_25 (hs hxy))
    (offset_mono (s 20000000 + s 20000000 * 15 / 100) 20000000) h

theorem piece37_mono {s : Nat → Nat} (hs : Mono s) : Mono (piece37 s) := by
  intro a b h
  unfold piece37
  have h1 : s a + s a * 37 / 100 ≤ s b + s b * 37 / 100 := inc_mono_37 (hs h)
  have h2 : (s 50000000 + s 50000000 * 25 / 100) + (a - 50000000) * rupee
      ≤ (s 50000000 + s 50000000 * 25 / 100) + (b - 50000000) * rupee := by
    unfold rupee; omega
  exact min_mono (f := fun x => s x + s x * 37 / 100)
    (g := fun x => (s 50000000 + s 50000000 * 25 / 100) + (x - 50000000) * rupee)
    (show Mono (fun x => s x + s x * 37 / 100) from fun hxy => inc_mono_37 (hs hxy))
    (offset_mono (s 50000000 + s 50000000 * 25 / 100) 50000000) h

theorem new_uncapped_10M :
    newSlabTax 10000000 + newSlabTax 10000000 * 10 / 100
      ≤ newSlabTax 5000000 + (10000000 - 5000000) * rupee := by
  unfold newSlabTax band rupee
  omega

theorem new_uncapped_20M :
    newSlabTax 20000000 + newSlabTax 20000000 * 15 / 100
      ≤ (newSlabTax 10000000 + newSlabTax 10000000 * 10 / 100)
        + (20000000 - 10000000) * rupee := by
  unfold newSlabTax band rupee
  omega

theorem old_uncapped_10M (e : Nat) (he : e = 250000 ∨ e = 300000 ∨ e = 500000) :
    oldSlabTax e 10000000 + oldSlabTax e 10000000 * 10 / 100
      ≤ oldSlabTax e 5000000 + (10000000 - 5000000) * rupee := by
  rcases he with rfl | rfl | rfl <;> (unfold oldSlabTax band rupee; omega)

theorem old_uncapped_20M (e : Nat) (he : e = 250000 ∨ e = 300000 ∨ e = 500000) :
    oldSlabTax e 20000000 + oldSlabTax e 20000000 * 15 / 100
      ≤ (oldSlabTax e 10000000 + oldSlabTax e 10000000 * 10 / 100)
        + (20000000 - 10000000) * rupee := by
  rcases he with rfl | rfl | rfl <;> (unfold oldSlabTax band rupee; omega)

theorem old_uncapped_50M (e : Nat) (he : e = 250000 ∨ e = 300000 ∨ e = 500000) :
    oldSlabTax e 50000000 + oldSlabTax e 50000000 * 25 / 100
      ≤ (oldSlabTax e 20000000 + oldSlabTax e 20000000 * 15 / 100)
        + (50000000 - 20000000) * rupee := by
  rcases he with rfl | rfl | rfl <;> (unfold oldSlabTax band rupee; omega)

theorem grossTax_newResident_piece10 {i : Nat} (h1 : 5000000 ≤ i) (h2 : i ≤ 10000000) :
    grossTax .newResident i = piece10 newSlabTax i := by
  unfold grossTax piece10
  rw [taxAfterRebate_eq_slabTax_of_ge_50L .newResident h1]
  simp only [surcharge, surchargeNew, slabTax]
  by_cases h50 : i ≤ 5000000
  · have hi : i = 5000000 := by omega
    subst hi
    simp only [if_pos (Nat.le_refl 5000000), Nat.add_zero]
    have hz : (5000000 - 5000000) * rupee = 0 := by omega
    rw [hz, Nat.add_zero]
    have hle : newSlabTax 5000000 ≤ newSlabTax 5000000 + newSlabTax 5000000 * 10 / 100 := by omega
    exact (Nat.min_eq_right hle).symm
  · simp only [if_neg h50, if_pos h2]
    have hb : newSlabTax i ≤ newSlabTax 5000000 + (i - 5000000) * rupee := by
      have := slabTax_linear_bound .newResident (T := 5000000) (Nat.le_refl 5000000) h1
      simpa [slabTax] using this
    rw [add_min_sub (newSlabTax i) (newSlabTax i * 10 / 100)
      (newSlabTax 5000000 + (i - 5000000) * rupee) hb]

theorem grossTax_newResident_piece15 {i : Nat} (h1 : 10000000 ≤ i) (h2 : i ≤ 20000000) :
    grossTax .newResident i = piece15 newSlabTax i := by
  by_cases h10 : i ≤ 10000000
  · have hi : i = 10000000 := by omega
    subst hi
    rw [grossTax_newResident_piece10 (i := 10000000) (by omega) (Nat.le_refl _)]
    unfold piece10 piece15
    rw [Nat.min_eq_left new_uncapped_10M]
    have hz : (10000000 - 10000000) * rupee = 0 := by omega
    rw [hz, Nat.add_zero]
    have hle : newSlabTax 10000000 + newSlabTax 10000000 * 10 / 100
        ≤ newSlabTax 10000000 + newSlabTax 10000000 * 15 / 100 := by omega
    exact (Nat.min_eq_right hle).symm
  · unfold grossTax piece15
    rw [taxAfterRebate_eq_slabTax_of_ge_50L .newResident (by omega)]
    simp only [surcharge, surchargeNew, slabTax]
    rw [if_neg (by omega : ¬ i ≤ 5000000), if_neg h10, if_pos h2]
    have hb : newSlabTax i ≤
        (newSlabTax 10000000 + newSlabTax 10000000 * 10 / 100) + (i - 10000000) * rupee := by
      have h1' := slabTax_linear_bound .newResident (T := 10000000) (by omega) h1
      simp only [slabTax] at h1'
      omega
    rw [add_min_sub (newSlabTax i) (newSlabTax i * 15 / 100)
      ((newSlabTax 10000000 + newSlabTax 10000000 * 10 / 100) + (i - 10000000) * rupee) hb]

theorem grossTax_newResident_piece25 {i : Nat} (h1 : 20000000 ≤ i) :
    grossTax .newResident i = piece25 newSlabTax i := by
  by_cases h20 : i ≤ 20000000
  · have hi : i = 20000000 := by omega
    subst hi
    rw [grossTax_newResident_piece15 (i := 20000000) (by omega) (Nat.le_refl _)]
    unfold piece15 piece25
    rw [Nat.min_eq_left new_uncapped_20M]
    have hz : (20000000 - 20000000) * rupee = 0 := by omega
    rw [hz, Nat.add_zero]
    have hle : newSlabTax 20000000 + newSlabTax 20000000 * 15 / 100
        ≤ newSlabTax 20000000 + newSlabTax 20000000 * 25 / 100 := by omega
    exact (Nat.min_eq_right hle).symm
  · unfold grossTax piece25
    rw [taxAfterRebate_eq_slabTax_of_ge_50L .newResident (by omega)]
    simp only [surcharge, surchargeNew, slabTax]
    rw [if_neg (by omega : ¬ i ≤ 5000000), if_neg (by omega : ¬ i ≤ 10000000),
      if_neg h20]
    have hb : newSlabTax i ≤
        (newSlabTax 20000000 + newSlabTax 20000000 * 15 / 100) + (i - 20000000) * rupee := by
      have h1' := slabTax_linear_bound .newResident (T := 20000000) (by omega) h1
      simp only [slabTax] at h1'
      omega
    rw [add_min_sub (newSlabTax i) (newSlabTax i * 25 / 100)
      ((newSlabTax 20000000 + newSlabTax 20000000 * 15 / 100) + (i - 20000000) * rupee) hb]

theorem grossTax_old_piece10 (c : Category) (e : Nat)
    (he : e = 250000 ∨ e = 300000 ∨ e = 500000)
    (hslab : ∀ i, slabTax c i = oldSlabTax e i)
    (hsur : ∀ i t, surcharge c i t = surchargeOld c i t)
    {i : Nat} (h1 : 5000000 ≤ i) (h2 : i ≤ 10000000) :
    grossTax c i = piece10 (oldSlabTax e) i := by
  unfold grossTax piece10
  dsimp only
  rw [taxAfterRebate_eq_slabTax_of_ge_50L c h1, hsur]
  simp only [surchargeOld]
  by_cases h50 : i ≤ 5000000
  · have hi : i = 5000000 := by omega
    rw [hi]
    simp only [if_pos (Nat.le_refl 5000000), Nat.add_zero]
    simp only [hslab]
    have hz : (5000000 - 5000000) * rupee = 0 := by omega
    rw [hz, Nat.add_zero]
    have hle : oldSlabTax e 5000000 ≤ oldSlabTax e 5000000 + oldSlabTax e 5000000 * 10 / 100 := by omega
    exact (Nat.min_eq_right hle).symm
  · rw [if_neg h50, if_pos h2]
    simp only [hslab]
    have hb : oldSlabTax e i ≤ oldSlabTax e 5000000 + (i - 5000000) * rupee := by
      have h1' := slabTax_linear_bound c (T := 5000000) (by omega) h1
      simp only [hslab] at h1'
      exact h1'
    rw [add_min_sub (oldSlabTax e i) (oldSlabTax e i * 10 / 100)
      (oldSlabTax e 5000000 + (i - 5000000) * rupee) hb]

theorem grossTax_old_piece15 (c : Category) (e : Nat)
    (he : e = 250000 ∨ e = 300000 ∨ e = 500000)
    (hslab : ∀ i, slabTax c i = oldSlabTax e i)
    (hsur : ∀ i t, surcharge c i t = surchargeOld c i t)
    {i : Nat} (h1 : 10000000 ≤ i) (h2 : i ≤ 20000000) :
    grossTax c i = piece15 (oldSlabTax e) i := by
  by_cases h10 : i ≤ 10000000
  · have hi : i = 10000000 := by omega
    subst hi
    rw [grossTax_old_piece10 c e he hslab hsur (i := 10000000) (by omega) (Nat.le_refl _)]
    unfold piece10 piece15
    rw [Nat.min_eq_left (old_uncapped_10M e he)]
    have hz : (10000000 - 10000000) * rupee = 0 := by omega
    rw [hz, Nat.add_zero]
    have hle : oldSlabTax e 10000000 + oldSlabTax e 10000000 * 10 / 100
        ≤ oldSlabTax e 10000000 + oldSlabTax e 10000000 * 15 / 100 := by omega
    exact (Nat.min_eq_right hle).symm
  · unfold grossTax piece15
    dsimp only
    rw [taxAfterRebate_eq_slabTax_of_ge_50L c (by omega), hsur]
    simp only [surchargeOld]
    rw [if_neg (by omega : ¬ i ≤ 5000000), if_neg h10, if_pos h2]
    simp only [hslab]
    have hb : oldSlabTax e i ≤
        (oldSlabTax e 10000000 + oldSlabTax e 10000000 * 10 / 100) + (i - 10000000) * rupee := by
      have h1' := slabTax_linear_bound c (T := 10000000) (by omega) h1
      simp only [hslab] at h1'
      omega
    rw [add_min_sub (oldSlabTax e i) (oldSlabTax e i * 15 / 100)
      ((oldSlabTax e 10000000 + oldSlabTax e 10000000 * 10 / 100) + (i - 10000000) * rupee) hb]

theorem grossTax_old_piece25 (c : Category) (e : Nat)
    (he : e = 250000 ∨ e = 300000 ∨ e = 500000)
    (hslab : ∀ i, slabTax c i = oldSlabTax e i)
    (hsur : ∀ i t, surcharge c i t = surchargeOld c i t)
    {i : Nat} (h1 : 20000000 ≤ i) (h2 : i ≤ 50000000) :
    grossTax c i = piece25 (oldSlabTax e) i := by
  by_cases h20 : i ≤ 20000000
  · have hi : i = 20000000 := by omega
    rw [hi]
    rw [grossTax_old_piece15 c e he hslab hsur (i := 20000000) (by omega) (Nat.le_refl _)]
    unfold piece15 piece25
    rw [Nat.min_eq_left (old_uncapped_20M e he)]
    have hz : (20000000 - 20000000) * rupee = 0 := by omega
    rw [hz, Nat.add_zero]
    have hle : oldSlabTax e 20000000 + oldSlabTax e 20000000 * 15 / 100
        ≤ oldSlabTax e 20000000 + oldSlabTax e 20000000 * 25 / 100 := by omega
    exact (Nat.min_eq_right hle).symm
  · unfold grossTax piece25
    dsimp only
    rw [taxAfterRebate_eq_slabTax_of_ge_50L c (by omega), hsur]
    simp only [surchargeOld]
    rw [if_neg (by omega : ¬ i ≤ 5000000), if_neg (by omega : ¬ i ≤ 10000000),
      if_neg h20, if_pos h2]
    simp only [hslab]
    have hb : oldSlabTax e i ≤
        (oldSlabTax e 20000000 + oldSlabTax e 20000000 * 15 / 100) + (i - 20000000) * rupee := by
      have h1' := slabTax_linear_bound c (T := 20000000) (by omega) h1
      simp only [hslab] at h1'
      omega
    rw [add_min_sub (oldSlabTax e i) (oldSlabTax e i * 25 / 100)
      ((oldSlabTax e 20000000 + oldSlabTax e 20000000 * 15 / 100) + (i - 20000000) * rupee) hb]

theorem grossTax_old_piece37 (c : Category) (e : Nat)
    (he : e = 250000 ∨ e = 300000 ∨ e = 500000)
    (hslab : ∀ i, slabTax c i = oldSlabTax e i)
    (hsur : ∀ i t, surcharge c i t = surchargeOld c i t)
    {i : Nat} (h1 : 50000000 ≤ i) :
    grossTax c i = piece37 (oldSlabTax e) i := by
  by_cases h50 : i ≤ 50000000
  · have hi : i = 50000000 := by omega
    rw [hi]
    rw [grossTax_old_piece25 c e he hslab hsur (i := 50000000) (by omega) (Nat.le_refl _)]
    unfold piece25 piece37
    rw [Nat.min_eq_left (old_uncapped_50M e he)]
    have hz : (50000000 - 50000000) * rupee = 0 := by omega
    rw [hz, Nat.add_zero]
    have hle : oldSlabTax e 50000000 + oldSlabTax e 50000000 * 25 / 100
        ≤ oldSlabTax e 50000000 + oldSlabTax e 50000000 * 37 / 100 := by omega
    exact (Nat.min_eq_right hle).symm
  · unfold grossTax piece37
    dsimp only
    rw [taxAfterRebate_eq_slabTax_of_ge_50L c (by omega), hsur]
    simp only [surchargeOld]
    rw [if_neg (by omega : ¬ i ≤ 5000000), if_neg (by omega : ¬ i ≤ 10000000),
      if_neg (by omega : ¬ i ≤ 20000000), if_neg h50]
    simp only [hslab]
    have hb : oldSlabTax e i ≤
        (oldSlabTax e 50000000 + oldSlabTax e 50000000 * 25 / 100) + (i - 50000000) * rupee := by
      have h1' := slabTax_linear_bound c (T := 50000000) (by omega) h1
      simp only [hslab] at h1'
      omega
    rw [add_min_sub (oldSlabTax e i) (oldSlabTax e i * 37 / 100)
      ((oldSlabTax e 50000000 + oldSlabTax e 50000000 * 25 / 100) + (i - 50000000) * rupee) hb]

theorem grossTax_new_eq_of_ge_50L {i : Nat} (h : 5000000 ≤ i) :
    grossTax .newNonResident i = grossTax .newResident i := by
  unfold grossTax
  dsimp only
  rw [taxAfterRebate_eq_slabTax_of_ge_50L .newNonResident h,
      taxAfterRebate_eq_slabTax_of_ge_50L .newResident h]
  simp only [surcharge, surchargeNew, slabTax]

theorem grossTax_newNonResident_piece10 {i : Nat} (h1 : 5000000 ≤ i) (h2 : i ≤ 10000000) :
    grossTax .newNonResident i = piece10 newSlabTax i := by
  rw [grossTax_new_eq_of_ge_50L h1, grossTax_newResident_piece10 h1 h2]

theorem grossTax_newNonResident_piece15 {i : Nat} (h1 : 10000000 ≤ i) (h2 : i ≤ 20000000) :
    grossTax .newNonResident i = piece15 newSlabTax i := by
  rw [grossTax_new_eq_of_ge_50L (by omega), grossTax_newResident_piece15 h1 h2]

theorem grossTax_newNonResident_piece25 {i : Nat} (h1 : 20000000 ≤ i) :
    grossTax .newNonResident i = piece25 newSlabTax i := by
  rw [grossTax_new_eq_of_ge_50L (by omega), grossTax_newResident_piece25 h1]

theorem grossTax_oldResidentBelow60_piece10 {i : Nat} (h1 : 5000000 ≤ i) (h2 : i ≤ 10000000) :
    grossTax .oldResidentBelow60 i = piece10 (oldSlabTax 250000) i :=
  grossTax_old_piece10 .oldResidentBelow60 250000 (Or.inl rfl)
    (fun _ => rfl) (fun _ _ => rfl) h1 h2

theorem grossTax_oldResidentSenior_piece10 {i : Nat} (h1 : 5000000 ≤ i) (h2 : i ≤ 10000000) :
    grossTax .oldResidentSenior i = piece10 (oldSlabTax 300000) i :=
  grossTax_old_piece10 .oldResidentSenior 300000 (Or.inr (Or.inl rfl))
    (fun _ => rfl) (fun _ _ => rfl) h1 h2

theorem grossTax_oldResidentSuperSenior_piece10 {i : Nat} (h1 : 5000000 ≤ i) (h2 : i ≤ 10000000) :
    grossTax .oldResidentSuperSenior i = piece10 (oldSlabTax 500000) i :=
  grossTax_old_piece10 .oldResidentSuperSenior 500000 (Or.inr (Or.inr rfl))
    (fun _ => rfl) (fun _ _ => rfl) h1 h2

theorem grossTax_oldNonResident_piece10 {i : Nat} (h1 : 5000000 ≤ i) (h2 : i ≤ 10000000) :
    grossTax .oldNonResident i = piece10 (oldSlabTax 250000) i :=
  grossTax_old_piece10 .oldNonResident 250000 (Or.inl rfl)
    (fun _ => rfl) (fun _ _ => rfl) h1 h2

theorem grossTax_oldResidentBelow60_piece15 {i : Nat} (h1 : 10000000 ≤ i) (h2 : i ≤ 20000000) :
    grossTax .oldResidentBelow60 i = piece15 (oldSlabTax 250000) i :=
  grossTax_old_piece15 .oldResidentBelow60 250000 (Or.inl rfl)
    (fun _ => rfl) (fun _ _ => rfl) h1 h2

theorem grossTax_oldResidentSenior_piece15 {i : Nat} (h1 : 10000000 ≤ i) (h2 : i ≤ 20000000) :
    grossTax .oldResidentSenior i = piece15 (oldSlabTax 300000) i :=
  grossTax_old_piece15 .oldResidentSenior 300000 (Or.inr (Or.inl rfl))
    (fun _ => rfl) (fun _ _ => rfl) h1 h2

theorem grossTax_oldResidentSuperSenior_piece15 {i : Nat} (h1 : 10000000 ≤ i) (h2 : i ≤ 20000000) :
    grossTax .oldResidentSuperSenior i = piece15 (oldSlabTax 500000) i :=
  grossTax_old_piece15 .oldResidentSuperSenior 500000 (Or.inr (Or.inr rfl))
    (fun _ => rfl) (fun _ _ => rfl) h1 h2

theorem grossTax_oldNonResident_piece15 {i : Nat} (h1 : 10000000 ≤ i) (h2 : i ≤ 20000000) :
    grossTax .oldNonResident i = piece15 (oldSlabTax 250000) i :=
  grossTax_old_piece15 .oldNonResident 250000 (Or.inl rfl)
    (fun _ => rfl) (fun _ _ => rfl) h1 h2

theorem grossTax_oldResidentBelow60_piece25 {i : Nat} (h1 : 20000000 ≤ i) (h2 : i ≤ 50000000) :
    grossTax .oldResidentBelow60 i = piece25 (oldSlabTax 250000) i :=
  grossTax_old_piece25 .oldResidentBelow60 250000 (Or.inl rfl)
    (fun _ => rfl) (fun _ _ => rfl) h1 h2

theorem grossTax_oldResidentSenior_piece25 {i : Nat} (h1 : 20000000 ≤ i) (h2 : i ≤ 50000000) :
    grossTax .oldResidentSenior i = piece25 (oldSlabTax 300000) i :=
  grossTax_old_piece25 .oldResidentSenior 300000 (Or.inr (Or.inl rfl))
    (fun _ => rfl) (fun _ _ => rfl) h1 h2

theorem grossTax_oldResidentSuperSenior_piece25 {i : Nat} (h1 : 20000000 ≤ i) (h2 : i ≤ 50000000) :
    grossTax .oldResidentSuperSenior i = piece25 (oldSlabTax 500000) i :=
  grossTax_old_piece25 .oldResidentSuperSenior 500000 (Or.inr (Or.inr rfl))
    (fun _ => rfl) (fun _ _ => rfl) h1 h2

theorem grossTax_oldNonResident_piece25 {i : Nat} (h1 : 20000000 ≤ i) (h2 : i ≤ 50000000) :
    grossTax .oldNonResident i = piece25 (oldSlabTax 250000) i :=
  grossTax_old_piece25 .oldNonResident 250000 (Or.inl rfl)
    (fun _ => rfl) (fun _ _ => rfl) h1 h2

theorem grossTax_oldResidentBelow60_piece37 {i : Nat} (h1 : 50000000 ≤ i) :
    grossTax .oldResidentBelow60 i = piece37 (oldSlabTax 250000) i :=
  grossTax_old_piece37 .oldResidentBelow60 250000 (Or.inl rfl)
    (fun _ => rfl) (fun _ _ => rfl) h1

theorem grossTax_oldResidentSenior_piece37 {i : Nat} (h1 : 50000000 ≤ i) :
    grossTax .oldResidentSenior i = piece37 (oldSlabTax 300000) i :=
  grossTax_old_piece37 .oldResidentSenior 300000 (Or.inr (Or.inl rfl))
    (fun _ => rfl) (fun _ _ => rfl) h1

theorem grossTax_oldResidentSuperSenior_piece37 {i : Nat} (h1 : 50000000 ≤ i) :
    grossTax .oldResidentSuperSenior i = piece37 (oldSlabTax 500000) i :=
  grossTax_old_piece37 .oldResidentSuperSenior 500000 (Or.inr (Or.inr rfl))
    (fun _ => rfl) (fun _ _ => rfl) h1

theorem grossTax_oldNonResident_piece37 {i : Nat} (h1 : 50000000 ≤ i) :
    grossTax .oldNonResident i = piece37 (oldSlabTax 250000) i :=
  grossTax_old_piece37 .oldNonResident 250000 (Or.inl rfl)
    (fun _ => rfl) (fun _ _ => rfl) h1

theorem mono_of_step {f : Nat → Nat} {n : Nat}
    (h : ∀ i, n ≤ i → f i ≤ f (i + 1)) :
    ∀ {a b : Nat}, n ≤ a → a ≤ b → f a ≤ f b := by
  intro a b ha hab
  induction b with
  | zero =>
      have hzero : a = 0 := by omega
      rw [hzero]
      exact Nat.le_refl _
  | succ k ih =>
      by_cases hk : a ≤ k
      · have h1 : f a ≤ f k := ih hk
        exact Nat.le_trans h1 (h k (by omega))
      · have hk' : a = k + 1 := by omega
        rw [hk']
        exact Nat.le_refl _

theorem new_piece10_eq_piece15 :
    piece10 newSlabTax 10000000 = piece15 newSlabTax 10000000 := by
  rw [← grossTax_newResident_piece10 (i := 10000000) (by omega) (Nat.le_refl _),
      ← grossTax_newResident_piece15 (i := 10000000) (Nat.le_refl _) (by omega)]

theorem new_piece15_eq_piece25 :
    piece15 newSlabTax 20000000 = piece25 newSlabTax 20000000 := by
  rw [← grossTax_newResident_piece15 (i := 20000000) (by omega) (Nat.le_refl _),
      ← grossTax_newResident_piece25 (i := 20000000) (Nat.le_refl _)]

theorem grossTax_newResident_step (i : Nat) (h5 : 5000000 ≤ i) :
    grossTax .newResident i ≤ grossTax .newResident (i + 1) := by
  by_cases hi10 : i ≤ 10000000
  · by_cases hn10 : i + 1 ≤ 10000000
    · rw [grossTax_newResident_piece10 (i := i) h5 hi10,
          grossTax_newResident_piece10 (i := i + 1) (by omega) hn10]
      exact piece10_mono newSlabTax_mono (by omega : i ≤ i + 1)
    · have hi : i = 10000000 := by omega
      rw [hi]
      rw [grossTax_newResident_piece10 (i := 10000000) (by omega) (Nat.le_refl _)]
      rw [grossTax_newResident_piece15 (i := 10000000 + 1) (by omega) (by omega)]
      rw [new_piece10_eq_piece15]
      exact piece15_mono newSlabTax_mono (by omega : 10000000 ≤ 10000000 + 1)
  · by_cases hi20 : i ≤ 20000000
    · by_cases hn20 : i + 1 ≤ 20000000
      · rw [grossTax_newResident_piece15 (i := i) (by omega) (by omega),
            grossTax_newResident_piece15 (i := i + 1) (by omega) hn20]
        exact piece15_mono newSlabTax_mono (by omega : i ≤ i + 1)
      · have hi : i = 20000000 := by omega
        rw [hi]
        rw [grossTax_newResident_piece15 (i := 20000000) (by omega) (Nat.le_refl _)]
        rw [grossTax_newResident_piece25 (i := 20000000 + 1) (by omega)]
        rw [new_piece15_eq_piece25]
        exact piece25_mono newSlabTax_mono (by omega : 20000000 ≤ 20000000 + 1)
    · rw [grossTax_newResident_piece25 (i := i) (by omega),
          grossTax_newResident_piece25 (i := i + 1) (by omega)]
      exact piece25_mono newSlabTax_mono (by omega : i ≤ i + 1)

theorem grossTax_newResident_mono_above {a b : Nat} (ha : 5000000 ≤ a) (hab : a ≤ b) :
    grossTax .newResident a ≤ grossTax .newResident b :=
  mono_of_step (f := grossTax .newResident) (n := 5000000) grossTax_newResident_step ha hab

theorem grossTax_newNonResident_mono_above {a b : Nat} (ha : 5000000 ≤ a) (hab : a ≤ b) :
    grossTax .newNonResident a ≤ grossTax .newNonResident b := by
  rw [grossTax_new_eq_of_ge_50L ha, grossTax_new_eq_of_ge_50L (Nat.le_trans ha hab)]
  exact grossTax_newResident_mono_above ha hab

end TaxLean
