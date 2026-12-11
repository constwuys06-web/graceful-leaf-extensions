import NeonLeafExtension.Components

namespace NeonLeafExtension

private def rawCoordinate (odd : Nat → Bool) : Nat → Int
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | k + 3 => nextResidue (rawCoordinate odd (k + 2)) (if odd (k + 3) then 1 else 2)

private theorem rawNext (odd : Nat → Bool) (i : Nat) (hi : 2 ≤ i) :
    rawCoordinate odd (i + 1) =
      nextResidue (rawCoordinate odd i) (if odd (i + 1) then 1 else 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k+2 := ⟨i-2, by omega⟩
  rw [rawCoordinate]

private theorem rawAbove (odd : Nat → Bool) (i : Nat) (hi : 2 ≤ i) :
    0 < rawCoordinate odd i ∧ rawCoordinate odd i ≤ 1 + 4 * ((i : Int) - 2) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : 2 ≤ i
    · obtain ⟨hpos, hup⟩ := ih h
      obtain ⟨hlt, hle, _⟩ := residue_choice (rawCoordinate odd i)
        (if odd (i+1) then 1 else 2)
      rw [rawNext odd i h]
      omega
    · have he : i = 1 := by omega
      subst i
      change (0 : Int) < 1 ∧ (1 : Int) ≤ 1 + 4 * (2 - 2)
      decide

private theorem rawStrict (odd : Nat → Bool) (i j : Nat) (hi : 2 ≤ i) (hij : i < j) :
    rawCoordinate odd i < rawCoordinate odd j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj : 2 ≤ j := by omega
    have hnext := (residue_choice (rawCoordinate odd j) (if odd (j+1) then 1 else 2)).1
    rw [rawNext odd j hj]
    by_cases he : i = j
    · subst i
      exact hnext
    · exact Int.lt_trans (ih (by omega)) hnext

private theorem rawMod (odd : Nat → Bool) (ho : odd 2 = true) (i : Nat) (hi : 2 ≤ i) :
    rawCoordinate odd i % 4 = if odd i then 1 else 2 := by
  by_cases he : i = 2
  · subst i
    simp [rawCoordinate, ho]
  · obtain ⟨k, hk, rfl⟩ : ∃ k : Nat, 2 ≤ k ∧ i = k+1 := ⟨i-1, by omega, by omega⟩
    rw [rawNext odd k hk]
    rw [(residue_choice (rawCoordinate odd k) (if odd (k+1) then 1 else 2)).2.2]
    cases odd (k+1) <;> decide

private def skipThreshold (threshold x : Int) : Int :=
  if threshold ≤ x then x + 4 else x

private theorem skipStrict (threshold x y : Int) (h : x < y) :
    skipThreshold threshold x < skipThreshold threshold y := by
  unfold skipThreshold
  split <;> split <;> omega

/-- The weight constraints used by the boundary construction on an ordered
core. The two roots occupy indices zero and one and the unit vertex is third. -/
structure CoordinateLayout (size : Nat) (parent : Nat → Nat) (odd : Nat → Bool) where
  coordinate : Nat → Int
  root0 : coordinate 0 = 0
  root1 : coordinate 1 = 0
  unit : coordinate 2 = 1
  bounds : ∀ i, 2 ≤ i → i < size → 0 < coordinate i ∧ coordinate i ≤ 4 * (size : Int) - 7
  strictlyOrdered : ∀ i j, 2 ≤ i → i < j → j < size → coordinate i < coordinate j
  residue : ∀ i, 2 ≤ i → i < size → coordinate i % 4 = if odd i then 1 else 2
  sumsStrict : ∀ i j, 2 ≤ i → i < j → j < size →
    coordinate i + coordinate (parent i) < coordinate j + coordinate (parent j)
  sumsDisjoint : ∀ i j, 2 ≤ i → i < size → 2 ≤ j → j < size →
    2 ≤ parent i → coordinate i + coordinate (parent i) ≠ coordinate j

/-- Construct a layout from an ordered parent map. The recurrence picks
residues first. A single translation of the suffix starting at the possible
odd–odd sum removes that sum from the palette. -/
def orderedCoordinateLayout (size : Nat) (parent : Nat → Nat) (odd : Nat → Bool)
    (second : Nat) (second_not_unit : 3 ≤ second) (unit_odd : odd 2 = true)
    (only_two : ∀ i, 2 ≤ i → i < size → odd i = true → i = 2 ∨ i = second)
    (parent_earlier : ∀ i, 2 ≤ i → i < size → parent i < i)
    (parent_ordered : ∀ i j, 2 ≤ i → i < j → j < size → parent i ≤ parent j) :
    CoordinateLayout size parent odd := by
  let c0 := rawCoordinate odd
  let threshold := c0 2 + c0 second
  let c (i : Nat) := skipThreshold threshold (c0 i)
  have hs := (rawAbove odd second (by omega)).1
  have htwo : c0 2 = 1 := by rfl
  have hzero : c0 0 = 0 := by rfl
  have hone : c0 1 = 0 := by rfl
  have thresholdGt : c0 2 < threshold := by
    change c0 2 < c0 2 + c0 second
    change 0 < c0 second at hs
    omega
  have thresholdSecond : c0 second < threshold := by
    change c0 second < c0 2 + c0 second
    omega
  have noThreshold (i : Nat) : c i ≠ threshold := by
    dsimp only [c, skipThreshold]
    split <;> omega
  have r0 : c 0 = 0 := by
    have h : ¬ threshold ≤ c0 0 := by omega
    simpa [c, skipThreshold, h] using hzero
  have r1 : c 1 = 0 := by
    have h : ¬ threshold ≤ c0 1 := by omega
    simpa [c, skipThreshold, h] using hone
  have r2 : c 2 = 1 := by
    have h : ¬ threshold ≤ c0 2 := by omega
    simpa [c, skipThreshold, h] using htwo
  have rs : c 2 + c second = threshold := by
    have h : ¬ threshold ≤ c0 second := by omega
    change c 2 + skipThreshold threshold (c0 second) = c0 2 + c0 second
    simp [r2, htwo, skipThreshold, h]
  have pos (i : Nat) (hi : 2 ≤ i) : 0 < c i := by
    have hab : 0 < c0 i := (rawAbove odd i hi).1
    dsimp only [c, skipThreshold]
    split <;> omega
  have modulus (i : Nat) (hi : 2 ≤ i) : c i % 4 = if odd i then 1 else 2 := by
    have h : c0 i % 4 = if odd i then 1 else 2 := rawMod odd unit_odd i hi
    dsimp only [c, skipThreshold]
    split <;> omega
  have strict (i j : Nat) (hi : 2 ≤ i) (hij : i < j) : c i < c j :=
    skipStrict _ _ _ (rawStrict odd i j hi hij)
  have mono (i j : Nat) (hij : i ≤ j) : c i ≤ c j := by
    by_cases hi : 2 ≤ i
    · by_cases he : i = j
      · subst j
        exact Int.le_refl _
      · exact Int.le_of_lt (strict i j hi (by omega))
    · have hleft : c i = 0 := by
        have cases_i : i = 0 ∨ i = 1 := by omega
        rcases cases_i with rfl | rfl
        · exact r0
        · exact r1
      have hright : 0 ≤ c j := by
        by_cases hj : 2 ≤ j
        · exact Int.le_of_lt (pos j hj)
        · have cases_j : j = 0 ∨ j = 1 := by omega
          rcases cases_j with rfl | rfl
          · simp [r0]
          · simp [r1]
      simpa [hleft] using hright
  refine ⟨c, r0, r1, r2, ?_, fun i j hi hlt _ => strict i j hi hlt,
    fun i hi _ => modulus i hi, ?_, ?_⟩
  · intro i hi hsize
    have hu : c0 i ≤ 1 + 4 * ((i : Int) - 2) := (rawAbove odd i hi).2
    refine ⟨pos i hi, ?_⟩
    dsimp only [c, skipThreshold]
    split <;> omega
  · intro i j hi hlt hsize
    exact increasing_core_sums _ _ _ _ (strict i j hi hlt)
      (mono _ _ (parent_ordered i j hi hlt hsize))
  · intro i j hi hn hj hjs hp
    have hpi := parent_earlier i hi hn
    have mi := modulus i hi
    have mp := modulus (parent i) hp
    have mj := modulus j hj
    by_cases hoi : odd i = true <;> by_cases hop : odd (parent i) = true
    · have hi' := only_two i hi hn hoi
      have hp' := only_two (parent i) hp (by omega) hop
      have hpair : i = second ∧ parent i = 2 := by
        rcases hi' with hx | hx <;> rcases hp' with hy | hy <;> omega
      rw [hpair.2, hpair.1, Int.add_comm, rs]
      exact Ne.symm (noThreshold j)
    all_goals
      apply nonexceptional_sums_disjoint
      · split at mi <;> omega
      · split at mp <;> omega
      · split at mj <;> omega
      · simp [hoi, hop] at mi mp
        omega

#print axioms orderedCoordinateLayout

end NeonLeafExtension

