import NeonLeafExtension.Assembly

namespace NeonLeafExtension

private def reroute {width : Nat} (active : Fin width → Bool)
    (next : Fin width → Fin width) (sourceSide targetSide : Fin width → Bool)
    (slot : Fin width × Bool) : Fin width × Bool :=
  if active slot.1 then
    if slot.2 = sourceSide slot.1 then
      (next slot.1, targetSide (next slot.1))
    else
      (slot.1, !(targetSide slot.1))
  else slot

private theorem reroute_inverse {width : Nat} (active : Fin width → Bool)
    (next back : Fin width → Fin width) (sourceSide targetSide : Fin width → Bool)
    (inverse : ∀ depth, back (next depth) = depth)
    (stable : ∀ depth, active (next depth) = active depth)
    (slot : Fin width × Bool) :
    reroute active back targetSide sourceSide (reroute active next sourceSide targetSide slot) = slot := by
  rcases slot with ⟨d, s⟩
  by_cases hit : active d = true
  · by_cases same : s = sourceSide d
    · simp [reroute, hit, same, stable, inverse]
    · have complement : sourceSide d = Bool.not s := by
        cases s <;> cases h : sourceSide d <;> simp_all
      simp [reroute, hit, complement]
  · simp [reroute, hit]

def outerSlotValue {width : Nat} (lo hi : Nat) (slot : Fin width × Bool) : Nat :=
  if slot.2 then hi - slot.1.val else lo + slot.1.val

def OuterSlots (lo hi width : Nat) (value : Nat) : Prop :=
  (lo ≤ value ∧ value < lo + width) ∨
    (value ≤ hi ∧ hi - value < width)

private theorem blockValues {width : Nat} (lo hi : Nat)
    (fit : lo + 2 * width ≤ hi + 1) :
    BijectionBetween (outerSlotValue (width := width) lo hi) (OuterSlots lo hi width) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨d, s⟩
    have hd := d.isLt
    cases s <;> simp only [outerSlotValue, Bool.false_eq_true, ite_false, ite_true, OuterSlots]
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro ⟨d, s⟩ ⟨e, t⟩ equal
    have hd := d.isLt
    have he := e.isLt
    cases s <;> cases t <;> simp [outerSlotValue] at equal ⊢
    · exact Fin.ext (by omega)
    · omega
    · omega
    · exact Fin.ext (by omega)
  · rintro value (⟨hl, hr⟩ | ⟨hl, hr⟩)
    · exact ⟨(⟨value-lo, by omega⟩, false), by simp [outerSlotValue]; omega⟩
    · exact ⟨(⟨hi-value, hr⟩, true), by simp [outerSlotValue]; omega⟩

/-- Fill a block after the nonroot moves have formed a permutation on the
active depths. At every active depth the unused label goes to one endpoint.
At inactive depths both leaves go to the endpoint with label zero. -/
theorem fill_cycle_block {V : Type} {width : Nat} (core : V → Nat) (zero high : V)
    (lo hi : Nat) (fit : lo + 2 * width ≤ hi + 1)
    (hzero : core zero = 0) (hhigh : core high = lo + hi)
    (active : Fin width → Bool) (next back : Fin width → Fin width)
    (sourceSide targetSide : Fin width → Bool) (parent : Fin width → V)
    (leftInverse : ∀ depth, back (next depth) = depth)
    (rightInverse : ∀ depth, next (back depth) = depth)
    (activeNext : ∀ depth, active (next depth) = active depth)
    (activeBack : ∀ depth, active (back depth) = active depth)
    (correctMove : ∀ depth, active depth = true →
      edgeDifference (fun _ : Unit => (core (parent depth),
        outerSlotValue lo hi (depth, sourceSide depth))) id () =
        outerSlotValue lo hi (next depth, targetSide (next depth))) :
    ∃ owner : Fin width × Bool → V, ∃ label : Fin width × Bool → Nat,
      (∀ depth, active depth = true → owner (depth, sourceSide depth) = parent depth) ∧
      (∀ depth side, active depth = false → owner (depth, side) = zero) ∧
      BijectionBetween label (OuterSlots lo hi width) ∧
      BijectionBetween (fun slot => edgeDifference
        (fun x => (core (owner x), label x)) id slot) (OuterSlots lo hi width) := by
  let image := reroute active next sourceSide targetSide
  let inverse := reroute active back targetSide sourceSide
  let owner (slot : Fin width × Bool) :=
    if active slot.1 then
      if slot.2 = sourceSide slot.1 then parent slot.1
      else if slot.2 = (image slot).2 then zero else high
    else zero
  have injective (x y : Fin width × Bool) (he : image x = image y) : x = y := by
    have h := congrArg inverse he
    exact (reroute_inverse active next back sourceSide targetSide leftInverse activeNext x).symm.trans
      (h.trans (reroute_inverse active next back sourceSide targetSide leftInverse activeNext y))
  have surjective (x : Fin width × Bool) : ∃ y, image y = x :=
    ⟨inverse x, reroute_inverse active back next targetSide sourceSide rightInverse activeBack x⟩
  let label := outerSlotValue (width := width) lo hi
  have hv := blockValues (width := width) lo hi fit
  refine ⟨owner, label, ?_, ?_, hv, ?_⟩
  · intro d hd
    simp [owner, hd]
  · intro d s hd
    simp [owner, hd]
  have diffs (slot : Fin width × Bool) :
      edgeDifference (fun x => (core (owner x), label x)) id slot = label (image slot) := by
    rcases slot with ⟨d, s⟩
    have bound := d.isLt
    by_cases hit : active d = true
    · by_cases same : s = sourceSide d
      · subst s
        simpa [edgeDifference, owner, label, image, reroute, hit] using correctMove d hit
      · have img : image (d, s) = (d, Bool.not (targetSide d)) := by simp [image, reroute, hit, same]
        by_cases sides : s = Bool.not (targetSide d)
        · have ownerEq : owner (d, s) = zero := by
            change (if active d then if s = sourceSide d then parent d
              else if s = (image (d, s)).2 then zero else high else zero) = zero
            rw [ite_eq_left hit, ite_eq_right same, img, ite_eq_left sides]
          simp only [edgeDifference, id, ownerEq, hzero, Nat.max_eq_right (Nat.zero_le _),
            Nat.min_eq_left (Nat.zero_le _), Nat.sub_zero, img]
          exact congrArg (fun t => label (d, t)) sides
        · have neg : Bool.not (targetSide d) = Bool.not s := by
            cases s <;> cases h : targetSide d <;> simp_all
          have ownerEq : owner (d, s) = high := by
            change (if active d then if s = sourceSide d then parent d
              else if s = (image (d, s)).2 then zero else high else zero) = high
            rw [ite_eq_left hit, ite_eq_right same, img, ite_eq_right sides]
          have range : label (d, s) ≤ lo + hi := by
            cases s <;> simp [label, outerSlotValue] <;> omega
          simp only [edgeDifference, id, ownerEq, hhigh, Nat.max_eq_left range, Nat.min_eq_right range, img, neg]
          cases s <;> simp [label, outerSlotValue] <;> omega
    · simp [owner, label, image, reroute, hit, hzero, edgeDifference]
  rw [funext diffs]
  exact hv.precompose image injective surjective

#print axioms fill_cycle_block

end NeonLeafExtension
