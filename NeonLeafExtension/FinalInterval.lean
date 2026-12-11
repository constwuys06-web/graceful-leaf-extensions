import NeonLeafExtension.Assembly

namespace NeonLeafExtension

private def pairedLabel (lo hi i : Nat) : Nat :=
  if i % 2 = 0 then lo + i / 2 else hi - i / 2

private theorem pairedLabel_bijective (lo hi n : Nat) (hsize : hi + 1 = lo + n) :
    BijectionBetween (fun i : Fin n => pairedLabel lo hi i.val)
      (fun x => lo ≤ x ∧ x ≤ hi) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have bound := i.isLt
    change lo ≤ pairedLabel lo hi i.val ∧ pairedLabel lo hi i.val ≤ hi
    by_cases h : i.val % 2 = 0 <;> simp [pairedLabel, h] <;> omega
  · intro i j he
    have boundi := i.isLt
    have boundj := j.isLt
    apply Fin.ext
    change pairedLabel lo hi i.val = pairedLabel lo hi j.val at he
    by_cases hi' : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
      simp [pairedLabel, hi', hj] at he <;> omega
  · intro x hx
    obtain ⟨hl, hh⟩ := hx
    by_cases left : 2 * (x - lo) < n
    · refine ⟨⟨2 * (x - lo), left⟩, ?_⟩
      have modZero : 2 * (x - lo) % 2 = 0 := by omega
      change pairedLabel lo hi (2 * (x - lo)) = x
      simp only [pairedLabel, ite_eq_left modZero]
      omega
    · refine ⟨⟨2 * (hi - x) + 1, by omega⟩, ?_⟩
      have modOne : (2 * (hi - x) + 1) % 2 ≠ 0 := by omega
      change pairedLabel lo hi (2 * (hi - x) + 1) = x
      simp only [pairedLabel, ite_eq_right modOne]
      omega

private def rootIndex (a b : Nat) : Fin (2*a) ⊕ Fin (2*b) → Fin (2*a + 2*b)
  | .inl i => ⟨i.val, by have := i.isLt; omega⟩
  | .inr i => ⟨2*a + i.val, by have := i.isLt; omega⟩

private theorem rootIndexInj (a b : Nat) (i j : Fin (2*a) ⊕ Fin (2*b))
    (h : rootIndex a b i = rootIndex a b j) : i = j := by
  have hv := congrArg Fin.val h
  cases i <;> cases j
  · exact congrArg Sum.inl (Fin.ext hv)
  · have hlt := ‹Fin (2*a)›.isLt
    simp [rootIndex] at hv
    omega
  · have hlt := ‹Fin (2*a)›.isLt
    simp [rootIndex] at hv
    omega
  · apply congrArg Sum.inr
    apply Fin.ext
    simp [rootIndex] at hv
    omega

private theorem rootIndexSurj (a b : Nat) (i : Fin (2*a + 2*b)) :
    ∃ j, rootIndex a b j = i := by
  by_cases h : i.val < 2*a
  · exact ⟨.inl ⟨i.val, h⟩, Fin.ext rfl⟩
  · refine ⟨.inr ⟨i.val - 2*a, by have := i.isLt; omega⟩, Fin.ext ?_⟩
    simp [rootIndex]
    omega

private def flipPairs {b : Nat} (i : Fin (2*b)) : Fin (2*b) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
    have := i.isLt
    split <;> omega⟩

private theorem flipPairsTwice {b : Nat} (i : Fin (2*b)) : flipPairs (flipPairs i) = i := by
  apply Fin.ext
  unfold flipPairs
  simp only
  split <;> split <;> omega

private theorem pairedLabel_reflection (lo hi a b : Nat) (hsize : lo + 2*a + 2*b ≤ hi + 1)
    (i : Fin (2*b)) :
    lo + hi - pairedLabel lo hi (2*a + i.val) =
      pairedLabel lo hi (2*a + (flipPairs i).val) := by
  have bound := i.isLt
  unfold pairedLabel flipPairs
  simp only
  split <;> split <;> split <;> omega

private theorem pairedRootBijections (lo hi a b : Nat) (labelAt : Nat → Nat)
    (reflect : ∀ i : Fin (2*b), lo + hi - labelAt (2*a + i.val) = labelAt (2*a + (flipPairs i).val))
    {slots : Nat → Prop}
    (pairs : BijectionBetween (fun i : Fin (2*a + 2*b) => labelAt i.val) slots)
    (within : ∀ x, slots x → x ≤ hi) :
    ∃ label : Fin (2*a) ⊕ Fin (2*b) → Nat,
      BijectionBetween label slots ∧
      BijectionBetween
        (fun i => edgeDifference
          (fun j => (match j with | .inl _ => 0 | .inr _ => lo + hi, label j)) id i)
        slots := by
  let label := fun i => labelAt (rootIndex a b i).val
  have hl : BijectionBetween label slots :=
    pairs.precompose _ (rootIndexInj a b) (rootIndexSurj a b)
  let flip : Fin (2*a) ⊕ Fin (2*b) → Fin (2*a) ⊕ Fin (2*b) := Sum.map id flipPairs
  have flipTwice (i) : flip (flip i) = i := by
    cases i
    · rfl
    · simp [flip, Sum.map, flipPairsTwice]
  have hiFlip : ∀ i j, flip i = flip j → i = j := by
    intro i j h
    simpa only [flipTwice] using congrArg flip h
  have hsFlip : ∀ j, ∃ i, flip i = j := fun j => ⟨flip j, flipTwice j⟩
  refine ⟨label, hl, ?_⟩
  have he (i : Fin (2*a) ⊕ Fin (2*b)) :
      edgeDifference
        (fun j => (match j with | .inl _ => 0 | .inr _ => lo + hi, label j)) id i = label (flip i) := by
    cases i with
    | inl i => simp [edgeDifference, flip, Sum.map]
    | inr i =>
      have hx := within _ (hl.1 (.inr i))
      have hge : label (.inr i) ≤ lo + hi := by omega
      simp only [edgeDifference, id, Nat.max_eq_left hge, Nat.min_eq_right hge]
      exact reflect i
  rw [funext he]
  exact hl.precompose flip hiFlip hsFlip

/-- With even counts at both endpoints, reflected pairs cover the interval. -/
theorem final_even_root_pairs (lo hi a b : Nat) (hsize : hi + 1 = lo + 2*a + 2*b) :
    ∃ label : Fin (2*a) ⊕ Fin (2*b) → Nat,
      BijectionBetween label (fun x => lo ≤ x ∧ x ≤ hi) ∧
      BijectionBetween
        (fun i => edgeDifference
          (fun j => (match j with | .inl _ => 0 | .inr _ => lo + hi, label j)) id i)
        (fun x => lo ≤ x ∧ x ≤ hi) :=
  pairedRootBijections lo hi a b (pairedLabel lo hi)
    (pairedLabel_reflection lo hi a b (by omega))
    (pairedLabel_bijective lo hi _ (by omega)) (fun _ h => h.2)

private theorem pairedLabel_withoutCenter (lo hi n : Nat) (hn : n % 2 = 0)
    (hsize : hi = lo + n) :
    BijectionBetween (fun i : Fin n => pairedLabel lo hi i.val)
      (fun x => lo ≤ x ∧ x ≤ hi ∧ x ≠ lo + n/2) := by
  let last : Fin (n + 1) := ⟨n, by omega⟩
  have hl : pairedLabel lo hi last.val = lo + n/2 := by simp [last, pairedLabel, hn]
  have all := pairedLabel_bijective lo hi (n+1) (by omega)
  let lift (i : Fin n) : Fin (n+1) := ⟨i.val, by have := i.isLt; omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨low, high⟩ := all.1 (lift i)
    refine ⟨low, high, ?_⟩
    intro equal
    have same : lift i = last := all.2.1 (lift i) last (equal.trans hl.symm)
    have val : i.val = n := congrArg Fin.val same
    have := i.isLt
    omega
  · intro i j equal
    have same := all.2.1 (lift i) (lift j) equal
    exact Fin.ext (congrArg (@Fin.val (n+1)) same)
  · intro x hx
    obtain ⟨i, equal⟩ := all.2.2 x ⟨hx.1, hx.2.1⟩
    have bound : i.val < n := by
      have hi := i.isLt
      by_cases hb : i.val < n
      · exact hb
      · have same : i = last := Fin.ext (by change i.val = n; omega)
        have hit := equal
        rw [same] at hit
        exact (hx.2.2 (hit.symm.trans hl)).elim
    exact ⟨⟨i.val, bound⟩, equal⟩

/-- The one extra center leaf can go to either endpoint. The remaining leaves
come in reflected pairs, with even counts at each endpoint. -/
theorem final_root_pairs_and_center (lo hi a b : Nat) (rightRoot : Bool)
    (hsize : hi = lo + 2*a + 2*b) :
    ∃ label : (Fin (2*a) ⊕ Fin (2*b)) ⊕ Unit → Nat,
      BijectionBetween label (fun x => lo ≤ x ∧ x ≤ hi) ∧
      BijectionBetween
        (fun i => edgeDifference (fun j => ((match j with
          | .inl (.inl _) => 0
          | .inl (.inr _) => lo + hi
          | .inr _ => if rightRoot then lo + hi else 0), label j)) id i)
        (fun x => lo ≤ x ∧ x ≤ hi) := by
  classical
  let center := lo + (2*a + 2*b)/2
  let slots := fun x => lo ≤ x ∧ x ≤ hi ∧ x ≠ center
  obtain ⟨labels, hlabels, hdiffs⟩ := pairedRootBijections lo hi a b (pairedLabel lo hi)
    (pairedLabel_reflection lo hi a b (by omega))
    (slots := slots) (pairedLabel_withoutCenter lo hi _ (by omega) (by omega)) (fun _ h => h.2.1)
  have mid (x : Unit) : (fun _ : Unit => center) x = center := rfl
  have hm : BijectionBetween (fun _ : Unit => center) (· = center) :=
    ⟨mid, fun _ _ _ => Subsingleton.elim _ _, fun x h => ⟨(), h.symm⟩⟩
  have disjoint (x : Nat) (hx : slots x) (hm : x = center) : False := hx.2.2 hm
  have target (x : Nat) : (slots x ∨ x = center) ↔ lo ≤ x ∧ x ≤ hi := by
    have hlo : lo ≤ center := by dsimp [center]; omega
    have hhi : center ≤ hi := by dsimp [center]; omega
    by_cases eq : x = center
    · subst x
      simp [hlo, hhi]
    · simp [slots, eq]
  refine ⟨Sum.elim labels (fun _ => center), (hlabels.union hm disjoint).target_iff target, ?_⟩
  have diff (i : (Fin (2*a) ⊕ Fin (2*b)) ⊕ Unit) :
      edgeDifference (fun j => ((match j with
        | .inl (.inl _) => 0
        | .inl (.inr _) => lo + hi
        | .inr _ => if rightRoot then lo + hi else 0), Sum.elim labels (fun _ => center) j)) id i =
      Sum.elim (fun p => edgeDifference (fun j =>
        ((match j with | .inl _ => 0 | .inr _ => lo + hi), labels j)) id p) (fun _ => center) i := by
    rcases i with (left | right) | mid
    · rfl
    · rfl
    · have hbound : center ≤ lo + hi := by dsimp [center]; omega
      have hreflect : lo + hi - center = center := by dsimp [center]; omega
      cases rightRoot <;> simp [edgeDifference, Sum.elim, Nat.max_eq_left hbound,
        Nat.min_eq_right hbound, hreflect]
  rw [funext diff]
  exact (hdiffs.union hm disjoint).target_iff target

private def skipPairIndex (skip i : Nat) : Nat := if i < 2*skip then i else i+2

private theorem pairedLabel_withoutPair (lo hi n skip : Nat) (hn : n % 2 = 0)
    (hsize : hi + 1 = lo + n + 2) (hskip : 2*skip ≤ n) :
    BijectionBetween (fun i : Fin n => pairedLabel lo hi (skipPairIndex skip i.val))
      (fun x => lo ≤ x ∧ x ≤ hi ∧ x ≠ lo + skip ∧ x ≠ hi - skip) := by
  let low : Fin (n + 2) := ⟨2*skip, by omega⟩
  let high : Fin (n + 2) := ⟨2*skip+1, by omega⟩
  have lowLabel : pairedLabel lo hi low.val = lo + skip := by
    dsimp [low, pairedLabel]
    split <;> omega
  have highLabel : pairedLabel lo hi high.val = hi - skip := by
    dsimp [high, pairedLabel]
    split <;> omega
  have all := pairedLabel_bijective lo hi (n+2) (by omega)
  let lift (i : Fin n) : Fin (n+2) := ⟨skipPairIndex skip i.val, by
    have := i.isLt
    unfold skipPairIndex
    split <;> omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨hlo, hhi⟩ := all.1 (lift i)
    refine ⟨hlo, hhi, ?_, ?_⟩
    · intro equal
      have val : skipPairIndex skip i.val = 2*skip :=
        congrArg (@Fin.val (n+2)) (all.2.1 (lift i) low (equal.trans lowLabel.symm))
      unfold skipPairIndex at val
      split at val <;> omega
    · intro equal
      have val : skipPairIndex skip i.val = 2*skip+1 :=
        congrArg (@Fin.val (n+2)) (all.2.1 (lift i) high (equal.trans highLabel.symm))
      unfold skipPairIndex at val
      split at val <;> omega
  · intro i j equal
    have val : skipPairIndex skip i.val = skipPairIndex skip j.val :=
      congrArg (@Fin.val (n+2)) (all.2.1 (lift i) (lift j) equal)
    apply Fin.ext
    unfold skipPairIndex at val
    split at val <;> split at val <;> omega
  · intro x hx
    obtain ⟨i, equal⟩ := all.2.2 x ⟨hx.1, hx.2.1⟩
    have notLow : i.val ≠ 2*skip := by
      intro he
      have same : i = low := Fin.ext he
      exact hx.2.2.1 (equal.symm.trans (same ▸ lowLabel))
    have notHigh : i.val ≠ 2*skip+1 := by
      intro he
      have same : i = high := Fin.ext he
      exact hx.2.2.2 (equal.symm.trans (same ▸ highLabel))
    have ilt := i.isLt
    by_cases h : i.val < 2*skip
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      change pairedLabel lo hi (skipPairIndex skip i.val) = x
      simpa [skipPairIndex, h] using equal
    · refine ⟨⟨i.val-2, by omega⟩, ?_⟩
      change pairedLabel lo hi (skipPairIndex skip (i.val-2)) = x
      have other : ¬ i.val-2 < 2*skip := by omega
      have shift : i.val-2+2 = i.val := by omega
      simpa [skipPairIndex, other, shift] using equal

private theorem pairedLabel_reflection_skipping (lo hi a b skip : Nat)
    (hsize : hi + 1 = lo + 2*a + 2*b + 2) (i : Fin (2*b)) :
    lo + hi - pairedLabel lo hi (skipPairIndex skip (2*a + i.val)) =
      pairedLabel lo hi (skipPairIndex skip (2*a + (flipPairs i).val)) := by
  have bound := i.isLt
  unfold pairedLabel skipPairIndex flipPairs
  simp only
  split <;> split <;> split <;> split <;> split <;> omega

private theorem boolPairBijection (x y : Nat) (hne : x ≠ y) :
    BijectionBetween (fun b : Bool => if b then y else x) (fun z => z = x ∨ z = y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    cases b <;> simp
  · intro a b eq
    cases a <;> cases b <;> simp_all
  · intro z hz
    rcases hz with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-- The reserved odd-weight vertex and one endpoint fill a reflected pair.
The two endpoints split all other reflected pairs. -/
theorem final_reserved_vertex_pairs (lo hi a b w : Nat) (rightSide : Bool)
    (hsize : hi + 1 = lo + 2*a + 2*b + 2) (odd : w % 2 = 1) (wfit : w ≤ hi - lo) :
    ∃ label : (Fin (2*a) ⊕ Fin (2*b)) ⊕ Bool → Nat,
      BijectionBetween label (fun x => lo ≤ x ∧ x ≤ hi) ∧
      BijectionBetween
        (fun i => edgeDifference (fun j => ((match j with
          | .inl (.inl _) => 0
          | .inl (.inr _) => lo + hi
          | .inr false => if rightSide then lo + hi - w else w
          | .inr true => if rightSide then 0 else lo + hi), label j)) id i)
        (fun x => lo ≤ x ∧ x ≤ hi) := by
  classical
  let skip := (hi - lo - w)/2
  let left := lo + skip
  let right := hi - skip
  have skip_fit : 2*skip ≤ 2*a+2*b := by dsimp [skip]; omega
  have pair_left : lo ≤ left := by dsimp [left]; omega
  have pair_right : right ≤ hi := by dsimp [right]; omega
  have pair_gap : right = left + w := by dsimp [left, right, skip]; omega
  have reflected : lo + hi - left = right := by dsimp [left, right, skip]; omega
  have different : left ≠ right := by omega
  let slots := fun x => lo ≤ x ∧ x ≤ hi ∧ x ≠ left ∧ x ≠ right
  let pairSlots := fun x => x = left ∨ x = right
  obtain ⟨labels, hlabels, hdiffs⟩ := pairedRootBijections lo hi a b
    (fun i => pairedLabel lo hi (skipPairIndex skip i))
    (pairedLabel_reflection_skipping lo hi a b skip hsize)
    (slots := slots) (pairedLabel_withoutPair lo hi _ skip (by omega) (by omega) skip_fit)
    (fun _ h => h.2.1)
  let extra (pick : Bool) := if pick.xor rightSide then left else right
  let extraDiff (pick : Bool) := if pick then right else left
  have hl : BijectionBetween extra pairSlots := by
    cases rightSide
    · have formula : extra = fun b : Bool => if b then left else right := by
        funext picked
        cases picked <;> rfl
      rw [formula]
      exact (boolPairBijection right left (Ne.symm different)).target_iff (fun _ => or_comm)
    · have formula : extra = fun b : Bool => if b then right else left := by
        funext picked
        cases picked <;> rfl
      rw [formula]
      exact boolPairBijection left right different
  have hd : BijectionBetween extraDiff pairSlots := boolPairBijection left right different
  have disjoint (x : Nat) (hx : slots x) (hpair : pairSlots x) : False := by
    rcases hpair with he | he
    · exact hx.2.2.1 he
    · exact hx.2.2.2 he
  have target (x : Nat) : (slots x ∨ pairSlots x) ↔ lo ≤ x ∧ x ≤ hi := by
    have hiLeft : left ≤ hi := by omega
    have loRight : lo ≤ right := by omega
    by_cases lx : x = left
    · simp [pairSlots, lx, pair_left, hiLeft]
    · by_cases rx : x = right
      · simp [pairSlots, rx, loRight, pair_right]
      · simp [slots, pairSlots, lx, rx]
  refine ⟨Sum.elim labels extra, (hlabels.union hl disjoint).target_iff target, ?_⟩
  have diff (i : (Fin (2*a) ⊕ Fin (2*b)) ⊕ Bool) :
      edgeDifference (fun j => ((match j with
        | .inl (.inl _) => 0
        | .inl (.inr _) => lo + hi
        | .inr false => if rightSide then lo + hi - w else w
        | .inr true => if rightSide then 0 else lo + hi), Sum.elim labels extra j)) id i =
      Sum.elim (fun p => edgeDifference (fun j =>
        ((match j with | .inl _ => 0 | .inr _ => lo + hi), labels j)) id p) extraDiff i := by
    rcases i with (first | second) | pick
    · rfl
    · rfl
    · cases rightSide <;> cases pick <;> simp [Sum.elim, edgeDifference, extraDiff, extra]
      all_goals omega
  rw [funext diff]
  exact (hdiffs.union hd disjoint).target_iff target

#print axioms final_even_root_pairs
#print axioms final_root_pairs_and_center
#print axioms final_reserved_vertex_pairs

end NeonLeafExtension
