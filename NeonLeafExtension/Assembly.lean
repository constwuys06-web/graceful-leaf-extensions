import NeonLeafExtension.Graph

namespace NeonLeafExtension

theorem BijectionBetween.union {A B T : Type} {f : A → T} {g : B → T}
    {S U : T → Prop} (hf : BijectionBetween f S) (hg : BijectionBetween g U)
    (disjoint : ∀ t, S t → U t → False) :
    BijectionBetween (Sum.elim f g) (fun t => S t ∨ U t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    cases a with
    | inl a => exact Or.inl (hf.1 a)
    | inr a => exact Or.inr (hg.1 a)
  · intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (hf.2.1 a b hab)
      | inr b =>
        change f a = g b at hab
        exact (disjoint _ (hf.1 a) (hab.symm ▸ hg.1 b)).elim
    | inr a =>
      cases b with
      | inl b =>
        change g a = f b at hab
        exact (disjoint _ (hab.symm ▸ hf.1 b) (hg.1 a)).elim
      | inr b => exact congrArg Sum.inr (hg.2.1 a b hab)
  · intro t ht
    rcases ht with ht | ht
    · obtain ⟨a, ha⟩ := hf.2.2 t ht
      exact ⟨.inl a, ha⟩
    · obtain ⟨b, hb⟩ := hg.2.2 t ht
      exact ⟨.inr b, hb⟩

theorem BijectionBetween.target_iff {A T : Type} {f : A → T} {S U : T → Prop}
    (h : BijectionBetween f S) (hu : ∀ a, S a ↔ U a) : BijectionBetween f U :=
  ⟨fun a => (hu _).mp (h.1 a), h.2.1, fun a ha => h.2.2 a ((hu _).mpr ha)⟩

theorem BijectionBetween.precompose {A B T : Type} {f : B → T} {S : T → Prop}
    (h : BijectionBetween f S) (i : A → B)
    (inj : ∀ a b, i a = i b → a = b) (surj : ∀ b, ∃ a, i a = b) :
    BijectionBetween (fun a => f (i a)) S := by
  refine ⟨fun a => h.1 (i a), fun a b he => inj a b (h.2.1 _ _ he), ?_⟩
  intro t ht
  obtain ⟨b, hb⟩ := h.2.2 t ht
  obtain ⟨a, ha⟩ := surj b
  exact ⟨a, (congrArg f ha).trans hb⟩

section LeafSplit

variable {m : Nat} (used rem : Fin m → Nat)

def splitLeaf (leaf : NewLeaf (fun a => used a + rem a)) : NewLeaf used ⊕ NewLeaf rem :=
  if h : leaf.2.val < used leaf.1 then
    .inl ⟨leaf.1, ⟨leaf.2.val, h⟩⟩
  else
    .inr ⟨leaf.1, ⟨leaf.2.val - used leaf.1, by
      have bound : leaf.2.val < used leaf.1 + rem leaf.1 := leaf.2.isLt
      omega⟩⟩

def joinLeaf : NewLeaf used ⊕ NewLeaf rem → NewLeaf (fun a => used a + rem a)
  | .inl ⟨v, i⟩ => ⟨v, ⟨i.val, by
      change i.val < used v + rem v
      have := i.isLt
      omega⟩⟩
  | .inr ⟨v, i⟩ => ⟨v, ⟨used v + i.val, by
      change used v + i.val < used v + rem v
      have := i.isLt
      omega⟩⟩

@[simp] theorem join_split_leaf (a) : joinLeaf used rem (splitLeaf used rem a) = a := by
  rcases a with ⟨v, i⟩
  unfold splitLeaf
  split
  · rfl
  · rename_i h
    dsimp [joinLeaf]
    congr 1
    apply Fin.ext
    change used v + (i.val - used v) = i.val
    change ¬ i.val < used v at h
    omega

@[simp] theorem split_join_leaf (a) : splitLeaf used rem (joinLeaf used rem a) = a := by
  rcases a with ⟨v, i⟩ | ⟨v, i⟩
  · simp [joinLeaf, splitLeaf, i.isLt]
  · simp [joinLeaf, splitLeaf, Nat.not_lt.mpr (Nat.le_add_right _ _)]

def splitExtension {A : Type} (a : A ⊕ NewLeaf (fun v => used v + rem v)) :
    (A ⊕ NewLeaf used) ⊕ NewLeaf rem :=
  match a with
  | .inl a => .inl (.inl a)
  | .inr leaf => (splitLeaf used rem leaf).map Sum.inr id

def joinExtension {A : Type} (a : (A ⊕ NewLeaf used) ⊕ NewLeaf rem) :
    A ⊕ NewLeaf (fun v => used v + rem v) :=
  match a with
  | .inl (.inl a) => .inl a
  | .inl (.inr leaf) => .inr (joinLeaf used rem (.inl leaf))
  | .inr leaf => .inr (joinLeaf used rem (.inr leaf))

@[simp] theorem join_split_extension {A : Type} (a : A ⊕ NewLeaf (fun v => used v + rem v)) :
    joinExtension used rem (splitExtension used rem a) = a := by
  cases a with
  | inl a => rfl
  | inr leaf =>
    have h := join_split_leaf used rem leaf
    cases hs : splitLeaf used rem leaf with
    | inl l =>
      rw [hs] at h
      simpa [splitExtension, joinExtension, hs, Sum.map] using congrArg (@Sum.inr A _) h
    | inr l =>
      rw [hs] at h
      simpa [splitExtension, joinExtension, hs, Sum.map] using congrArg (@Sum.inr A _) h

@[simp] theorem split_join_extension {A : Type} (a : (A ⊕ NewLeaf used) ⊕ NewLeaf rem) :
    splitExtension used rem (joinExtension used rem a) = a := by
  rcases a with (a | leaf) | leaf
  · rfl
  · simp [joinExtension, splitExtension]
  · simp [joinExtension, splitExtension]

end LeafSplit

/-- The labels of the supplied leaves and their edges cover the same set. -/
structure LeafSlots {m : Nat} (core : Fin m → Nat) (count : Fin m → Nat)
    (slots : Nat → Prop) where
  label : NewLeaf count → Nat
  labels : BijectionBetween label slots
  diffs : BijectionBetween (fun leaf => edgeDifference
    (fun l : NewLeaf count => (core l.1, label l)) id leaf) slots

def ownerCount {I : Type} {m : Nat} (entries : List I) (owner : I → Fin m) (v : Fin m) : Nat :=
  (entries.filter fun x => owner x == v).length

/-- Reindex a slot-based construction by the actual numbered leaves at each
parent. Computing these counts by filtering is used for the proof interface. -/
def LeafSlots.ofOwners {I : Type} {m : Nat} {slots : Nat → Prop} (core : Fin m → Nat)
    (entries : List I) (nodup : entries.Nodup) (complete : ∀ x, x ∈ entries)
    (owner : I → Fin m) (labels : I → Nat)
    (labelBijection : BijectionBetween labels slots)
    (diffBijection : BijectionBetween
      (fun i => edgeDifference (fun x => (core (owner x), labels x)) id i) slots) :
    LeafSlots core (ownerCount entries owner) slots := by
  let place (l : NewLeaf (ownerCount entries owner)) :=
    (entries.filter fun x => owner x == l.1)[l.2.val]'l.2.isLt
  have sameParent (l : NewLeaf (ownerCount entries owner)) : owner (place l) = l.1 := by
    have member : place l ∈ entries.filter (fun x => owner x == l.1) := List.getElem_mem l.2.isLt
    exact beq_iff_eq.mp (List.mem_filter.mp member).2
  have placeInj (a b : NewLeaf (ownerCount entries owner)) (eq : place a = place b) : a = b := by
    rcases a with ⟨a, i⟩
    rcases b with ⟨b, j⟩
    have owners : a = b := (sameParent ⟨a, i⟩).symm.trans ((congrArg owner eq).trans (sameParent ⟨b, j⟩))
    subst b
    have filtered := nodup.sublist (List.filter_sublist (p := fun x => owner x == a))
    exact congrArg (Sigma.mk a) (Fin.ext (filtered.eq_of_getElem_eq i.isLt j.isLt eq))
  have placeSurj (x : I) : ∃ leaf, place leaf = x := by
    have hx : x ∈ entries.filter (fun y => owner y == owner x) := List.mem_filter.mpr ⟨complete x, by simp⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨owner x, ⟨i, hi⟩⟩, he⟩
  refine ⟨fun l => labels (place l), labelBijection.precompose place placeInj placeSurj, ?_⟩
  have sameGap (l : NewLeaf (ownerCount entries owner)) :
      edgeDifference (fun x : NewLeaf (ownerCount entries owner) => (core x.1, labels (place x))) id l =
      edgeDifference (fun x => (core (owner x), labels x)) id (place l) := by
    simp [edgeDifference, sameParent]
  rw [funext sameGap]
  exact diffBijection.precompose place placeInj placeSurj

/-- Add an independently filled leaf interval to a partially labeled core extension. -/
def appendLeafSlots {m : Nat} (used rem : Fin m → Nat)
    (old : ExtendedVertex used → Nat) {slots : Nat → Prop}
    (block : LeafSlots (fun v => old (.inl v)) rem slots) :
    ExtendedVertex (fun a => used a + rem a) → Nat :=
  fun a => Sum.elim old block.label (splitExtension used rem a)

private theorem appendDifference {m : Nat} (H : CoreGraph m) (used rem : Fin m → Nat)
    (old : ExtendedVertex used → Nat) {slots : Nat → Prop}
    (block : LeafSlots (fun v => old (.inl v)) rem slots)
    (e : ExtendedEdge H (fun a => used a + rem a)) :
    edgeDifference (extendedEnds H _) (appendLeafSlots used rem old block) e =
      Sum.elim (edgeDifference (extendedEnds H used) old)
        (edgeDifference (fun l : NewLeaf rem => (old (.inl l.1), block.label l)) id)
        (splitExtension used rem e) := by
  cases e with
  | inl e => rfl
  | inr leaf =>
    rcases leaf with ⟨v, i⟩
    by_cases ht : i.val < used v
    · simp [edgeDifference, appendLeafSlots, extendedEnds, splitExtension, splitLeaf, ht, Sum.map, Sum.elim]
    · simp [edgeDifference, appendLeafSlots, extendedEnds, splitExtension, splitLeaf, ht, Sum.map, Sum.elim]

/-- Disjoint layers can be assembled while preserving individual leaf identities. -/
theorem appendLeafSlots_bijections {m : Nat} (H : CoreGraph m) (used rem : Fin m → Nat)
    (old : ExtendedVertex used → Nat) {slots S D : Nat → Prop}
    (labels : BijectionBetween old S)
    (diffs : BijectionBetween (edgeDifference (extendedEnds H used) old) D)
    (block : LeafSlots (fun v => old (.inl v)) rem slots)
    (ldisj : ∀ x, S x → slots x → False)
    (ddisj : ∀ x, D x → slots x → False) :
    BijectionBetween (appendLeafSlots used rem old block) (fun x => S x ∨ slots x) ∧
    BijectionBetween (edgeDifference (extendedEnds H _) (appendLeafSlots used rem old block))
      (fun x => D x ∨ slots x) := by
  have injective {A : Type} (a b : A ⊕ NewLeaf (fun v => used v + rem v))
      (h : splitExtension used rem a = splitExtension used rem b) : a = b := by
    simpa using congrArg (joinExtension used rem) h
  have surjective {A : Type} (b : (A ⊕ NewLeaf used) ⊕ NewLeaf rem) :
      ∃ a, splitExtension used rem a = b := ⟨joinExtension used rem b, split_join_extension _ _ _⟩
  constructor
  · exact (labels.union block.labels ldisj).precompose _ injective surjective
  · simp only [funext (appendDifference H used rem old block)]
    exact (diffs.union block.diffs ddisj).precompose _ injective surjective

/-- A state extension with the same unused label and difference slots. -/
structure PartialExtension {m : Nat} (H : CoreGraph m) (demand : Fin m → Nat)
    (available : Nat → Prop) where
  used : Fin m → Nat
  remaining : Fin m → Nat
  counts : ∀ a, used a + remaining a = demand a
  label : ExtendedVertex used → Nat
  labels : BijectionBetween label (fun x => x < m + totalLeaves demand ∧ ¬ available x)
  diffs : BijectionBetween (edgeDifference (extendedEnds H used) label)
    (fun x => 0 < x ∧ x < m + totalLeaves demand ∧ ¬ available x)

def PartialExtension.coreLabels {m : Nat} {H : CoreGraph m} {demand : Fin m → Nat}
    {available : Nat → Prop} (state : PartialExtension H demand available) : Fin m → Nat :=
  fun v => state.label (.inl v)

/-- Attach one disjoint block to a state extension and reduce the unused set accordingly. -/
def PartialExtension.addBlock {m : Nat} {H : CoreGraph m} {demand : Fin m → Nat}
    {available now : Nat → Prop} (state : PartialExtension H demand available)
    (use after : Fin m → Nat) (partition : ∀ v, use v + after v = state.remaining v)
    (block : LeafSlots state.coreLabels use now)
    (within : ∀ x, now x → available x ∧ 0 < x ∧ x < m + totalLeaves demand) :
    PartialExtension H demand (fun x => available x ∧ ¬ now x) := by
  classical
  have split := appendLeafSlots_bijections H state.used use state.label state.labels
    state.diffs block (fun x hx hn => hx.2 (within x hn).1)
    (fun x hx hn => hx.2.2 (within x hn).1)
  refine ⟨fun v => state.used v + use v, after, ?_,
    appendLeafSlots state.used use state.label block, ?_, ?_⟩
  · intro v
    rw [Nat.add_assoc, partition, state.counts]
  · apply split.1.target_iff
    intro x
    by_cases hn : now x
    · simp [hn, (within x hn).2.2]
    · simp [hn]
  · apply split.2.target_iff
    intro x
    by_cases hn : now x
    · simp [hn, (within x hn).2.1, (within x hn).2.2]
    · simp [hn]

/-- A filled remainder certifies both spectra of the specified expanded graph. -/
theorem PartialExtension.finish {m : Nat} {H : CoreGraph m} {demand : Fin m → Nat}
    {available : Nat → Prop} (state : PartialExtension H demand available)
    (block : LeafSlots state.coreLabels state.remaining available)
    (within : ∀ x, available x → 0 < x ∧ x < m + totalLeaves demand) :
    HasGracefulLabeling (extendedEnds H demand) (m + totalLeaves demand) := by
  classical
  let full := state.addBlock state.remaining (fun _ => 0)
    (fun v => Nat.add_zero _) block (fun x h => ⟨h, within x h⟩)
  have count_eq : full.used = demand := funext (fun v => by simpa [full, PartialExtension.addBlock] using full.counts v)
  have h : HasGracefulLabeling (extendedEnds H full.used) (m + totalLeaves demand) := by
    refine ⟨full.label, full.labels.target_iff ?_, full.diffs.target_iff ?_⟩
    · intro x
      change (x < m + totalLeaves demand ∧ ¬ (available x ∧ ¬ available x)) ↔ _
      simp
    · intro x
      change (0 < x ∧ x < m + totalLeaves demand ∧ ¬ (available x ∧ ¬ available x)) ↔ _
      simp
  rwa [count_eq] at h

#print axioms appendLeafSlots_bijections
#print axioms LeafSlots.ofOwners
#print axioms PartialExtension.addBlock
#print axioms PartialExtension.finish

end NeonLeafExtension

