import NeonLeafExtension.Graph

namespace NeonLeafExtension

def AllowedAdj {V E : Type} (ends : E → V × V) (allowed : E → Prop) (x y : V) :=
  ∃ e, allowed e ∧ (ends e = (x, y) ∨ ends e = (y, x))

theorem allowedAdj_symm {V E : Type} {ends : E → V × V} {allowed : E → Prop} {x y : V}
    (h : AllowedAdj ends allowed x y) : AllowedAdj ends allowed y x := by
  obtain ⟨e, he, hd | hd⟩ := h
  · exact ⟨e, he, Or.inr hd⟩
  · exact ⟨e, he, Or.inl hd⟩

private theorem Reach.reverse {V : Type} {adj : V → V → Prop} {a b : V}
    (hs : ∀ {a b}, adj a b → adj b a) (p : Reach adj a b) : Reach adj b a := by
  induction p with
  | nil => exact .nil _
  | step edge _ ih => exact ih.trans (.step (hs edge) (.nil _))

private theorem Reach.cross {V : Type} {adj : V → V → Prop} {a b : V}
    (K : List V) (p : Reach adj a b) (ha : a ∈ K) (hb : b ∉ K) :
    ∃ x ∈ K, ∃ y ∉ K, adj x y := by
  classical
  induction p with
  | nil => exact (hb ha).elim
  | @step x y _ edge _ ih =>
    by_cases hy : y ∈ K
    · exact ih hy hb
    · exact ⟨x, ha, y, hy, edge⟩

private theorem outsideList {m : Nat} (vs : List (Fin m)) (hlt : vs.length < m) :
    ∃ b : Fin m, b ∉ vs := by
  apply Classical.byContradiction
  intro h
  have hsub : List.finRange m ⊆ vs := fun {b} _ =>
    Classical.byContradiction fun hb => h ⟨b, hb⟩
  have hle := (List.nodup_finRange m).length_le_of_subset hsub
  simp only [List.length_finRange] at hle
  omega

private theorem allMem {m : Nat} {vs : List (Fin m)}
    (hl : vs.length = m) (hn : vs.Nodup) (v : Fin m) : v ∈ vs := by
  apply Classical.byContradiction
  intro h
  have hs : v :: vs ⊆ List.finRange m := fun {_} _ => List.mem_finRange _
  have hle := (List.nodup_cons.mpr ⟨h, hn⟩).length_le_of_subset hs
  simp only [List.length_cons, List.length_finRange] at hle
  omega

/-- A connected spanning set with precisely one edge for each vertex after
the first. All edges are taken from the allowed set. -/
theorem connectedSpanning {m k : Nat} (ends : Fin k → Fin m × Fin m)
    (allowed : Fin k → Prop) (hm : 0 < m)
    (hc : ∀ u v, Reach (AllowedAdj ends allowed) u v) :
    ∃ es : List (Fin k), es.Nodup ∧ es.length = m - 1 ∧
      (∀ e ∈ es, allowed e) ∧
      ∀ u v, Reach (AllowedAdj ends (· ∈ es)) u v := by
  have grow (j : Nat) (hj : j < m) :
      ∃ (vs : List (Fin m)) (es : List (Fin k)),
        vs.Nodup ∧ vs.length = j + 1 ∧ es.Nodup ∧ es.length = j ∧
        (∀ e ∈ es, allowed e ∧ (ends e).1 ∈ vs ∧ (ends e).2 ∈ vs) ∧
        ∀ u ∈ vs, ∀ v ∈ vs, Reach (AllowedAdj ends (· ∈ es)) u v := by
    induction j with
    | zero =>
      let a : Fin m := ⟨0, hm⟩
      refine ⟨[a], [], by simp, by simp, by simp, by simp, by simp, ?_⟩
      intro u hu v hv
      simp only [List.mem_singleton] at hu hv
      subst u
      subst v
      exact .nil _
    | succ j ih =>
      obtain ⟨vs, es, hnv, hlv, hne, hle, he, hconn⟩ := ih (by omega)
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil vs (List.length_pos_iff.mp (by omega))
      obtain ⟨b, hb⟩ := outsideList vs (by omega)
      obtain ⟨x, hx, y, hy, e, hallow, hd⟩ := Reach.cross vs (hc a b) ha hb
      have hfresh : e ∉ es := by
        intro hin
        have ⟨_, inleft, inright⟩ := he e hin
        rcases hd with h | h
        · exact hy (by simpa [h] using inright)
        · exact hy (by simpa [h] using inleft)
      have lift {u v : Fin m} (p : Reach (AllowedAdj ends (· ∈ es)) u v) :
          Reach (AllowedAdj ends (· ∈ e :: es)) u v := by
        apply p.map id
        rintro i j ⟨f, hf, hd⟩
        exact .step ⟨f, by simp [hf], hd⟩ (.nil _)
      have hxy : AllowedAdj ends (· ∈ e :: es) x y := ⟨e, by simp, hd⟩
      refine ⟨y :: vs, e :: es, List.nodup_cons.mpr ⟨hy, hnv⟩, by simp [hlv],
        List.nodup_cons.mpr ⟨hfresh, hne⟩, by simp [hle], ?_, ?_⟩
      · intro f hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · rcases hd with hd | hd <;> simp [hallow, hd, hx]
        · obtain ⟨hf, hl, hr⟩ := he f hf
          exact ⟨hf, by simp [hl], by simp [hr]⟩
      · intro u hu v hv
        simp only [List.mem_cons] at hu hv
        rcases hu with rfl | hu <;> rcases hv with rfl | hv
        · exact .nil _
        · exact .step (allowedAdj_symm hxy) (lift (hconn x hx v hv))
        · exact (lift (hconn u hu x hx)).trans (.step hxy (.nil _))
        · exact lift (hconn u hu v hv)
  obtain ⟨vs, es, hnv, hlv, hne, hle, he, hconn⟩ := grow (m - 1) (by omega)
  have hall := allMem (by omega : vs.length = m) hnv
  exact ⟨es, hne, hle, fun e h => (he e h).1, fun u v => hconn u (hall u) v (hall v)⟩

/-- No edge has an alternative path between its endpoints after its deletion. -/
def Acyclic {V E : Type} (ends : E → V × V) : Prop :=
  ∀ e, ¬ Reach (AllowedAdj ends (· ≠ e)) (ends e).1 (ends e).2

/-- A path whose listed vertices are distinct, including both endpoints. -/
inductive SimplePath {V : Type} (adj : V → V → Prop) : V → V → List V → Prop where
  | nil (a : V) : SimplePath adj a a [a]
  | step {a b c : V} {tail : List V} : adj a b → SimplePath adj b c tail →
      a ∉ tail → SimplePath adj a c (a :: tail)

theorem SimplePath.reach {V : Type} {adj : V → V → Prop} {a b : V} {vs : List V}
    (p : SimplePath adj a b vs) : Reach adj a b := by
  induction p with
  | nil => exact .nil _
  | step edge _ _ ih => exact .step edge ih

private theorem SimplePath.suffix {V : Type} {adj : V → V → Prop} {a b v : V} {vs : List V}
    (p : SimplePath adj a b vs) (hv : v ∈ vs) : ∃ tail, SimplePath adj v b tail := by
  induction p with
  | nil a =>
    have : v = a := List.mem_singleton.mp hv
    subst v
    exact ⟨[a], .nil a⟩
  | @step x y z tail edge path fresh ih =>
    rcases List.mem_cons.mp hv with rfl | htail
    · exact ⟨v :: tail, .step edge path fresh⟩
    · exact ih htail

theorem Reach.simple {V : Type} {adj : V → V → Prop} {a b : V}
    (p : Reach adj a b) : ∃ vs, SimplePath adj a b vs := by
  classical
  induction p with
  | nil a => exact ⟨[a], .nil a⟩
  | @step x y z edge _ ih =>
    obtain ⟨tail, simple⟩ := ih
    by_cases hx : x ∈ tail
    · exact simple.suffix hx
    · exact ⟨x :: tail, .step edge simple hx⟩

private theorem SimplePath.length_pos {V : Type} {adj : V → V → Prop} {a b : V}
    {vs : List V} (p : SimplePath adj a b vs) : 0 < vs.length := by
  cases p <;> simp

private theorem SimplePath.length_ge_three {V : Type} {adj : V → V → Prop} {a b : V}
    {vs : List V} (p : SimplePath adj a b vs) (different : a ≠ b) (noEdge : ¬ adj a b) :
    3 ≤ vs.length := by
  cases p with
  | nil a => exact (different rfl).elim
  | step edge tail fresh =>
    cases tail with
    | nil => exact (noEdge edge).elim
    | step _ remaining _ =>
      have h := remaining.length_pos
      simp only [List.length_cons]
      omega

/-- A simple cycle through `e` consists of a simple path avoiding `e` and the
closing edge `e`. The three vertices exclude loops and two-edge traversals. -/
def SimpleCycleThrough {V E : Type} (ends : E → V × V) (e : E) : Prop :=
  ∃ vs, 3 ≤ vs.length ∧ SimplePath (AllowedAdj ends (· ≠ e)) (ends e).1 (ends e).2 vs

theorem acyclic_iff_no_simple_cycle {V E : Type} {ends : E → V × V} (simple : IsSimple ends) :
    Acyclic ends ↔ ∀ e, ¬ SimpleCycleThrough ends e := by
  constructor
  · intro acyclic e alleged
    obtain ⟨vs, _, path⟩ := alleged
    exact acyclic e path.reach
  · intro noCycle e alleged
    obtain ⟨vs, path⟩ := alleged.simple
    have noEdge : ¬ AllowedAdj ends (· ≠ e) (ends e).1 (ends e).2 := by
      rintro ⟨f, different, edge⟩
      exact different (simple.unique f e edge)
    exact noCycle e ⟨vs, path.length_ge_three (simple.loopless e) noEdge, path⟩

private theorem Reach.first {V : Type} {adj : V → V → Prop} {a b : V}
    (p : Reach adj a b) (different : a ≠ b) : ∃ c, adj a c := by
  cases p with
  | nil => exact (different rfl).elim
  | step edge _ => exact ⟨_, edge⟩

theorem extendedAcyclic_iff {m : Nat} {H : CoreGraph m} {count : Fin m → Nat} :
    Acyclic (extendedEnds H count) ↔ Acyclic H.ends := by
  constructor
  · intro hall e he
    apply hall (.inl e)
    apply he.map Sum.inl
    rintro x y ⟨f, hf, hd | hd⟩
    · exact .step ⟨.inl f, fun h => hf (Sum.inl.inj h), Or.inl (by simp [extendedEnds, hd])⟩ (.nil _)
    · exact .step ⟨.inl f, fun h => hf (Sum.inl.inj h), Or.inr (by simp [extendedEnds, hd])⟩ (.nil _)
  · intro hall e he
    cases e with
    | inl e =>
      apply hall e
      apply he.map attachParent
      rintro x y ⟨f, hf, hd | hd⟩
      · cases f with
        | inl f =>
          have h := congrArg (fun p => (attachParent p.1, attachParent p.2)) hd
          exact .step ⟨f, fun hne => hf (congrArg Sum.inl hne), Or.inl h⟩ (.nil _)
        | inr f =>
          have ha : f.1 = attachParent x := congrArg (fun p : ExtendedVertex count × ExtendedVertex count => attachParent p.1) hd
          have hb : f.1 = attachParent y := congrArg (fun p : ExtendedVertex count × ExtendedVertex count => attachParent p.2) hd
          rw [← ha, ← hb]
          exact .nil _
      · cases f with
        | inl f =>
          have h := congrArg (fun p => (attachParent p.1, attachParent p.2)) hd
          exact .step ⟨f, fun hne => hf (congrArg Sum.inl hne), Or.inr h⟩ (.nil _)
        | inr f =>
          have ha : f.1 = attachParent y := congrArg (fun p : ExtendedVertex count × ExtendedVertex count => attachParent p.1) hd
          have hb : f.1 = attachParent x := congrArg (fun p : ExtendedVertex count × ExtendedVertex count => attachParent p.2) hd
          rw [← ha, ← hb]
          exact .nil _
    | inr leaf =>
      have back := he.reverse allowedAdj_symm
      have different : (Sum.inr leaf : ExtendedVertex count) ≠ Sum.inl leaf.1 := by
        intro h
        cases h
      obtain ⟨a, f, hf, hd | hd⟩ := back.first different
      · have bad := congrArg Prod.fst hd
        cases f <;> cases bad
      · cases f with
        | inl f => cases (congrArg Prod.snd hd)
        | inr f =>
          have same : f = leaf := Sum.inr.inj (congrArg Prod.snd hd)
          exact hf (congrArg Sum.inr same)

theorem CoreGraph.isTree_iff_connected_acyclic {m : Nat} (H : CoreGraph m) :
    H.IsTree ↔ 0 < m ∧ IsSimple H.ends ∧ (∀ a b, Reach H.Adj a b) ∧ Acyclic H.ends := by
  constructor
  · intro ht
    refine ⟨ht.positiveOrder, ht.simple, ht.connected, ?_⟩
    intro e alternative
    have afterDeleting (a b : Fin m) : Reach (AllowedAdj H.ends (· ≠ e)) a b := by
      apply (ht.connected a b).map id
      rintro u v ⟨f, hd⟩
      by_cases hf : f = e
      · subst f
        rcases hd with hd | hd
        · simpa [id, hd] using alternative
        · simpa [id, hd] using alternative.reverse allowedAdj_symm
      · exact .step ⟨f, hf, hd⟩ (.nil _)
    obtain ⟨es, hn, hl, he, _⟩ :=
      connectedSpanning H.ends (· ≠ e) ht.positiveOrder afterDeleting
    have heout : e ∉ es := fun hin => he e hin rfl
    have hsub : e :: es ⊆ List.finRange H.edges.length := fun {j} _ => List.mem_finRange j
    have hle := (List.nodup_cons.mpr ⟨heout, hn⟩).length_le_of_subset hsub
    simp only [List.length_cons, List.length_finRange] at hle
    have := ht.edgeCount
    omega
  · rintro ⟨hm, hs, hc, ha⟩
    have hc' (a b : Fin m) : Reach (AllowedAdj H.ends (fun _ => True)) a b := by
      apply (hc a b).map id
      rintro u v ⟨e, hd⟩
      exact .step ⟨e, True.intro, hd⟩ (.nil _)
    obtain ⟨es, hn, hl, _, span⟩ := connectedSpanning H.ends (fun _ => True) hm hc'
    have hall (e : Fin H.edges.length) : e ∈ es := by
      apply Classical.byContradiction
      intro hmiss
      apply ha e
      apply (span (H.ends e).1 (H.ends e).2).map id
      rintro u v ⟨f, hf, hd⟩
      exact .step ⟨f, fun he => hmiss (he ▸ hf), hd⟩ (.nil _)
    have hsub₁ : List.finRange H.edges.length ⊆ es := fun {e} _ => hall e
    have hsub₂ : es ⊆ List.finRange H.edges.length := fun {e} _ => List.mem_finRange e
    have hle₁ := (List.nodup_finRange H.edges.length).length_le_of_subset hsub₁
    have hle₂ := hn.length_le_of_subset hsub₂
    simp only [List.length_finRange] at hle₁ hle₂
    exact ⟨hm, hs, hc, by omega⟩

#print axioms connectedSpanning
#print axioms CoreGraph.isTree_iff_connected_acyclic
#print axioms acyclic_iff_no_simple_cycle
#print axioms extendedAcyclic_iff

end NeonLeafExtension

