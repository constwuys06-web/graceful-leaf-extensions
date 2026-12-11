import NeonLeafExtension.Tree
import NeonLeafExtension.Coordinates

namespace NeonLeafExtension

private theorem Reach.crossingIndex {V : Type} {adj : V → V → Prop}
    {a b : V} (vs : List V) (p : Reach adj a b) (ha : a ∈ vs) (hb : b ∉ vs) :
    ∃ i, ∃ hi : i < vs.length, ∃ x ∉ vs, adj vs[i] x := by
  classical
  induction p with
  | nil => exact (hb ha).elim
  | @step start next _ edge _ ih =>
    by_cases seen : next ∈ vs
    · exact ih seen hb
    · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
      exact ⟨i, hi, next, seen, he ▸ edge⟩

private theorem leastIndex {P : Nat → Prop} (possible : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, j < i → ¬ P j := by
  classical
  have aux (bound : Nat) (someBelow : ∃ i ≤ bound, P i) :
      ∃ i, P i ∧ ∀ j, j < i → ¬ P j := by
    induction bound with
    | zero =>
      obtain ⟨i, hi, hp⟩ := someBelow
      have : i = 0 := by omega
      subst i
      exact ⟨0, hp, fun j hj => by omega⟩
    | succ j ih =>
      by_cases earlier : ∃ i ≤ j, P i
      · exact ih earlier
      · obtain ⟨i, hi, hp⟩ := someBelow
        have hni : ¬ i ≤ j := fun h => earlier ⟨i, h, hp⟩
        have heq : i = j+1 := by omega
        subst i
        exact ⟨j+1, hp, fun k hk hpk => earlier ⟨k, by omega, hpk⟩⟩
  obtain ⟨i, hi⟩ := possible
  exact aux i ⟨i, Nat.le_refl _, hi⟩

private def Exposed {V : Type} (adj : V → V → Prop) (vs : List V) (i : Nat) : Prop :=
  ∃ hi : i < vs.length, ∃ x ∉ vs, adj vs[i] x

private theorem getLastStep {V : Type} (vs : List V) (a : V) :
    (vs ++ [a])[vs.length]'(by simp) = a := by
  simp

private theorem getPreviousStep {V : Type} (vs : List V) (a : V) {i : Nat} (hi : i < vs.length) :
    (vs ++ [a])[i]'(by simp; omega) = vs[i] :=
  (List.getElem_append_left' hi [a]).symm

/-- The ordered frontier produced by breadth-first traversal from the root edge. -/
structure TwoRootOrder {m : Nat} (H : CoreGraph m) (first other unit : Fin m) where
  vertices : List (Fin m)
  parent : Nat → Nat
  length : vertices.length = m
  nodup : vertices.Nodup
  complete : ∀ v, v ∈ vertices
  starts : ∃ tail, vertices = [first, other, unit] ++ tail
  unitParent : parent 2 = 0
  earlier : ∀ i, 2 ≤ i → i < m → parent i < i
  adjacentParent : ∀ i (h2 : 2 ≤ i) (hi : i < m),
    H.Adj (getElem vertices (parent i) (by have := earlier i h2 hi; omega))
      (getElem vertices i (by omega))
  parentOrder : ∀ i j, 2 ≤ i → i < j → j < m → parent i ≤ parent j

/-- Choosing the earliest exposed vertex at every insertion keeps parent
indices nondecreasing. The root next to the prescribed unit precedes the
other root, so the unit can be inserted first. -/
theorem hasTwoRootOrder {m : Nat} {H : CoreGraph m} (tree : H.IsTree) (hm : 3 ≤ m)
    (first other unit : Fin m) (hfirst : H.Adj first unit)
    (three : ([first, other, unit] : List (Fin m)).Nodup) :
    Nonempty (TwoRootOrder H first other unit) := by
  classical
  have grow (r : Nat) (hr : r+3 ≤ m) :
    ∃ (vs : List (Fin m)) (p : Nat → Nat) (frontier : Nat),
      vs.length = r+3 ∧ vs.Nodup ∧ (∃ tail, vs = [first, other, unit] ++ tail) ∧ p 2 = 0 ∧
      (∀ i (_ : 2 ≤ i) (hi : i < vs.length), ∃ hp : p i < i,
        H.Adj (getElem vs (p i) (by omega)) vs[i]) ∧
      (∀ i j, 2 ≤ i → i < j → j < vs.length → p i ≤ p j) ∧
      (∀ i, 2 ≤ i → i < vs.length → p i ≤ frontier) ∧
      (∀ i, i < frontier → ¬ Exposed H.Adj vs i) := by
    induction r with
    | zero =>
      refine ⟨[first, other, unit], fun _ => 0, 0, rfl, three, ⟨[], rfl⟩, rfl, ?_, ?_, ?_, ?_⟩
      · intro i h2 hlt
        have eq : i = 2 := by simp at hlt; omega
        subst i
        exact ⟨by decide, hfirst⟩
      · intro i j ha hp hj
        exact Nat.le_refl 0
      · intro i ha hi
        exact Nat.le_refl 0
      · intro i h
        omega
    | succ r ih =>
      obtain ⟨vs, p, frontier, hv, hvs, hprefix, hu, linked, order, leFrontier, free⟩ :=
        ih (by omega)
      have unseen : ∃ b : Fin m, b ∉ vs := by
        apply Classical.byContradiction
        intro h
        have hsub : List.finRange m ⊆ vs := fun {b} _ =>
          Classical.byContradiction fun hb => h ⟨b, hb⟩
        have hle := (List.nodup_finRange m).length_le_of_subset hsub
        rw [List.length_finRange] at hle
        omega
      obtain ⟨b, hb⟩ := unseen
      obtain ⟨tail, ht⟩ := hprefix
      have hin : first ∈ vs := by rw [ht]; simp
      obtain ⟨j, ⟨hj, x, hx, edge⟩, earlierFree⟩ :=
        leastIndex (P := Exposed H.Adj vs) ((tree.connected first b).crossingIndex vs hin hb)
      let q (i : Nat) := if i < vs.length then p i else j
      have frontierLe : frontier ≤ j := by
        by_cases small : j < frontier
        · exact (free j small ⟨hj, x, hx, edge⟩).elim
        · omega
      have nextLength : (vs ++ [x]).length = vs.length + 1 := by simp
      refine ⟨vs ++ [x], q, j, by omega, ?_, ⟨tail ++ [x], by simp [ht]⟩, ?_, ?_, ?_, ?_, ?_⟩
      · refine List.nodup_append.mpr ⟨hvs, by simp, ?_⟩
        intro a ha b hb he
        have beq : b = x := List.mem_singleton.mp hb
        exact hx ((he.trans beq) ▸ ha)
      · simpa [q, show 2 < vs.length by omega] using hu
      · intro i h2 hi
        by_cases earlier : i < vs.length
        · obtain ⟨hp, hedge⟩ := linked i h2 earlier
          have qeq : q i = p i := by simp [q, earlier]
          refine ⟨qeq ▸ hp, ?_⟩
          have hqi : q i < vs.length := by omega
          rw [getPreviousStep vs x hqi, getPreviousStep vs x earlier]
          simpa only [q, ite_eq_left earlier] using hedge
        · have lengtheq : i = vs.length := by omega
          subst i
          have qeq : q vs.length = j := by simp [q]
          refine ⟨by omega, ?_⟩
          have hq : q vs.length < vs.length := by omega
          rw [getPreviousStep vs x hq, getLastStep]
          simpa [q] using edge
      · intro i k hi hik hk
        have iOld : i < vs.length := by omega
        by_cases kOld : k < vs.length
        · simpa [q, iOld, kOld] using order i k hi hik kOld
        · simp [q, iOld, kOld]
          exact Nat.le_trans (leFrontier i hi iOld) frontierLe
      · intro i hi hsize
        by_cases iOld : i < vs.length
        · simpa [q, iOld] using Nat.le_trans (leFrontier i hi iOld) frontierLe
        · simp [q, iOld]
      · intro i hi he
        obtain ⟨hbound, y, hy, hedge⟩ := he
        have iOld : i < vs.length := by omega
        apply earlierFree i hi
        refine ⟨iOld, y, fun mem => hy (List.mem_append.mpr (Or.inl mem)), ?_⟩
        simpa only [getPreviousStep vs x iOld] using hedge
  obtain ⟨vs, p, _, len, hn, hprefix, hu, linked, order, _, _⟩ :=
    grow (m-3) (by omega)
  have hlen : vs.length = m := by omega
  have complete (v : Fin m) : v ∈ vs := by
    apply Classical.byContradiction
    intro hmiss
    have hsub : v :: vs ⊆ List.finRange m := fun {x} _ => List.mem_finRange x
    have hle := (List.nodup_cons.mpr ⟨hmiss, hn⟩).length_le_of_subset hsub
    simp only [List.length_cons, List.length_finRange, hlen] at hle
    omega
  exact ⟨⟨vs, p, hlen, hn, complete, hprefix, hu,
    fun i h2 hi => (linked i h2 (by omega)).choose,
    fun i h2 hi => (linked i h2 (by omega)).choose_spec,
    fun i j hi hlt hj => order i j hi hlt (by omega)⟩⟩

def TwoRootOrder.coordinates {m : Nat} {H : CoreGraph m} {first other unit : Fin m}
    (order : TwoRootOrder H first other unit) (odd : Nat → Bool) (second : Nat)
    (second_not_unit : 3 ≤ second) (unit_odd : odd 2 = true)
    (only_two : ∀ i, 2 ≤ i → i < m → odd i = true → i = 2 ∨ i = second) :
    CoordinateLayout m order.parent odd :=
  orderedCoordinateLayout m order.parent odd second second_not_unit unit_odd only_two
    order.earlier order.parentOrder

/-- The ordered list of parent edges, including the initial root edge,
exhausts every undirected edge of the core. -/
theorem TwoRootOrder.exhaustsEdges {m : Nat} {H : CoreGraph m} {first other unit : Fin m}
    (order : TwoRootOrder H first other unit) (tree : H.IsTree) (rootEdge : H.Adj first other) :
    let parentIndex (i : Nat) := if i = 1 then 0 else order.parent i
    ∀ e : Fin H.edges.length, ∃ i, ∃ _ : 1 ≤ i, ∃ hi : i < m, ∃ hp : parentIndex i < i,
      let parent := getElem order.vertices (parentIndex i) (by have := order.length; omega)
      let child := getElem order.vertices i (by have := order.length; omega)
      H.ends e = (parent, child) ∨ H.ends e = (child, parent) := by
  classical
  dsimp only
  have size := order.length
  let row (i : Fin m) := order.vertices[i.val]'(by have := i.isLt; omega)
  have rowInj (i j : Fin m) (same : row i = row j) : i = j := by
    exact Fin.ext (order.nodup.eq_of_getElem_eq (by have := i.isLt; omega)
      (by have := j.isLt; omega) same)
  let child (i : Fin (m-1)) : Fin m := ⟨i.val+1, by have := i.isLt; omega⟩
  let parent (i : Fin (m-1)) : Fin m := ⟨if i.val+1 = 1 then 0 else order.parent (i.val+1), by
    have bound : i.val+1 < m := (child i).isLt
    split
    · omega
    · have earlier := order.earlier (i.val+1) (by omega) bound
      omega⟩
  have parentEarlier (i : Fin (m-1)) : (parent i).val < (child i).val := by
    have bound := (child i).isLt
    change i.val + 1 < m at bound
    change (if i.val+1 = 1 then 0 else order.parent (i.val+1)) < i.val+1
    split
    · omega
    · exact order.earlier _ (by omega) bound
  have each (i : Fin (m-1)) : H.Adj (row (parent i)) (row (child i)) := by
    by_cases initial : i.val+1 = 1
    · have zeroIndex : i.val = 0 := by omega
      obtain ⟨rest, hstart⟩ := order.starts
      have firstAt : (order.vertices[0]?) = some first := by simp [hstart]
      have otherAt : (order.vertices[1]?) = some other := by simp [hstart]
      have childAt : row (child i) = other := by
        have h := List.getElem?_eq_some_iff.mp otherAt
        obtain ⟨h, value⟩ := h
        simpa [row, child, zeroIndex] using value
      have parentAt : row (parent i) = first := by
        obtain ⟨h, value⟩ := List.getElem?_eq_some_iff.mp firstAt
        simpa [row, parent, zeroIndex] using value
      rwa [parentAt, childAt]
    · have bound : i.val+1 < m := (child i).isLt
      have nonzero : i.val ≠ 0 := by omega
      simpa [row, parent, child, nonzero] using order.adjacentParent (i.val+1) (by omega) bound
  let select (i : Fin (m-1)) := (each i).choose
  have spec (i : Fin (m-1)) :
      H.ends (select i) = (row (parent i), row (child i)) ∨
        H.ends (select i) = (row (child i), row (parent i)) := (each i).choose_spec
  have fixed (i j : Fin (m-1)) (eq : child i = child j) : i = j := by
    apply Fin.ext
    have he : i.val+1 = j.val+1 := congrArg (@Fin.val m) eq
    omega
  have crossed (i j : Fin (m-1)) (a : parent i = child j) (b : child i = parent j) : False := by
    have ai : (parent i).val = (child j).val := congrArg (@Fin.val m) a
    have bj : (child i).val = (parent j).val := congrArg (@Fin.val m) b
    have hi := parentEarlier i
    have hj := parentEarlier j
    omega
  have inj (i j : Fin (m-1)) (eq : select i = select j) : i = j := by
    rcases spec i with li | li <;> rcases spec j with lj | lj
    · exact fixed i j (rowInj _ _ (congrArg Prod.snd (li.symm.trans (eq ▸ lj))))
    · have h := li.symm.trans (eq ▸ lj)
      exact (crossed i j (rowInj _ _ (congrArg Prod.fst h)) (rowInj _ _ (congrArg Prod.snd h))).elim
    · have h := li.symm.trans (eq ▸ lj)
      exact (crossed i j (rowInj _ _ (congrArg Prod.snd h)) (rowInj _ _ (congrArg Prod.fst h))).elim
    · exact fixed i j (rowInj _ _ (congrArg Prod.fst (li.symm.trans (eq ▸ lj))))
  intro e
  let chosen := (List.finRange (m-1)).map select
  have choicesNodup : chosen.Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange (m-1)).imp fun neq eq => neq (inj _ _ eq))
  have inList : e ∈ chosen := by
    apply Classical.byContradiction
    intro missing
    have subset : e :: chosen ⊆ List.finRange H.edges.length := fun {x} _ => List.mem_finRange x
    have le := (List.nodup_cons.mpr ⟨missing, choicesNodup⟩).length_le_of_subset subset
    simp only [List.length_cons, List.length_finRange, List.length_map, chosen] at le
    have := tree.edgeCount
    omega
  obtain ⟨i, _, eq⟩ := List.mem_map.mp inList
  refine ⟨i.val+1, by omega, (child i).isLt, parentEarlier i, ?_⟩
  exact eq ▸ spec i

#print axioms hasTwoRootOrder
#print axioms TwoRootOrder.coordinates
#print axioms TwoRootOrder.exhaustsEdges

end NeonLeafExtension
