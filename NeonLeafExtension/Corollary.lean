import NeonLeafExtension.Graph

namespace NeonLeafExtension

private theorem sumMapAdd {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun a => f a + g a)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sumMapConst {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = c * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add, Nat.add_comm]

private theorem sumMapMul {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map (fun a => c * f a)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem sumMapBound {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

private theorem sumMapCongr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a = g a) : (xs.map f).sum = (xs.map g).sum :=
  Nat.le_antisymm (sumMapBound xs f g fun a ha => Nat.le_of_eq (h a ha))
    (sumMapBound xs g f fun a ha => Nat.le_of_eq (h a ha).symm)

private theorem sumIndicator {α : Type} [DecidableEq α] (xs : List α) (a : α) :
    (xs.map (fun x => if x = a then (1 : Nat) else 0)).sum = xs.count a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = a <;> simp [hx, ih, Nat.add_comm]

private theorem countTwoEnds {m : Nat} (a b : Fin m) (hab : a ≠ b) :
    ((List.finRange m).map (fun x => if (a == x || b == x) then (1 : Nat) else 0)).sum = 2 := by
  calc
    _ = ((List.finRange m).map (fun x => (if x = a then 1 else 0) + (if x = b then 1 else 0))).sum := by
      apply sumMapCongr
      intro x _
      by_cases ha : x = a <;> by_cases hb : x = b
      · exact (hab (ha.symm.trans hb)).elim
      · simp [ha, hab]
      · simp [hb, Ne.symm hab]
      · simp [ha, hb, Ne.symm ha, Ne.symm hb]
    _ = 2 := by
      rw [sumMapAdd, sumIndicator, sumIndicator,
        (List.nodup_finRange m).count, (List.nodup_finRange m).count]
      simp [List.mem_finRange]

private theorem sumDegrees {m : Nat} (edges : List (Fin m × Fin m))
    (loopless : ∀ e ∈ edges, e.1 ≠ e.2) :
    ((List.finRange m).map (CoreGraph.degree ⟨edges⟩)).sum = 2 * edges.length := by
  induction edges with
  | nil =>
    change ((List.finRange m).map (fun _ => 0)).sum = 0
    simpa using sumMapConst (List.finRange m) 0
  | cons edge edges ih =>
    have tail := ih (fun e he => loopless e (by simp [he]))
    have heads := countTwoEnds edge.1 edge.2 (loopless edge (by simp))
    calc
      _ = ((List.finRange m).map (fun x =>
          (if (edge.1 == x || edge.2 == x) then 1 else 0) +
          CoreGraph.degree ⟨edges⟩ x)).sum := by
        apply sumMapCongr
        intro x _
        unfold CoreGraph.degree
        by_cases h : (edge.1 == x || edge.2 == x) = true <;> simp [h, Nat.add_comm]
      _ = 2 * (edge :: edges).length := by rw [sumMapAdd, heads, tail]; simp; omega

theorem CoreGraph.handshake {m : Nat} {H : CoreGraph m} (h : IsTree H) :
    ((List.finRange m).map H.degree).sum = 2 * (m - 1) := by
  have loopless (e : Fin m × Fin m) (he : e ∈ H.edges) : e.1 ≠ e.2 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    exact h.simple.loopless ⟨i, hi⟩
  rw [show m - 1 = H.edges.length by have := h.edgeCount; omega]
  exact sumDegrees H.edges loopless

private theorem Reach.firstEdge {V : Type} {adj : V → V → Prop} {a b : V}
    (p : Reach adj a b) (hne : a ≠ b) : ∃ c, adj a c := by
  cases p with
  | nil => exact (hne rfl).elim
  | step edge _ => exact ⟨_, edge⟩

private theorem CoreGraph.degree_pos {m : Nat} {H : CoreGraph m} (h : IsTree H)
    (hm : 2 ≤ m) (a : Fin m) : 0 < H.degree a := by
  let b : Fin m := ⟨if a.val = 0 then 1 else 0, by split <;> omega⟩
  have hab : a ≠ b := by
    intro he
    have hv := congrArg Fin.val he
    change a.val = (if a.val = 0 then 1 else 0) at hv
    split at hv <;> omega
  obtain ⟨e, he⟩ : ∃ e, H.ends e = (a, (H.ends e).2) ∨ H.ends e = ((H.ends e).1, a) := by
    obtain ⟨c, e, he | he⟩ := (h.connected a b).firstEdge hab
    · exact ⟨e, Or.inl (by simp [he])⟩
    · exact ⟨e, Or.inr (by simp [he])⟩
  rw [CoreGraph.degree, List.length_filter_pos_iff]
  refine ⟨H.ends e, List.getElem_mem e.isLt, ?_⟩
  rcases he with hleft | hright
  · simp [show (H.ends e).1 = a from congrArg Prod.fst hleft]
  · simp [show (H.ends e).2 = a from congrArg Prod.snd hright]

theorem CoreGraph.sum_degree_sub_one {m : Nat} {H : CoreGraph m}
    (h : IsTree H) (hm : 2 ≤ m) :
    ((List.finRange m).map (fun a => H.degree a - 1)).sum = m - 2 := by
  have hstep : ((List.finRange m).map (fun a => H.degree a - 1 + 1)).sum =
      ((List.finRange m).map H.degree).sum := by
    apply sumMapCongr
    intro a _
    have := CoreGraph.degree_pos h hm a
    omega
  rw [sumMapAdd, sumMapConst, List.length_finRange, CoreGraph.handshake h] at hstep
  omega

private theorem Reach.crossing {V : Type} {adj : V → V → Prop} {a b : V}
    (K : List V) (p : Reach adj a b) (ha : a ∈ K) (hb : b ∉ K) :
    ∃ x ∈ K, ∃ y ∉ K, adj x y := by
  classical
  induction p with
  | nil => exact (hb ha).elim
  | @step x y _ edge _ ih =>
    by_cases hy : y ∈ K
    · exact ih hy hb
    · exact ⟨x, ha, y, hy, edge⟩

private def Inside {m : Nat} (H : CoreGraph m) (K : List (Fin m)) :=
  fun x y => x ∈ K ∧ y ∈ K ∧ H.Adj x y

private theorem enlarge {m : Nat} (H : CoreGraph m) (h : H.IsTree)
    (K : List (Fin m)) (hn : 0 < K.length) (hlt : K.length < m)
    (hc : ∀ a ∈ K, ∀ b ∈ K, Reach (Inside H K) a b) :
    ∃ y ∉ K, ∀ a ∈ y :: K, ∀ b ∈ y :: K, Reach (Inside H (y :: K)) a b := by
  classical
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil K (List.length_pos_iff.mp hn)
  have outside : ∃ b : Fin m, b ∉ K := by
    apply Classical.byContradiction
    intro hall
    have all : ∀ b : Fin m, b ∈ K := fun b => Classical.byContradiction fun h => hall ⟨b, h⟩
    have hl := (List.nodup_finRange m).length_le_of_subset (fun x _ => all x)
    exact Nat.not_le_of_gt hlt (by simpa using hl)
  obtain ⟨b, hb⟩ := outside
  obtain ⟨x, hx, y, hy, edge⟩ := Reach.crossing K (h.connected a b) ha hb
  refine ⟨y, hy, ?_⟩
  have addHead {u v : Fin m} : Inside H K u v → Reach (Inside H (y :: K)) (id u) (id v) :=
    fun e => .step ⟨by simp [e.1], by simp [e.2.1], e.2.2⟩ (.nil _)
  have xy : Inside H (y :: K) x y := ⟨by simp [hx], by simp, edge⟩
  have yx : Inside H (y :: K) y x := ⟨xy.2.1, xy.1, adjacent_symm xy.2.2⟩
  intro u hu v hv
  simp only [List.mem_cons] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact .nil _
  · exact .step yx ((hc x hx v hv).map id addHead)
  · exact ((hc u hu x hx).map id addHead).trans (.step xy (.nil _))
  · exact (hc u hu v hv).map id addHead

theorem CoreGraph.hasFourAnchors {m : Nat} {H : CoreGraph m} (h : H.IsTree)
    (hm : 4 ≤ m) : ∃ K, H.Anchors K := by
  have grow (r : Nat) (hr : r + 1 ≤ m) :
      ∃ K : List (Fin m), K.Nodup ∧ K.length = r + 1 ∧
        ∀ a ∈ K, ∀ b ∈ K, Reach (Inside H K) a b := by
    induction r with
    | zero =>
      let a : Fin m := ⟨0, by omega⟩
      refine ⟨[a], by simp, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hx hy
      subst x
      subst y
      exact .nil _
    | succ r ih =>
      obtain ⟨K, hn, hl, hc⟩ := ih (by omega)
      obtain ⟨y, hy, hnew⟩ := enlarge H h K (by omega) (by omega) hc
      refine ⟨y :: K, List.nodup_cons.mpr ⟨hy, hn⟩, ?_, hnew⟩
      simp [hl]
  exact grow 3 hm

def CoreGraph.minimumCounts {m : Nat} (H : CoreGraph m) (K : List (Fin m))
    (v : Fin m) : Nat :=
  if v ∈ K then 90 * m else H.degree v - 1

private theorem sumMemIndicator {α : Type} [DecidableEq α] (xs K : List α)
    (hn : K.Nodup) (sub : K ⊆ xs) (hxs : xs.Nodup) (c : Nat) :
    (xs.map (fun v => if v ∈ K then c else 0)).sum = c * K.length := by
  induction K with
  | nil => simp [sumMapConst]
  | cons a tail ih =>
    have ht := List.nodup_cons.mp hn
    have hat := sub (by simp : a ∈ a :: tail)
    have hsum := ih ht.2 (fun v hv => sub (by simp [hv]))
    have hind : (xs.map (fun v => if v = a then c else 0)).sum = c := by
      have one := sumIndicator xs a
      rw [hxs.count, ite_eq_left hat] at one
      calc
        _ = (xs.map (fun v => c * (if v = a then 1 else 0))).sum := by
          apply sumMapCongr
          intro v _
          split <;> simp_all
        _ = c := by rw [sumMapMul, one, Nat.mul_one]
    calc
      _ = (xs.map (fun v => (if v = a then c else 0) + (if v ∈ tail then c else 0))).sum := by
        apply sumMapCongr
        intro v _
        by_cases h : v = a
        · subst v
          simp [ht.1]
        · simp [h]
      _ = _ := by rw [sumMapAdd, hind, hsum]; simp [Nat.mul_add, Nat.add_comm]

theorem CoreGraph.minimumCounts_bound {m : Nat} {H : CoreGraph m}
    (h : H.IsTree) (hm : 4 ≤ m) {K : List (Fin m)} (hk : H.Anchors K) :
    totalLeaves (H.minimumCounts K) ≤ 361 * m - 2 := by
  have hs := CoreGraph.sum_degree_sub_one h (by omega)
  have hi := sumMemIndicator (List.finRange m) K hk.1
    (fun v _ => List.mem_finRange v) (List.nodup_finRange m) (90 * m)
  rw [hk.2.1] at hi
  unfold totalLeaves
  calc
    _ ≤ ((List.finRange m).map (fun v =>
      (if v ∈ K then 90 * m else 0) + (H.degree v - 1))).sum := by
        apply sumMapBound
        intro v _
        by_cases hv : v ∈ K <;> simp [CoreGraph.minimumCounts, hv]
    _ ≤ _ := by rw [sumMapAdd, hi, hs]; omega

theorem CoreGraph.prescribed_lower_bound {m : Nat} {H : CoreGraph m}
    {K : List (Fin m)} (hk : H.Anchors K) (count : Fin m → Nat)
    (large : ∀ v ∈ K, 90 * m ≤ count v) : 360 * m ≤ totalLeaves count := by
  have hi := sumMemIndicator (List.finRange m) K hk.1
    (fun v _ => List.mem_finRange v) (List.nodup_finRange m) (90 * m)
  rw [hk.2.1] at hi
  unfold totalLeaves
  have le := sumMapBound (List.finRange m) (fun v => if v ∈ K then 90 * m else 0) count (by
    intro v _
    by_cases hv : v ∈ K
    · simpa [hv] using large v hv
    · simp [hv])
  omega

private theorem sumParity (values : List Nat) :
    (values.filter fun x => x % 2 == 1).length % 2 = values.sum % 2 := by
  induction values with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x % 2 = 1 <;> simp [h] <;> omega

/-- The size of the odd-coefficient set in the initial parity invariant. -/
theorem CoreGraph.odd_degree_leaf_parity {m : Nat} {H : CoreGraph m}
    (h : H.IsTree) (hm : 2 ≤ m) (count : Fin m → Nat) :
    ((((List.finRange m).map (fun v => H.degree v - 1 + count v)).filter
      (fun x => x % 2 == 1)).length % 2) = (m + totalLeaves count - 2) % 2 := by
  rw [sumParity, sumMapAdd, CoreGraph.sum_degree_sub_one h hm]
  unfold totalLeaves
  omega

/-- The choice corollary follows from the prescribed extension theorem. -/
theorem choice_of_prescribed : PrescribedAttachments → ChoiceOfAttachments := by
  intro main m H ht hm
  obtain ⟨K, hK⟩ := CoreGraph.hasFourAnchors ht hm
  refine ⟨H.minimumCounts K, CoreGraph.minimumCounts_bound ht hm hK, ?_⟩
  apply main H ht hm K hK
  · intro v hv
    simp [CoreGraph.minimumCounts, hv]
  · intro v hv
    simp [CoreGraph.minimumCounts, hv]

#print axioms CoreGraph.handshake
#print axioms CoreGraph.sum_degree_sub_one
#print axioms CoreGraph.hasFourAnchors
#print axioms CoreGraph.minimumCounts_bound
#print axioms CoreGraph.prescribed_lower_bound
#print axioms CoreGraph.odd_degree_leaf_parity
#print axioms choice_of_prescribed

end NeonLeafExtension
