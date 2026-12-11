import Lean.Elab.Tactic.Omega

namespace NeonLeafExtension

def gap (a b : Int) : Int := if a ≤ b then b - a else a - b

-- Section 2. Edge parity and summation over a finite list.
theorem edge_parity (a b : Int) : gap a b % 2 = (a + b) % 2 := by
  unfold gap
  split <;> omega

theorem edge_sum_parity (es : List (Int × Int)) :
    (es.map (fun e => gap e.1 e.2)).sum % 2 =
      (es.map (fun e => e.1 + e.2)).sum % 2 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have he := edge_parity e.1 e.2
    omega

theorem leaf_invariant (d labels parents x f : Int)
    (h : (d - labels - parents) % 2 = 0) :
    (d - gap x f - (labels - x) - (parents - f)) % 2 = 0 := by
  have hp := edge_parity x f
  omega

theorem parity_switch (fixed baseline : Int) :
    (fixed + baseline + (fixed + baseline) % 2) % 2 = 0 := by
  omega

theorem middle_edge_exception (M : Int) (hM : M % 2 = 1) :
    (M + 1) % 2 = 0 ∧ (M - 1) % 2 = 0 := by
  omega

-- Section 3. Coordinates and sums.
def nextResidue (previous residue : Int) : Int :=
  previous + 1 + (residue - previous - 1) % 4

theorem residue_choice (previous residue : Int) :
    previous < nextResidue previous residue ∧
      nextResidue previous residue ≤ previous + 4 ∧
      nextResidue previous residue % 4 = residue % 4 := by
  unfold nextResidue
  omega

theorem nonexceptional_sums_disjoint (a b x : Int)
    (ha : a % 4 = 1 ∨ a % 4 = 2) (hb : b % 4 = 1 ∨ b % 4 = 2)
    (hx : x % 4 = 1 ∨ x % 4 = 2) (hne : a % 4 ≠ 1 ∨ b % 4 ≠ 1) :
    a + b ≠ x := by
  omega

theorem increasing_core_sums (w x p q : Int) (h : w < x) (hp : p ≤ q) :
    w + p < x + q := by
  omega

theorem exceptional_sum_exceeds_prefix (a b x : Int)
    (ha : 0 < a) (hx : x ≤ b) : x < a + b := by
  omega

-- Section 4. Labels of the parent leaves, and capacity of alternating pairs.
theorem boundary_leaf (M child parent : Int) (hc : 0 < child) :
    gap (child + parent) parent = child ∧
      gap (M - (child + parent)) (M - parent) = child := by
  unfold gap
  omega

theorem boundary_budget (L empty assigned : Int)
    (h : assigned ≤ L - 1 - empty) :
    assigned + 2 * ((empty + 1) / 2) ≤ L := by
  omega

theorem root_pair (M x : Int) (h : 0 ≤ x ∧ x ≤ M) :
    gap 0 x = x ∧ gap 0 (M - x) = M - x ∧
    gap M x = M - x ∧ gap M (M - x) = x := by
  unfold gap
  omega

-- A root either preserves the side or exchanges it.
def rootTarget (exchange side : Bool) : Bool := exchange.xor side

theorem cycle_slot_completion (labelSide diffSide : Bool) :
    ∃ exchange, rootTarget exchange (!labelSide) = !diffSide := by
  cases labelSide <;> cases diffSide
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

-- Section 5. The four signed moves and the geometry of one cycle block.
theorem depth_moves (P Q y w : Int) (hw : 0 ≤ w ∧ w ≤ P)
    (hy : 0 ≤ y ∧ P + y ≤ Q) :
    gap w (P + y) = P + (y - w) ∧
    gap w (Q - y) = Q - (y + w) ∧
    gap (P + Q - w) (Q - y) = P + (y - w) ∧
    gap (P + Q - w) (P + y) = Q - (y + w) := by
  unfold gap
  omega

structure CyclePair where
  bottom : Int
  high : Int
  low : Int

namespace CyclePair

def endBottom (p : CyclePair) := p.bottom + p.high - p.low
def top (p : CyclePair) := p.bottom + p.high

theorem geometry (p q : CyclePair)
    (h : q.bottom = p.endBottom + 1) (hgap : q.high + 2 ≤ p.low)
    (hlow : 0 < p.low) :
    p.endBottom < q.bottom ∧ q.top < p.top ∧ p.endBottom < p.top := by
  unfold endBottom top at *
  omega

def chain : List CyclePair → Prop
  | [] | [_] => True
  | p :: q :: tail =>
      q.bottom = p.endBottom + 1 ∧ q.high + 2 ≤ p.low ∧ chain (q :: tail)

theorem decreasing_tops (p : CyclePair) (ps : List CyclePair)
    (h : chain (p :: ps)) : ∀ q ∈ ps, q.top < p.top := by
  induction ps generalizing p with
  | nil => simp
  | cons r rs ih =>
    intro q hq
    have hb : r.bottom = p.endBottom + 1 := h.1
    have hg : r.high + 2 ≤ p.low := h.2.1
    have hr : r.top < p.top := by
      unfold top endBottom at *
      omega
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hr
    · exact Int.lt_trans (ih r h.2.2 q hq) hr

end CyclePair

theorem telescoping_differences (p q r s : Int) (h : r ≤ q) :
    (p - q) + (r - s) ≤ p - s := by
  omega

theorem cycle_bottom_separated (a b next y z : Int)
    (h : b + 1 = next) (hy : a ≤ y ∧ y ≤ b) (hz : next ≤ z) :
    y < z := by
  omega

theorem signed_weight_parity (positive negative unitMoves : Int)
    (h : positive - negative - unitMoves = 0) :
    unitMoves % 2 = (positive + negative) % 2 := by
  omega

theorem two_block_splits_need_distinct_odd_entries (a b c d : Int)
    (h₁ : a - b = 1) (h₂ : c - d = 1) (h₃ : b > c) :
    ∃ x y : Int, x % 2 = 1 ∧ y % 2 = 1 ∧ x > y ∧
      (x = a ∨ x = b) ∧ (y = c ∨ y = d) := by
  by_cases ha : a % 2 = 1
  · by_cases hc : c % 2 = 1
    · exact ⟨a, c, ha, hc, by omega, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨a, d, ha, by omega, by omega, Or.inl rfl, Or.inr rfl⟩
  · by_cases hc : c % 2 = 1
    · exact ⟨b, c, by omega, hc, by omega, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨b, d, by omega, by omega, by omega, Or.inr rfl, Or.inr rfl⟩

-- Section 6. The active run and its one left-side gap per weight.
theorem stair_partition (base weight count : Int) :
    ∀ y : Int, base + weight - 1 ≤ y → y < base + count + weight →
      y = base + weight - 1 ∨
      ∃ i : Int, 0 ≤ i ∧ i < count ∧ y = base + i + weight := by
  intro y hy hy'
  by_cases h : y = base + weight - 1
  · exact Or.inl h
  · exact Or.inr ⟨y - base - weight, by omega, by omega, by omega⟩

theorem stair_adjacent (base weight count nextBase : Int)
    (h : nextBase = base + count) :
    nextBase + (weight + 1) - 1 = base + count + weight := by
  omega

theorem stair_pair (P Q i w : Int) (hw : 0 ≤ w ∧ w ≤ P)
    (hi : 0 ≤ i ∧ P + i + w ≤ Q) :
    gap w (P + i + w) = P + i ∧
    gap w (Q - i) = Q - (i + w) ∧
    gap (P + Q - w) (Q - (i + w)) = P + i ∧
    gap (P + Q - w) (P + i) = Q - (i + w) := by
  unfold gap
  omega

-- Section 7. Root budgets and the exceptional reflected pair.
theorem root_budget (m W L : Int) (hm : m ≥ 4) (hW : W ≤ 4*m) (hL : L ≤ 8*m) :
    L + 6*(W + 1) + 2*W ≤ 40*m + 6 ∧
      90*m - (L + 6*(W + 1) + 2*W) ≥ 50*m - 6 ∧
      50*m - 6 > W := by
  omega

theorem unit_budget (m W children : Int) (hm : m ≥ 4)
    (hW : W ≤ 4*m) (hc : children ≤ m - 2) :
    children + 2*W + 1 < 90*m := by
  omega

theorem symmetric_block_fits (P Q count s : Int)
    (h : Q - P + 1 = count) (hv : 2*s ≤ count) :
    P + s ≤ Q - s + 1 := by
  omega

theorem empty_remainder_parity (M a b k : Int)
    (hk : k = a + b) (hp : k % 2 = (M + 1) % 2)
    (he : k % 2 = 0) (hM : M % 2 = 1 → b % 2 = 0) :
    a % 2 = 0 ∧ b % 2 = 0 := by
  have ho : M % 2 = 1 := by omega
  have hb := hM ho
  omega

theorem final_odd_pair (k w : Int) (hk : k % 2 = 0)
    (hw : w % 2 = 1) (hsize : 0 < w ∧ w < k) :
    let a := (k - 1 + w) / 2
    let b := (k - 1 - w) / 2
    0 ≤ b ∧ b < a ∧ a < k ∧ a + b = k - 1 ∧
      a - w = b ∧ k - 1 - b - w = b := by
  dsimp
  omega

theorem final_odd_root (weightedRoot w : Int) (hw : w % 2 = 1) :
    (weightedRoot + w) % 2 = 0 → weightedRoot % 2 = 1 := by
  omega

theorem final_partition (k i : Int) :
    (i < k / 2) ∨ (k % 2 = 1 ∧ i = k / 2) ∨ (k - 1 - i < k / 2) := by
  omega

-- Corollary 2. The finite handshake identity is supplied by the tree.
theorem attachment_bound (m outside inside : Int) (h : 0 ≤ inside)
    (hdegrees : outside + inside = m - 2) :
    360*m + outside ≤ 361*m - 2 := by
  omega

#print axioms edge_sum_parity
#print axioms leaf_invariant
#print axioms parity_switch
#print axioms middle_edge_exception
#print axioms residue_choice
#print axioms nonexceptional_sums_disjoint
#print axioms increasing_core_sums
#print axioms exceptional_sum_exceeds_prefix
#print axioms boundary_leaf
#print axioms boundary_budget
#print axioms root_pair
#print axioms cycle_slot_completion
#print axioms depth_moves
#print axioms CyclePair.geometry
#print axioms CyclePair.decreasing_tops
#print axioms telescoping_differences
#print axioms cycle_bottom_separated
#print axioms signed_weight_parity
#print axioms two_block_splits_need_distinct_odd_entries
#print axioms stair_partition
#print axioms stair_adjacent
#print axioms stair_pair
#print axioms root_budget
#print axioms unit_budget
#print axioms symmetric_block_fits
#print axioms empty_remainder_parity
#print axioms final_odd_pair
#print axioms final_odd_root
#print axioms final_partition
#print axioms attachment_bound

end NeonLeafExtension
