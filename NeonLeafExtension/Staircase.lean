import Lean.Elab.Tactic.Omega

namespace NeonLeafExtension

/-- A row contributes one gap and its prescribed number of paired moves. -/
structure StairPosition where
  weight : Option Nat
  left : Nat
  right : Nat

def staircase (base weight gapStart : Nat) : List Nat → List StairPosition
  | [] => []
  | count :: next =>
    ⟨none, base + weight - 1, gapStart⟩ ::
      (List.range' base count).map (fun x => ⟨some weight, x + weight, x⟩) ++
      staircase (base + count) (weight + 1) (gapStart + 1) next

private def rightRun (row : StairPosition) : Option Nat :=
  row.weight.map fun _ => row.right

private def rightGap (row : StairPosition) : Option Nat :=
  match row.weight with
  | none => some row.right
  | some _ => none

private theorem leftProjection (base weight gapStart : Nat) (runs : List Nat)
    (weightPositive : 0 < weight) :
    (staircase base weight gapStart runs).map StairPosition.left =
      List.range' (base + weight - 1) (runs.sum + runs.length) := by
  induction runs generalizing base weight gapStart with
  | nil => rfl
  | cons count rest ih =>
    simp only [staircase, List.map_cons, List.map_append, List.map_map, List.sum_cons,
      List.length_cons, ih _ _ _ (by omega : 0 < weight + 1)]
    have addRange : List.map (fun x : Nat => x + weight) (List.range' base count) =
        List.range' (base + weight) count := by
      simpa [Nat.add_comm] using List.map_add_range' (a := weight) base count 1
    change (base + weight - 1) ::
      List.map (fun x : Nat => x + weight) (List.range' base count) ++
      List.range' (base + count + (weight + 1) - 1) (rest.sum + rest.length) = _
    rw [addRange]
    have nextStart : base + count + (weight + 1) - 1 = base + weight + count := by omega
    rw [nextStart, List.cons_append, List.range'_append_1]
    have next : (base + weight - 1) + 1 = base + weight := by omega
    have n : count + rest.sum + (rest.length + 1) = (count + (rest.sum + rest.length)) + 1 := by omega
    rw [n, List.range'_succ, next]

private theorem rightRunProjection (base weight gapStart : Nat) (runs : List Nat) :
    (staircase base weight gapStart runs).filterMap rightRun = List.range' base runs.sum := by
  induction runs generalizing base weight gapStart with
  | nil => rfl
  | cons count rest ih =>
    simp [staircase, List.filterMap, rightRun, List.filterMap_map, Function.comp_def, ih]

private theorem rightGapProjection (base weight gapStart : Nat) (runs : List Nat) :
    (staircase base weight gapStart runs).filterMap rightGap =
      List.range' gapStart runs.length := by
  induction runs generalizing base weight gapStart with
  | nil => rfl
  | cons count rest ih =>
    simp [staircase, rightGap, List.filterMap_map, Function.comp_def, ih, List.range'_succ]

/-- For a whole weight table, the left depths are already in order. The right
run depths followed by the right gaps give the same ordered interval. The
number of gaps is exactly one per weight, including empty runs. -/
theorem staircase_depth_cover (base : Nat) (runs : List Nat) :
    let stage := staircase base 1 (base + runs.sum) runs
    stage.map StairPosition.left = List.range' base (runs.sum + runs.length) ∧
      stage.filterMap rightRun ++ stage.filterMap rightGap =
        List.range' base (runs.sum + runs.length) ∧
      (stage.filterMap rightGap).length = runs.length := by
  dsimp
  rw [leftProjection _ _ _ _ (by decide), rightRunProjection, rightGapProjection]
  simp

#print axioms staircase_depth_cover

end NeonLeafExtension
