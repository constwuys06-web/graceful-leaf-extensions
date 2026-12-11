# Technical acceptance report

## Verdicts

| Item | Verdict |
| --- | --- |
| Four-anchor theorem | Accepted from the revised mathematical proof. The chosen four vertices may be any connected set satisfying the given counts. The theorem allows arbitrary larger counts and zeros at exterior core leaves. |
| At most \(361m-2\) added leaves | Accepted. Choose any connected set of four, use \(90m\) at each, and use the degree-minus-one minimum elsewhere. The handshake identity bounds the exterior contribution by \(m-2\). |
| Deterministic \(O(N)\) | Accepted for the replacement construction on a word RAM with \(\log N+O(1)\)-bit words, from an adjacency list and count vector to \(N\) explicit labels. The bound includes finding eligible anchors and is worst case. JSON parsing and decimal encoding are outside the word-RAM claim. |
| Lean 4.36.0 | The graph model and target statements are explicit. The tree characterization, attachment budget, and the implication from the main statement to its corollary are proved. The universal graceful existence statement is open in Lean. |
| Release preparation | The English paper, source, and computation package can be presented as a preprint accompanied by a partial formalization. Independent human peer review remains outstanding. |

## Original TM5 findings

### Literal parity lemma fails for an injective core labeling with repeated differences

Take the four-vertex claw with center 0, edges \((0,1),(0,2),(0,3)\), all four leaf counts 360, and core labels \((1,0,2,3)\). The core differences are \(1,1,2\). The unused difference **set** removes 1 and 2 just once, so the residual first-moment expression in the original Lemma 1 has parity 1. The weighted core sum has parity 0. Equation (1) in the revised paper assumes distinct used differences, which is guaranteed by the preceding coordinate construction before the invariant is invoked on residual sets. `audit_original.py` computes the witness without importing the archived implementation.

### The original constructor fails on legal input

The instance [original-unit-failure.json](examples/original-unit-failure.json) has eight core vertices and \(N=4351\). The path on \(\{3,5,6,7\}\) supplies four valid anchors, with counts \(722,721,721,720\), all at least \(90m=720\). The exterior counts satisfy the degree minima. The original implementation ranks \((0,1)\) highest since both its endpoints have 728 leaves. Neither root is adjacent to the desired unit vertex 3. The original BFS places vertex 2 at coordinate 2 and the low-reserve odd switch 4 at coordinate 3. Placing vertex 3 at coordinate 1 would give the forbidden sum \(2+1=3\). The old implementation reaches `Expected unique unit vertex with c=1, found [].`

The replacement chooses its root edge inside the eligible four-set and places an adjacent odd vertex first. Its certificate for this input passes the independent verifier on every label and difference. This instance refutes the original constructor's guarantee. The revised theorem covers the instance.

### The original asymptotic argument fails on stars

For each of \(m-1\) candidate edges of an \(m\)-vertex star, the old code constructs a union containing the center's \(m-1\) neighbors, then scans the resulting list. With a qualifying four-set and minimum counts elsewhere, \(N=\Theta(m)\), so the edge scoring alone takes \(\Omega(m^2)=\Omega(N^2)\) on this family. The original BFS candidate scan also lacks a linear bound. The replacement scans only the three edges inside the selected four-set and chooses the next coordinate in bounded time per vertex by residue class. A single conflicting odd–odd sum can be skipped just once. Dense tables remove sorting and dictionary assumptions from the RAM time accounting.

### Completion details

The revised boundary budget charges each forced coordinate at most one root leaf and alternates the two-leaf free coordinates. The telescoping split count uses disjoint comparisons of consecutive pairs and excludes weight one from all comparisons. In the final odd-vertex case, (1) shows which root has odd count. If the remaining special vertex is on side \(B\), both labels map to themselves as edge differences. For the side-\(A\) case the two differences are exchanged. The even-length case with no special vertex follows from (1) as well. These points are in Sections 4–7 of the paper.

## Lean correspondence

| Module | Checked result |
| --- | --- |
| [`Graph`](NeonLeafExtension/Graph.lean) | The core uses `Fin m` vertices and one edge identifier per undirected edge. `ExtendedVertex` adds one distinct `(parent, index)` for each prescribed leaf and `extendedEnds` joins it only to its parent. The core is induced. Duplicate-free enumerations verify both cardinalities. `HasGracefulLabeling` requires an injective and onto vertex-label map onto `[0,N)` and an injective and onto absolute edge-difference map onto `(0,N)`. |
| [`Tree`](NeonLeafExtension/Tree.lean) | `CoreGraph.isTree_iff_connected_acyclic` and `acyclic_iff_no_simple_cycle` connect the edge-count characterization to the absence of simple cycles. The proof removes repeated vertices from an alternative walk after edge deletion. `extendedAcyclic_iff`, `extendedConnected_iff`, and `extendedSimple` check that attachment preserves the tree properties. |
| [`Corollary`](NeonLeafExtension/Corollary.lean) | `CoreGraph.handshake`, `sum_degree_sub_one`, `hasFourAnchors`, and `minimumCounts_bound` prove the full attachment budget for connected cores. It also checks the initial coefficient parity and the `360m` lower bound on the total prescribed count. `choice_of_prescribed : PrescribedAttachments → ChoiceOfAttachments` derives the exact choice-of-attachments statement from the prescribed theorem. |
| [`Traversal`](NeonLeafExtension/Traversal.lean) | `hasTwoRootOrder` constructs a whole connected traversal from prescribed distinct vertices `first`, `other`, and `unit` with the first vertex adjacent to the unit. The unit is third, its parent is first, and the nonroot parent indices are nondecreasing. `TwoRootOrder.coordinates` connects that order to the residue construction. `TwoRootOrder.exhaustsEdges` accounts for every original edge when the first two vertices form the root edge. |
| [`Coordinates`](NeonLeafExtension/Coordinates.lean) | `orderedCoordinateLayout` derives the Section 3 coordinate and sum bounds and collision exclusions from an ordered parent map and the two-odd-coordinate parity constraints. It uses a residue recurrence and a single suffix translation. |
| [`Assembly`](NeonLeafExtension/Assembly.lean) | `LeafSlots.ofOwners` reindexes any finite slot construction by its counted leaves at each parent. `PartialExtension.addBlock` composes any disjoint filled leaf block with a partial extension and updates the unused slots. `PartialExtension.finish` converts a completely filled remainder to gracefulness for the original attachment vector. |
| [`CycleBlock`](NeonLeafExtension/CycleBlock.lean) | `fill_cycle_block` converts any realized permutation of active depths into both bijections on the full block, completing every complementary slot at one of the roots. |
| [`Staircase`](NeonLeafExtension/Staircase.lean) | `staircase_depth_cover` proves the entire consecutive range of left depths, the run-plus-gap cover on the right, and one gap per weight, even for zero-length runs. |
| [`FinalInterval`](NeonLeafExtension/FinalInterval.lean) | `final_even_root_pairs`, `final_root_pairs_and_center`, and `final_reserved_vertex_pairs` construct both interval bijections for the three final configurations on the indicated finite leaf types. |
| [`Components`](NeonLeafExtension/Components.lean) | The original 30 component statements cover parity, the boundary arithmetic, cycle geometry and budget, a staircase run, and the arithmetic of the final reflected pair. |

`PrescribedAttachments` and `ChoiceOfAttachments` are propositions in `Graph.lean`. They specify the exact theorem and corollary using the extended endpoints and both bijections. The remaining proof gaps are as follows.

1. From `H.IsTree` and `H.Anchors K`, select the root edge and the adjacent unit, prove the parity constraints for `TwoRootOrder.coordinates`, and derive the weighted parity invariant from actual incidences and unused slots.
2. Construct the first `PartialExtension H count (fun x => L ≤ x ∧ x ≤ M-L)` with the exact used leaf counts. Prove that the boundary table accounts for every slot once, using the coordinate and sum exclusions.
3. Construct the odd-weight permutation and bound the block widths and unit-vertex usage. For both the odd sweep and even runs, build `LeafSlots stage.coreLabels use now` and prove the exact per-parent `use + after = stage.remaining` and slot-containment premises of `PartialExtension.addBlock`. The staircase depth partition alone does not establish those premises.
4. Derive the final case from the residual weighted parity and support, then prove that its owner counts equal `stage.remaining`. The three interval bijections and `LeafSlots.ofOwners` supply the corresponding labeling after this identification. `PartialExtension.finish` then gives the target on `extendedEnds H count`.

The first unconstructed state has the following Lean type, with `M := m + totalLeaves count - 1` and `L` the boundary cut.

```lean
∃ L : Nat, 1 ≤ L ∧ L ≤ 8 * m ∧
  Nonempty (PartialExtension H count (fun x => L ≤ x ∧ x ≤ M - L))
```

The state used by the paper must also carry the endpoint labels, the unit coordinate, the mirrored nonroot labels, the per-parent boundary usage, and the parity and size of the residual pool. A proof of the displayed type alone would leave these facts to recover before the sweeps. No declaration asserts the existence of this state or of a successful full run.

`lean --version` and `lake build` passed in a fresh copy with no `.lake`. The copied Lean source and project-file hashes match the deliverable. [LEAN_AUDIT.txt](LEAN_AUDIT.txt) records 62 declarations, including `choice_of_prescribed`, and their dependencies `propext`, `Classical.choice`, and `Quot.sound`. The universal propositions have no proof declarations to audit. The project uses Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and no external packages.

## Word-RAM cost

Theorem 3 and Section 8 of the paper give the deterministic worst-case \(O(N)\) proof, including anchor discovery and explicit label output. The Lean development contains no machine semantics or cost theorem. The verified Python cases test correctness of certificates, while the time bound follows from operation counts in the paper.

## Reproduction results

- Exhaustive labeled core orders 4, 5, and 6 with 16 anchor parity patterns each. All 22,992 complete certificates passed.
- Seeded random cores with surplus leaves at exterior vertices. All 200 certificates passed.
- Paths and stars through core order 1,000. All 24 certificates passed.
- The forced path case and three deliberately corrupted certificates passed the expected acceptance and rejection checks.
- Standalone CLI checks verified the built-in path on 1,444 vertices, the subdivided claw on 2,528 vertices, and the replacement for the archived implementation failure on 4,351 vertices.
- The exhaustive suite and standalone CLI checks were repeated in a fresh source-only copy. The separate invocation against the archived Python constructor reproduced its failure and verified the replacement.
- Tectonic rebuilt the paper after the literature update. All six pages were rendered and inspected, including the first-page author, boundary table, and bibliography. The text and outbound links for Dumas and Younso were checked in the resulting PDF.

See [README.md](README.md) for commands and [PROVENANCE.md](PROVENANCE.md) for the inputs and their original hashes.
