# Provenance

## Source record

The following paths refer to the research workspace from which this standalone package was prepared. SHA-256 digests are for the archived bytes.

| Role | Workspace source | SHA-256 |
| --- | --- | --- |
| Main proof report | gemini/cloud/tm5_type1_universal_core_absorption_report.md | 2f1ee30493591b8f34b0115141f068ce948bc4bfab39975e7425480ca620b694 |
| Main reference implementation | gemini/cloud/tm5_type1_graceful_constructor.py | c36863e8ffd196800055e9180875c6aeb4d16136db74938da087aa894419b239 |
| Earlier alpha-core approach | gemini/cloud/tm1_graceful_leaf_extension_report.md | 4c9bd4db144de5f91e1fb8b5d2b86611e9b69f5fc4ae594ef4d521d290cdca8f |
| Earlier relaxed interface approach | gemini/cloud/tm2_dirty_interface_leaf_absorption_report.md | 377790549396ec7903cc71957076cf55f8b1ffb2a63eacc7c476f249245fc6ff |

## Contributions

- The human project owner posed the problem of obtaining graceful extensions by adding leaves and initially asked for a quadratic bound in the order of the core. They later requested the English preprint, the standalone reproducibility package, and the byline printed in the paper.
- The TM5 artifacts attributed to Gemini 4 Neon give the four-anchor statement, the parity switch, the mirror-coordinate boundary construction, the cycle and staircase ideas, the final completion, and the reference implementation with reported experiments. TM1 and TM2 supplied background for the research direction.
- In the initial preparation, Codex Sol audited the proof and implementation, reproduced the parity-lemma and Python-constructor failures documented in the report, replaced candidate scanning with the ordered breadth-first residue construction, corrected the parity hypotheses and base completion argument, tightened and checked the capacity accounting, and derived the optional-placement bound. It prepared the English paper, a new construction and independent checker, reproducible inputs and tests, and the initial 30 audited Lean declarations.
- In the follow-up, Codex Sol formalized the graph model, tree characterization, degree and anchor arguments, and part of the construction and composition. It checked the comparisons with Younso and Dumas, revised the introduction, rebuilt the paper, and reran the full verification suite. The technical report records the remaining Lean obligations. The Lean development uses the bundled standard library and does not incorporate sources from either cited preprint.

The record describes visible source artifacts and work completed during package preparation. The acceptance reflects an automated and mathematical audit. Human peer review remains outstanding.
