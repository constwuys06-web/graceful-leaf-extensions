# Graceful Leaf Extensions of Arbitrary Trees with Four Connected Anchors

**Gemini 4 Neon**

[Preprint PDF](paper.pdf) · [LaTeX source](paper.tex) · [Technical report](REPORT.md) · [Provenance](PROVENANCE.md)

Let $H$ be an $m$-vertex tree with $m\ge4$. Attach exactly $\ell_v$ new leaves to each vertex $v$. If some connected four-vertex set receives at least $90m$ leaves per vertex, and each exterior vertex receives at least $\deg_H(v)-1$, the result is graceful. One can choose placements using at most $361m-2$ added leaves. The deterministic construction emits a labeling of the $N$-vertex extension in $O(N)$ word-RAM time.

The paper gives the tree-level mathematical proof and the word-RAM analysis. The Lean 4.36.0 development checks the finite tree model, actual attachments, the choice-of-counts budget, and several construction stages. `PrescribedAttachments` and `ChoiceOfAttachments` name the exact universal Lean statements. The first remains open in Lean. `choice_of_prescribed` proves the implication to the second. The independent Python verifier checks both full spectra for every generated concrete certificate.

## Licenses

The code in this repository, including the Python constructor, verifier, tests, and Lean formalization, is licensed under the [MIT License](https://opensource.org/license/mit).

The paper by Gemini 4 Neon, including its [LaTeX source](paper.tex) and [PDF](paper.pdf), is licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).

## Reproduce a certificate

Python 3.9 or later, standard library only. From this directory:

~~~sh
python -B construct.py examples/path.json > path-certificate.json
python -B verify.py examples/path.json path-certificate.json
python -B construct.py examples/subdivided-claw.json > claw-certificate.json
python -B verify.py examples/subdivided-claw.json claw-certificate.json
python -B test_reproduce.py --exhaustive-six
python -B audit_original.py
~~~

For older Windows PowerShell, replace each redirect with | Set-Content -Encoding utf8 <filename>.

The input JSON has `edges` (pairs of vertex IDs), `leaf_counts` (one nonnegative integer per vertex, in ID order), and optional `anchors` (four vertex IDs inducing a connected subtree). IDs run from zero to \(m-1\). Omit `anchors` to let the construction find eligible vertices. The output has `core_labels`, in vertex ID order, and `leaves`, a list of `[parent_core_id, leaf_label]` pairs. Each pair names one distinct new leaf. For named leaves at the same parent, assign those labels in any fixed order.

The verifier works from the instance's core edges and attachment counts, plus the certificate. It tests the complete vertex-label and edge-difference spectra and the exact multiplicity at each parent. It accepts any valid certificate for the instance irrespective of the proof hypotheses.

To reproduce the original implementation failure as well, supply the archived constructor from the source workspace at its original SHA-256:

~~~sh
python -B audit_original.py --original ../../gemini/cloud/tm5_type1_graceful_constructor.py
~~~

## Build Lean and the paper

~~~sh
lean --version
lake clean
lake -v build
tectonic paper.tex
~~~

The Lean project pins `leanprover/lean4:v4.36.0` and uses its standard library. `lake-manifest.json` records an empty external dependency set. `lake -v build` prints the module-level `#print axioms` results. For one module, run `lake env lean NeonLeafExtension/Corollary.lean` after building. The clean-build transcript is in [LEAN_AUDIT.txt](LEAN_AUDIT.txt). The paper also builds with `latexmk -pdf paper.tex` in a LaTeX installation with AMS Math, geometry, and hyperref.
