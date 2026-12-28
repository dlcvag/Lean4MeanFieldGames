# Fidelity comparison: Annihilator-Sum-Intersection

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source premises recorded first

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Proposition 2.14 and Corollary 2.15, printed pp. 40-41, using section 1.3 annihilator conventions. Source checked in `literature/books/foundations/Brezis2011.pdf`, PDF pp. 55-56; overbars were checked visually on p. 55. Bibliography key `brezisFunctionalAnalysisSobolev2010` names this book.

For each real normed space E and each pair of norm-closed linear subspaces G,L of E, G intersect L=preann(ann(G)+ann(L)) and ann(G) intersect ann(L)=ann(G+L). Corollary 2.15 gives ann(G intersect L) containing the norm-closure of ann(G)+ann(L), and preann(ann(G) intersect ann(L))=norm-closure(G+L). G+L need not be closed. No reflexivity or finite dimension is assumed. The proof needs Hahn-Banach separation but no completeness; Theorem 2.16 subsequently explicitly assumes Banachness for its stronger closed-sum equivalences. No constants or existential witnesses occur.

This source reconstruction was written before opening the full note, its Lean implementation, or its challenge.

## Comparison and binder inventory

Verdict: PASS

Proposition 2.14 supports the first two identities and Corollary 2.15 supports the last two conclusions. The source actually places a closure over ann(G)+ann(L) in its inclusion (18). The note/Lean state the unclosed inclusion. These formulations are equivalent here: ann(G∩L) is norm closed, so inclusion of ann(G)+ann(L) implies inclusion of its norm closure, and the converse is immediate. This is therefore no substantive loss of the corollary. The final conclusion correctly keeps closure(G+L), since G+L need not be closed.

The implementation `lean/AnalysisBase/FunctionalAnalysis/Annihilators.lean:249` and challenge `Challenges/AnalysisBase/FunctionalAnalysis/Annihilators.lean:40` have matching signatures. Lattice join is the subspace sum and meet is intersection. All four conjuncts have exactly the announced orientations.

The source proposition says “in E” after the Banach-space discussion of section 2.4, although it does not restate completeness and its proof uses only Proposition 1.9. To account conservatively for this contextual convention, the normed-space formulation is classified as a permitted generalization below. The independent proof sketch establishes that completeness is unnecessary. No strengthening is accepted merely because the Lean compiles.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe of E. |
| `E : Type u_1` | source | Arbitrary ambient vector space. |
| `[NormedAddCommGroup E]` | ruled | Real normed rather than potentially contextually Banach E; plan.md section 14 permits functional-analysis generality required by the argument; independent proof below. |
| `[NormedSpace ℝ E]` | standing | Source's real scalar convention. |
| `G : Submodule ℝ E` | source | First linear subspace. |
| `L : Submodule ℝ E` | source | Second linear subspace. |
| `hG : IsClosed (G : Set E)` | source | G is norm closed. |
| `hL : IsClosed (L : Set E)` | source | L is norm closed. |

No project-defined structure or bundle occurs in the statement. The upstream submodule fields encode closure under zero/addition/scalars and no more. There is no `IsClosed (G ⊔ L)` premise concealed in a project record.

Definition check: upstream `orthogonalBilin` quantifies vanishing of its displayed pairing on every member of a subspace, and `topDualPairing f x=f x`. Thus `.flip` forms the continuous annihilator in E*, while the unflipped pairing forms the pre-annihilator in E. `G ⊔ L` is the set of sums g+l, not its closure. `topologicalClosure` uses the norm topology on E. These definitions do not depend on representatives or choices.

Independent proof sketch, including the normed-space generalization allowed by plan.md section 14: vanishing on a sum is equivalent to vanishing on each summand, proving ann(G+L)=ann(G)∩ann(L). The same elementary identity applied to pre-annihilators gives preann(ann(G)+ann(L))=preann(ann(G))∩preann(ann(L)). Proposition 1.9 (Hahn-Banach in a real normed space) identifies these with closure(G) and closure(L), hence with G and L. If x∈G∩L, each functional in ann(G)+ann(L) vanishes at x, proving the inclusion; closedness of the target supplies the source's stronger-looking closed-sum inclusion. Finally preann(ann(G)∩ann(L))=preann(ann(G+L))=closure(G+L). No Cauchy-sequence convergence or Banach theorem is used. The use is exactly the book's annihilator calculus, in the standard readable normed-space setting.

Nonvacuity: E=ℝ² with G=ℝ×{0} and L={0}×ℝ has closed subspaces, G∩L=0 and G+L=E, and verifies all four formulas. Taking G=L=0 or E checks endpoint subspaces. To see why the last closure is essential, let H=ℓ2 and T:H→H be the bounded injective diagonal map T(x)_n=x_n/(n+1). In E=H×H take G=H×{0} and L=graph(T). Both are closed, while G+L=H×ran(T) is dense and proper. The audited last conjunct correctly returns its closure. No constants or chosen witnesses occur in the conclusion.

No junk derivative, integral, division, unsupported dual identification, or L1 compactness assertion occurs. Vector-valued spaces are genuine real normed spaces, and no compact-support issue is involved. The result is not merely a weak algebraic surrogate: it includes the two nontrivial topological identities and is equivalent to all cited corollary statements.

Mechanical check: root's read-only `python3 tools/mfg.py coherence` exited 0 (686 notes, zero problems), with no warning for this statement/closure and no zero-argument Prop warning. Unrelated output concerned three GPSM open tasks and 331 upstream declarations without notes. No Lean build or audit recording was performed.
