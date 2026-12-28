# Fidelity comparison: Finite-Defect-Complement-Criterion

Auditor: codex. Source-first reconstruction recorded before reading the note body, challenge, or production declaration.

## Source premises and quantifiers

Source: `brezisFunctionalAnalysisSobolev2010`, H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), checked in `literature/books/foundations/Brezis2011.pdf`; Proposition 11.7, printed p. 352 (PDF p. 367), and Section 2.4 complement convention. The bibliography key resolves to that book.

For every real Banach space E and every pair of closed linear subspaces G,L, if there exist finite-dimensional linear subspaces X1,X2 of E such that G+L+X1=E and G intersect L is contained in X2, then G and L each admit a topological complement. A complement is a closed linear subspace whose intersection with the given subspace is zero and whose sum with it is E. The two complements may depend on E,G,L and the finite-defect data; they need not be equal to one another or to either X_i.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source correspondence |
| --- | --- | --- |
| `{E : Type*}` | source | Arbitrary ambient Banach space. |
| `[NormedAddCommGroup E]` | standing | Normed-vector-space structure. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention. |
| `[CompleteSpace E]` | source | Source Banach hypothesis. |
| `G : Submodule ℝ E` | source | First given linear subspace. |
| `L : Submodule ℝ E` | source | Second given linear subspace. |
| `X₁ : Submodule ℝ E` | source | A finite-dimensional space covering the sum defect. |
| `X₂ : Submodule ℝ E` | source | A finite-dimensional space containing the overlap. |
| `hG : IsClosed (G : Set E)` | source | G is closed in E. |
| `hL : IsClosed (L : Set E)` | source | L is closed in E. |
| `[FiniteDimensional ℝ X₁]` | source | Source finite-dimensionality of X1. |
| `[FiniteDimensional ℝ X₂]` | source | Source finite-dimensionality of X2. |
| `h_sup : G ⊔ L ⊔ X₁ = ⊤` | source | G+L+X1=E. |
| `h_inf : G ⊓ L ≤ X₂` | source | G intersect L is contained in X2. |

There are no project-defined structures or bundles. The Mathlib conclusion `P.ClosedComplemented` expands to `∃ f : E →L[ℝ] P, ∀ x : P, f x = x`. The projection f and its point x express the source's topological complementation conclusion; they are not hidden hypotheses.

## Comparison and adversarial checks

The rendered source p. 352, the note, and both target signatures agree. The source says that there **exist** X1,X2 satisfying the hypotheses; the Lean theorem takes arbitrary such witnesses as arguments. This is the usual equivalent elimination form of that existential premise, since the conclusion is independent of which witnesses are supplied. Both G and L are concluded complemented, retaining the source's “resp. L” and not only an asymmetric half.

`⊔` of submodules is their algebraic sum, not topological closure of that sum; `⊓` is intersection. Thus `h_sup` really asserts finite algebraic defect, and `h_inf` really asserts finite overlap. No closedness of G+L is assumed as a shortcut. The challenge matches `lean/AnalysisBase/FunctionalAnalysis/FiniteCodimension.lean:308`.

At the pin, `ClosedComplemented P` means that a continuous linear retraction onto P exists. Given such a retraction, the kernel is a closed complement and every z decomposes as f(z)+(z-f(z)). Conversely two closed complementary subspaces of Banach E give a continuous projection by the open mapping theorem. Consequently the prose's closed topological complements are neither weakened to mere algebraic complements nor strengthened to orthogonal ones. No noncanonical “chosen complement” definition appears in the target.

Independent proof sketch: K=G intersect L is finite dimensional because K≤X2. Choose a closed complement W of K in E and put L'=L intersect W. Then L=K+L', G intersect L'=0, and G+L'=G+L. Choose a complement X' of (G+L') intersect X1 inside X1. The finite-dimensional extension L'+X' is closed, has zero intersection with G, and sums with G to E. It is a topological complement by the Banach open mapping theorem. Interchange G,L for the second conclusion. Projection witnesses may depend on E,G,L,X1,X2 and proof choices; no uniform norm bound or canonical choice is asserted by either source or target.

Vacuity: in R² choose the coordinate axes for G,L and X1=X2=0; all assumptions hold. Overlap and defect need not vanish: G=L=R×{0}, X1={0}×R and X2=G also satisfy them. Thus the statement genuinely covers finite defects rather than encoding complementarity in an overstrong hidden hypothesis. No `finrank`, division, integral, derivative or representatives occur; all finiteness hypotheses are genuine `FiniteDimensional`. The compact-support, scalar L-infinity duality, and L1 boundedness traps are inapplicable. Every hypothesis is standard real Banach-space mathematics allowed by section 14, and the conclusion is the complete cited criterion.

Verdict: PASS

The two finite-defect assumptions and both topological-complement conclusions preserve Proposition 11.7 without an excess hypothesis.

## Mechanical and scope checks

The read-only `python3 tools/mfg.py coherence` run reported no warning for this statement and no zero-argument `Prop` definition in its closure. Its nonzero exit concerned the stale generated book; unrelated warnings concerned three paper tasks and unnoted upstream declarations. These are not evidence of a defect in this statement and were not changed. No other system's comparison was read. This is a fidelity audit of the current source, note, challenge, and production statement; no new build or kernel replay was run.
