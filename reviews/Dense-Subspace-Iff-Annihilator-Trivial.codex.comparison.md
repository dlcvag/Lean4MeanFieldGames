# Fidelity comparison: Dense-Subspace-Iff-Annihilator-Trivial

Auditor: codex. Source-first reconstruction recorded before reading the note body, challenge, or production declaration.

## Source premises and quantifiers

Source: `brezisFunctionalAnalysisSobolev2010`, H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), checked in `literature/books/foundations/Brezis2011.pdf`; Corollary 1.8 and Remark 5, printed p. 8 (PDF p. 23); dual/real-normed conventions pp. 1, 3, 8–9. The bibliography key resolves to that book.

For every real normed vector space E and every linear subspace F of E, if the norm closure of F is not E, there is a nonzero continuous real linear functional f on E with f(x)=0 for every x in F. Remark 5 explicitly gives the density criterion: if every continuous functional vanishing on F vanishes on all of E, F is dense. Conversely continuity forces a functional zero on a dense set to vanish everywhere. Neither completeness nor closedness of F is assumed. The annihilator consists of all continuous real linear functionals zero on every element of F.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source correspondence |
| --- | --- | --- |
| `{E : Type*}` | source | Arbitrary ambient real normed vector space. |
| `[NormedAddCommGroup E]` | standing | Normed-vector-space convention of Chapter 1, with a genuine separating norm. |
| `[NormedSpace ℝ E]` | standing | The real scalar field used in the source's duality and Hahn–Banach argument. |
| `(F : Submodule ℝ E)` | source | An arbitrary linear subspace, not assumed closed. |

There are no project-defined structures, bundles, or predicates in this statement. `Submodule`, `StrongDual`, and the bilinear orthogonal are Mathlib objects. Universe polymorphism is typing only and adds no mathematical hypothesis.

## Comparison and adversarial checks

The note accurately restates Corollary 1.8 with its immediately following density criterion. The rendered source page confirms the crucial source hypothesis is **closure(F) ≠ E**, whose bar is lost in plain PDF text extraction. The equivalence is justified by taking the contrapositive of the corollary and using continuity for the other direction; it does not replace an arbitrary subspace by a closed one.

The challenge `Challenges/AnalysisBase/FunctionalAnalysis/Annihilators.lean` and production `lean/AnalysisBase/FunctionalAnalysis/Annihilators.lean:142` have the same signature. `Dense (F : Set E)` is density in the norm topology. At the pinned Mathlib, `topDualPairing ℝ E f x = f x`, and `S.orthogonalBilin B` has carrier `{y | ∀ x ∈ S, B x y = 0}`. Therefore the **flip** in this statement is correct: its carrier is continuous real functionals vanishing on F. Equality with bottom means precisely that every such functional is zero, not merely that it annihilates an empty family. No algebraic-dual/continuous-dual substitution occurs.

Independent proof sketch: if F is dense, a continuous functional zero on F is zero on its closure. If F is not dense, Hahn–Banach separates a point outside its closed linear span, giving a nonzero continuous functional zero on F. The existing proof's biorthogonal-closure route states the same argument. This is the complete density criterion, not a weak target. There are no conclusion constants or chosen witnesses; the separating functional used in a proof may depend on E, F, and the selected outside point.

Vacuity and boundaries: E=R with F=E makes both sides true; E=R with F={0} makes both sides false. Proper dense subspaces are allowed (for example finitely supported sequences in l2), and the zero-dimensional space is correctly included. There are no integrals, derivatives, division, `finrank`, representatives, or arbitrary-choice definitions in the target. The setting and every assumption have standard mathematical meaning and match section 14. The compact-support, L-infinity-duality, vector-valued-target and L1-boundedness traps do not enter this claim; “dual” here always means the actual continuous dual.

Verdict: PASS

The source, note, challenge, and production declaration agree in premises, topology, dual pairing, and quantifier scope.

## Mechanical and scope checks

The read-only `python3 tools/mfg.py coherence` run reported no warning for this statement and no zero-argument `Prop` definition in its closure. Its nonzero exit concerned the stale generated book; unrelated warnings concerned three paper tasks and unnoted upstream declarations. These are not evidence of a defect in this statement and were not changed. No other system's comparison was read. This is a fidelity audit of the current source, note, challenge, and production statement; no new build or kernel replay was run.
