# Fidelity comparison: Complemented-Iff-Continuous-Projection

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Section 2.4, printed pp. 38–39 (PDF pp. 53–54; printed 38 and 39 visible on those pages, so printed = PDF − 15) and Theorem 2.12, printed p. 39 (PDF 54), proof continued on printed p. 40. Setting: Chapter 2, real Banach spaces E and F; L(E,F) the bounded linear operators.

Definition (p. 38): for a closed subspace G of E, a complement of G is a subspace L that is closed, with G ∩ L = {0} and G + L = E. The text then says that every z has a unique decomposition z = x + y (x in G, y in L) and, by Theorem 2.10, the projections z ↦ x and z ↦ y are continuous, adding that this property could also serve as the definition of complementary subspaces. Theorem 2.12 (p. 39): if T in L(E,F) is surjective, then (i) T has a right inverse (S in L(F,E) with T∘S = I_F) iff (ii) N(T) = T⁻¹(0) has a complement in E (closed, in the sense above).

So the source contains (1) the link between closed complements of G and continuous projections onto G (explicit in one direction, and as a stated alternative definition in the other), and (2) Theorem 2.12 exactly. The converse direction of (1) (a continuous idempotent P with range G gives the closed complement ker P) is easy: ker P is closed since P is continuous, G ∩ ker P = {0} (if x = Px and Px = 0 then x = 0) and x = Px + (x − Px) shows G + ker P = E.

## Binder and hypothesis table

Declaration: `AnalysisBase.FunctionalAnalysis.closedComplemented_iff_and_hasRightInverse_iff` (challenge `Challenges.AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`; challenge text agrees with the note's signature).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}`, `{F : Type*}` | typing | Carriers. |
| `[NormedAddCommGroup E] [NormedSpace ℝ E]` | standing | E a real normed space. |
| `[CompleteSpace E]` | source | Banach (Chapter 2). |
| `[NormedAddCommGroup F] [NormedSpace ℝ F]` | standing | F a real normed space. |
| `[CompleteSpace F]` | source | Banach; Theorem 2.12 takes T in L(E,F) between Banach spaces. |
| `G : Submodule ℝ E` | typing | The subspace. |
| `hG : IsClosed (G : Set E)` | source | "closed subspace G" in the definition of a complement. |
| `T : E →L[ℝ] F` | source | T in L(E,F). |
| `hT : Function.Surjective T` | source | Theorem 2.12 hypothesis. It is used by the second conjunct only. |
| conjunct 1 left: `∃ L, IsClosed L ∧ IsCompl G L` | source | `IsCompl G L` is G ⊓ L = ⊥ and G ⊔ L = ⊤, i.e. G ∩ L = {0} and G + L = E; L closed. This is Brezis's definition of a complement. |
| conjunct 1 right: `∃ P : E →L[ℝ] E, P.comp P = P ∧ LinearMap.range P.toLinearMap = G` | source | Continuous projection with range G (p. 38 alternative definition). |
| conjunct 2 left: `∃ S : F →L[ℝ] E, T.comp S = id` | source | Right inverse in L(F,E). |
| conjunct 2 right: `∃ L, IsClosed L ∧ IsCompl (ker T) L` | source | N(T) has a (closed) complement, Theorem 2.12(ii). |

## Constants and witnesses

The witnesses L, P, S exist-quantified inside each equivalence; none is uniform over anything else. This matches the source (existence of a complement, of a right inverse).

## Traps

- Meaning of "complement": Brezis's complement is closed; the Lean `IsClosed L ∧ IsCompl` is the same. An algebraic complement without closedness would make the first conjunct false for non-complemented subspaces (every subspace has an algebraic complement), so the explicit `IsClosed L` is essential and present.
- Junk values: none (no division, integrals, suprema, finrank).
- Vacuity: hypotheses are satisfiable (G = E, T = id). Both sides of each iff are nontrivial: by Lindenstrauss–Tzafriri (Brezis Remark 8) closed subspaces without complement exist, so the first iff is not trivially true on both sides.
- Restriction of the source's class: none. G is an arbitrary closed subspace; T an arbitrary surjection between arbitrary real Banach spaces; both directions of both equivalences.
- `hG` and `hT` placement: the Lean packages two results (the p. 38 projection characterization and Theorem 2.12) in one conjunction; hT is not used by the first conjunct and hG is not used by the second, so each conjunct has precisely its source's hypotheses and the combined theorem has no hypothesis that either source result lacks.
- Standalone Statement: the Statement uses R(P) (range of P) without defining it, and ker T; both are standard, and the context ("projection ... with R(P) = G") fixes the reading. This is a finding (add "R(P) denotes the range"), not a defect that prevents reading.
- Mathlib: the first conjunct and the forward half of the second conjunct are proved in a few lines from Mathlib (`Submodule.IsCompl.isTopCompl_of_isClosed`, `Submodule.projectionL`, `ContinuousLinearMap.IsIdempotentElem.isTopCompl`, `ContinuousLinearMap.closedComplemented_ker_of_rightInverse`), but the reverse half of the second conjunct (about 25 lines: restrict T to L, a bijection of Banach spaces, invert by the bounded inverse theorem) is project work. The theorem as a whole is therefore not a one- or two-lemma restatement. No `restates_mathlib`; the author may note that half of it is Mathlib's `Submodule.ClosedComplemented` API.

Verdict: PASS

Theorem 2.12 appears exactly as the second conjunct and the p. 38 projection characterization as the first; every row is source, standing or typing and no hypothesis is added.
