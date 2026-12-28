# Fidelity comparison: Schauder-Compact-Adjoint

Auditor: codex. Date: 2026-11-23.

## Source reconstruction, recorded before note and Lean inspection

Brezis (2011), Theorem 6.4, printed p.159, with §6.1 standing conventions on p.157: universally quantify real Banach spaces E,F and a bounded linear map T:E→F. Then T is compact iff the Banach transpose T′:F′→E′ is compact. Compact means the image of the closed unit ball has compact closure in the norm topology. E′,F′ are continuous scalar duals with their operator norms; T′f=f∘T. No Hilbert structure, reflexivity, finite rank or approximation property is assumed. §11.4 p.366 explicitly says §§6.1–6.2 remain unchanged over C. The conclusion introduces no numerical constant or selected operator: the transpose is canonical.

Source checked directly in `literature/books/foundations/Brezis2011.pdf`; bibliography key `brezisFunctionalAnalysisSobolev2010` resolves to the 2011 book. Only citation metadata was inspected before this reconstruction; no note body, project Lean, challenge, or other comparison was read.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| Universe `u_1` | typing | Size of E only. |
| Universe `u_2` | typing | Size of F only. |
| `E : Type u_1` | source | Arbitrary domain of T. |
| `F : Type u_2` | source | Arbitrary codomain of T. |
| `[NormedAddCommGroup E]` | standing | E is a Banach space by §6.1, p.157. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention. |
| `[CompleteSpace E]` | standing | Banach completeness in §6.1. |
| `[NormedAddCommGroup F]` | standing | F is a Banach space by §6.1. |
| `[NormedSpace ℝ F]` | standing | Same real scalar convention. |
| `[CompleteSpace F]` | standing | Banach completeness in §6.1. |
| `T : E →L[ℝ] F` | source | A bounded linear operator, as in Theorem 6.4. |

`ContinuousLinearMap` is an upstream bundle: its underlying function, additivity, real scalar linearity and continuity encode exactly the source's bounded linear operator. No project-defined structure, extra bundled hypothesis, or selected adjoint is present.

## Comparison and independent checks

Source against note: real Banach spaces, the bounded linear map, and both implications in Schauder's theorem are all retained. The note calls this the Banach adjoint and gives the correct precomposition formula. It does not impose a Hilbert-space identification, reflexivity, separability, compact domain, finite rank or an approximation property.

Note against Lean: `lean/AnalysisBase/FunctionalAnalysis/CompactOperators.lean:137` and `Challenges/AnalysisBase/FunctionalAnalysis/CompactOperators.lean:19` state the same equivalence. The implementation uses `T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E`; it acts on v by `v.comp T`, hence `(T.precomp ℝ v) x = v (T x)`. The direction of the dual map is correct. `StrongDual ℝ E` abbreviates `E →L[ℝ] ℝ` with the usual operator norm topology here; it is neither the algebraic dual nor the weak-star dual topology.

Definitions checked in pinned Mathlib: `IsCompactOperator f` is `∃ K, IsCompact K ∧ f ⁻¹' K ∈ 𝓝 0`. Although this neighborhood formulation is not literally the book's closed-unit-ball formulation, `isCompactOperator_iff_isCompact_closure_image_closedBall` identifies them for linear maps at any positive radius. At radius one this gives precisely norm compactness of `closure (T '' closedBall 0 1)`. These definitions have the right carriers, characterize the intended notions exactly, are independent of representatives, and introduce no arbitrary fallback or `Classical.choose` into the assertion. No project-defined predicate is assumed.

Independent proof check: restrict unit dual functionals to the compact closure of T(B_E). They are uniformly bounded and equicontinuous, so Arzelà–Ascoli supplies a uniformly convergent subsequence, which makes their pullbacks norm Cauchy in E′. The complete dual gives relative compactness of T′(B_F′). Conversely apply the forward implication to T′ and use the naturality identity J_F T=T′′ J_E. The isometric canonical image of F is closed because F is complete, so the compactness transfers back to F. The source's completeness is therefore sufficient, and the formal theorem neither assumes nor asserts reflexivity.

Vacuity: E=F=ℝ and T=id is a nonzero example; T=0 works on any real Banach spaces. On infinite-dimensional ℓ², the identity and its dual are both noncompact, which exercises the reverse logical direction. Trivial spaces are harmless. There are no integrals, derivatives or divisions in the statement. The canonical adjoint depends only on T and the given spaces; compactness witnesses may depend on T, as in the source, and no quantitative uniformity is claimed. This is the complete equivalence, not merely its forward half. The known Lp/support traps are irrelevant here; in particular no dual is identified with an Lp space.

Verdict: PASS

The norm topology, Banach adjoint, hypotheses and full equivalence faithfully express Theorem 6.4.

## Mechanical warnings and scope

The root auditor ran `python3 tools/mfg.py coherence` without `--write`. There was no warning for this statement and no zero-argument `Prop` warning in its closure. The command's failure was the unrelated built-book edition being out of date; its task warnings concerned GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, and it reported an aggregate 331 upstream declarations without notes. None supplies or hides a premise here. This is a source/statement audit, not a fresh compilation or kernel replay. No other comparison was read; no audit was recorded.
