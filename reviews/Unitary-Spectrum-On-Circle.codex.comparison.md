# Fidelity comparison: Unitary-Spectrum-On-Circle

Auditor: codex. Date: 2026-11-23.

## Source reconstruction, recorded before opening the note body or Lean

Source: Brezis (2011), §11.4, Proposition 11.37, pp. 369–370, in `literature/books/foundations/Brezis2011.pdf`; bibliography key `brezisFunctionalAnalysisSobolev2010` has year 2011. The immediately preceding standing setting is a complex Hilbert space H and a bounded complex-linear operator T∈L(H). An isometry means ∀u∈H, ‖Tu‖=‖u‖; a unitary is additionally surjective. The proposition first places all eigenvalues of any isometry on S¹; for every unitary T it places the full complex spectrum σ(T) in S¹={λ∈ℂ:|λ|=1}; for nonsurjective isometries it gives the closed unit disk. The requested unitary clause quantifies universally over H,T and every λ in the spectrum and returns |λ|=1. Section 11.4 defines spectrum as failure of bijectivity of T−λI (bounded inverse follows from completeness). There is no constant or witness. Passing from Hilbert to Banach spaces is a genuine generalization requiring an independent argument.

These source premises were recorded before examining the note body, production declaration, or challenge. The citation-bearing front matter was inspected to locate the source.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | No mathematical restriction. |
| `{E : Type u_1}` | source | Arbitrary underlying space. |
| `[NormedAddCommGroup E]` | ruled | Generalization from Hilbert to Banach geometry, `plan.md` section 14; proof below. |
| `[NormedSpace ℂ E]` | standing | Complex scalars explicitly used in §11.4. |
| `[CompleteSpace E]` | standing | Completeness of the source Hilbert space, retained. |
| `{T : E →L[ℂ] E}` | source | Bounded complex-linear endomorphism. |
| `hT : ∀ u, ‖T u‖=‖u‖` | source | Source's isometry definition. |
| `u : E` inside `hT` | source | Every vector, including zero. |
| `hs : Function.Surjective T` | source | The additional unitary assumption. |
| `∀ y : E` inside `hs` | source | Every target vector. |
| `∃ x : E` inside `hs` | source | A preimage, with no chosen inverse. |
| `T x=y` inside `hs` | source | Preimage identity. |
| `μ : ℂ` in the spectral set and inclusion | source | Every candidate complex spectral value. |
| `¬ Function.Bijective (T−μ • 1)` | source | Source's spectrum definition in §11.4. |

There is no project-defined bundle. The upstream operator bundle contains complex linearity and continuity, exactly the source's L(H). No Hilbert adjoint, inner-product choice or spectral conclusion is hidden in a typeclass.

## Source, note and formal statement

The note names the complex Banach-space generalization and selects precisely the second assertion of Proposition 11.37. Its prose set of failures of bijectivity is exactly the formal set, not just the set of eigenvalues. The declaration at `lean/AnalysisBase/FunctionalAnalysis/SpectrumBasics.lean:204` and challenge at `Challenges/AnalysisBase/FunctionalAnalysis/SpectrumBasics.lean:48` agree, including the section-level E, normed-group and complex-scalar binders. `Metric.sphere (0 : ℂ) 1` means |μ|=1, with no confusion between complex scalars, real spectrum and operator norm.

Independent proof of the generalization, authorized by `plan.md` section 14: surjectivity and norm preservation make T bijective; its inverse is linear and preserves norms, hence is continuous. Both T and T⁻¹ have operator norm ≤1. If |μ|>1, factor T−μI=−μ(I−μ⁻¹T); the second factor is invertible by its norm-convergent Neumann series. If |μ|<1, factor T−μI=T(I−μT⁻¹) and apply the same argument. Thus every nonbijectivity parameter has |μ|=1. This uses only Banach completeness, not an inner product, and generalizes the registered source's spectrum result in precisely the functional-analysis setting of section 14. The algebra of bounded operators is complete. In the zero space every operator on it is bijective and the spectral set is empty, so the inclusion remains correct.

Definition checks: `1 : E →L[ℂ] E` is the identity; μ scalar multiplication is complex scalar multiplication; subtraction acts pointwise. Bijective continuous linear endomorphisms on Banach spaces have bounded inverses, so this set equals the usual Banach-algebra spectrum (the local `mem_spectrum_iff_not_bijective` proves the sign-compatible equivalence). The formal body and carrier characterize the source spectrum, not an arbitrary chosen approximation. There is no choice-dependent inverse or totalized inverse in the statement, and the proof's inverses are justified by actual invertibility. The division by μ in the independent proof is used only when |μ|>1.

Nonvacuity includes T=identity on ℂ, whose spectrum is {1}; multiplication by any unit complex number supplies all unit-circle positions. The μ=0 case is excluded by surjectivity plus isometry, not by a junk scalar inverse. No constants or existential witnesses appear in the conclusion. The result has no derivative or integral, no vector-valued duality issue and no weak compactness claim. It remains readable and gives the full requested spectral inclusion, including non-eigenvalue spectrum.

## Mechanical checks and verdict

The read-only `python3 tools/mfg.py coherence` run for this audit emitted no warning for this statement and no argument-free `Prop` warning in its closure. The overall command exited 1 because the built book edition is out of date; its open-task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, not this theorem. The global upstream-declarations-without-notes count is informational. No build or audit-recording command was run, and this comparison does not claim a new kernel check. Source and challenge signatures were inspected directly.

Verdict: PASS

The note and formal target agree with the cited result in their explicitly stated setting; all hypotheses are accounted for above, and the stated restriction or generalization, where applicable, is justified under the project rules. No counterexample to the audited statement or mismatch was found.
