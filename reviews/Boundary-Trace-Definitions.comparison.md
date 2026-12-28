# Fidelity comparison: Boundary-Trace-Definitions

Auditor: codex. 2026-12-04.

Source reconstruction (written before opening the target Lean/challenge)

Sources checked in the main checkout, literature/books/foundations/. EvansGariepy2015.pdf, §2.1 Definition 2.1, defines H^s for every subset of Euclidean space and real s ≥ 0 using the cost α(s)(diam/2)^s, α(s)=π^(s/2)/Γ(s/2+1). Section 4.3 Theorem 4.6(i), pp. 156–158, assumes an open bounded U with Lipschitz boundary, 1 ≤ p < ∞, and real scalar Sobolev functions modulo Lebesgue null sets. It asserts existence of one bounded linear T:W^{1,p}(U)→L^p(∂U,H^{d−1}) that agrees with every continuous-up-to-boundary representative. T is chosen for the domain and exponent, before the function; the bound is uniform in the function. Uniqueness follows from density. Part (ii) is a separate Gauss–Green identity, not part (i).

Evans2010.pdf §5.5, Theorems 1–2, pp. 272–275, uses bounded open U, C¹ boundary and finite p (the section's standing range includes p=1). The first theorem gives the same operator, with C depending only on p,U. The second quantifies over every u∈W^{1,p}(U) and says u∈W₀^{1,p}(U) iff Tu=0. W₀ is closure of smooth compactly supported functions inside U. This source alone does not state the Lipschitz-boundary generalization.

KinderlehrerStampacchia2000.txt (the local transcription of the accompanying djvu), Chapter II Appendix A, Theorem A.1, Lemma A.2 and Corollary A.6, pp. 50–55: for scalar Sobolev u on an open Euclidean domain, truncation has the indicated weak derivative, and representatives are absolutely continuous on almost every coordinate line. Corollary A.6 assumes a Lipschitz scalar map differentiable except at finitely many points. The standing exponent convention is 1≤s≤∞ (the endpoint uses Rademacher, as the text explicitly notes); functions and weak derivatives are identified almost everywhere. These are chain-rule prerequisites, not printed general trace-composition or order theorems. The half-ball trace discussion identifies boundary values by limits along normal lines. No inference of smooth density at p=∞ is justified. Endpoint, composition, and order claims below require independent arguments as project lemmas.

Verdict: PASS

The note's normalization, boundary restriction and trace property match the cited definitions. The extension of the predicate to arbitrary open Ω and p=∞ is a definition, not an existence claim on irregular domains. A globally defined f continuous only on closure Ω is equivalent to a function on closure Ω: extend arbitrarily outside, where the definition never observes it.

Body verdict: PASS for all three definitions. `surfaceHausdorff` is precisely ω_n/2^n times Mathlib's diameter-gauge measure (Mathlib/MeasureTheory/Measure/Hausdorff.lean, hausdorffMeasure); `boundaryMeasure` restricts to the topological frontier; `IsBoundaryTrace` quantifies over every Sobolev class and every continuous representative and requires boundary-a.e. agreement.

Carrier/type verdict: PASS. An ambient measure supported on the frontier represents the boundary measure and yields the same Lp space as the corresponding boundary subtype. The domain carries the standard Sobolev graph norm and the operator is bounded linear.

Representative-independence verdict: PASS. Changing an Lp representative on its measure-zero set leaves all defining a.e. predicates unchanged. Continuous functions agreeing volume-a.e. on open Ω agree pointwise on its closure: a nonzero difference would persist on a relatively open neighborhood meeting Ω in positive measure.

Characterization verdict: PASS. This is exactly the source's continuous-representative characterization with boundedness encoded by continuous linearity, rather than merely a property satisfied by one intended operator. On bounded Lipschitz domains it determines the operator, by density for finite p and continuous representatives at infinity.

Arbitrary-choice verdict: PASS. The bodies use no Classical.choose or if/then zero fallback. Noncomputability of measure and quotient constructions is not an arbitrary boundary assignment. Readability is standard; no theorem or challenge is claimed for this definition note.

Binder inventory. Rows for definitions describe their universally or existentially quantified contents, as well as the outer theorem binders. Shared rows apply to each named declaration in this note where present.

| Binder or hypothesis | Classification | Ruling or explanation |
|---|---|---|
| n : ℕ for surfaceHausdorff and the other definitions | standing | — |
| Ω : Set (Ambient (n+1)) for boundaryMeasure | source | — |
| Ω : Opens (Ambient (n+1)) for IsBoundaryTrace | source | — |
| Ω.isOpen | standing | — |
| p : ENNReal | ruled | docs/SPEC_CHANGES.md, 26 November 2026 trace definitions |
| Fact (1 ≤ p), including out | standing | — |
| T : W1p →L[ℝ] boundary Lp | source | — |
| IsBoundaryTrace: arbitrary w : W1p | source | — |
| IsBoundaryTrace: arbitrary f : ambient → ℝ | source | — |
| IsBoundaryTrace: ContinuousOn f (closure Ω) | source | — |
| IsBoundaryTrace: value w = f volume-a.e. on Ω | source | — |
| IsBoundaryTrace: boundary-a.e. variable z and equality T w = f | source | — |
| W1p carrier: Lp value-gradient jet (value field) | standing | — |
| W1p carrier: Lp weak-gradient field | standing | — |
| W1p membership: distributional derivative identity for every test φ and direction v | standing | — |
| Lp representatives: measurability and finite p-norm (essential bound at ∞) | standing | — |
| Real Euclidean/Borel/Haar/normed-space instances, fixed to Ambient and volume | typing | — |
| ContinuousLinearMap fields: underlying map, additivity, real homogeneity, continuity | source | — |

The project W1p and w1p0Submodule wrappers unfold directly to TauCeti. W1p is a subspace of Lp value-gradient jets with the weak derivative identity, not a freely chosen gradient. TauCeti's W1p/Basic.lean, mem_w1pSubmodule_iff, explicitly establishes integrability of both test products by Hölder. Smooth compactly supported test derivatives are genuine derivatives, so no junk integral or fderiv=0 fallback defines the space. Uniqueness of weak derivatives makes value determine the jet. All displayed a.e. equalities and inequalities respect the Lp representative; boundary values are obtained through T, never by restricting an arbitrary interior Lp representative.

Surface measure is (volume of the n-dimensional unit ball / 2^n) times diameter-gauge Hausdorff measure, restricted to frontier Ω. The coefficient is finite and strictly positive, including n=0, where it is 1 and H⁰ counts points. No division by zero or zero measure fallback occurs. The real scalar target has all required completeness and measurability properties. No L∞ duality, L¹ weak subsequence compactness, or vector-valued generalization is being asserted.



Mechanical warnings and verification limits. `python3 tools/mfg.py coherence` was attempted without --write; it stopped at PermissionError for ~/WorkLocal/lean4mfg/memory.lock before producing warnings. I streamed the existing .lake/build/lean4mfg/production.json (dated December 3) and inspected all 17 requested declaration records and their local_closure entries: no non-theorem entry has prop=true. This is cached-export evidence, not a fresh coherence pass. Direct source inspection of the definitions agrees: IsBoundaryTrace, HasLipschitzBoundary, Fits and BoundaryLEOn all take arguments; none hides an assumed fixed theorem. No rebuild or fingerprint update was performed.

