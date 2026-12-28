# Fidelity comparison: Lipschitz-Domain-Trace-Boundary-Inequality

Auditor: codex. 2026-12-04.

Source reconstruction (written before opening the target Lean/challenge)

Sources checked in the main checkout, literature/books/foundations/. EvansGariepy2015.pdf, §2.1 Definition 2.1, defines H^s for every subset of Euclidean space and real s ≥ 0 using the cost α(s)(diam/2)^s, α(s)=π^(s/2)/Γ(s/2+1). Section 4.3 Theorem 4.6(i), pp. 156–158, assumes an open bounded U with Lipschitz boundary, 1 ≤ p < ∞, and real scalar Sobolev functions modulo Lebesgue null sets. It asserts existence of one bounded linear T:W^{1,p}(U)→L^p(∂U,H^{d−1}) that agrees with every continuous-up-to-boundary representative. T is chosen for the domain and exponent, before the function; the bound is uniform in the function. Uniqueness follows from density. Part (ii) is a separate Gauss–Green identity, not part (i).

Evans2010.pdf §5.5, Theorems 1–2, pp. 272–275, uses bounded open U, C¹ boundary and finite p (the section's standing range includes p=1). The first theorem gives the same operator, with C depending only on p,U. The second quantifies over every u∈W^{1,p}(U) and says u∈W₀^{1,p}(U) iff Tu=0. W₀ is closure of smooth compactly supported functions inside U. This source alone does not state the Lipschitz-boundary generalization.

KinderlehrerStampacchia2000.txt (the local transcription of the accompanying djvu), Chapter II Appendix A, Theorem A.1, Lemma A.2 and Corollary A.6, pp. 50–55: for scalar Sobolev u on an open Euclidean domain, truncation has the indicated weak derivative, and representatives are absolutely continuous on almost every coordinate line. Corollary A.6 assumes a Lipschitz scalar map differentiable except at finitely many points. The standing exponent convention is 1≤s≤∞ (the endpoint uses Rademacher, as the text explicitly notes); functions and weak derivatives are identified almost everywhere. These are chain-rule prerequisites, not printed general trace-composition or order theorems. The half-ball trace discussion identifies boundary values by limits along normal lines. No inference of smooth density at p=∞ is justified. Endpoint, composition, and order claims below require independent arguments as project lemmas.

Verdict: PASS

The localized relation is precisely BoundaryLEOn, with B open, and the conclusion is σ-a.e. implication z∈B → Tu(z)≤k. This is equivalent to a.e. inequality for σ restricted to B. Production and challenge agree; the statement does not replace a relatively open boundary portion by an arbitrary set.

Additional source check: GilbargTrudinger2001.pdf §8.1 p.179 defines u≤0 at the boundary through u⁺∈W₀^{1,2}; §8.10 p.202 discusses vanishing on a portion by approximation away from that portion. Kinderlehrer–Stampacchia Definition 5.1 p.35 uses pointwise inequalities of approximating Lipschitz functions and has capacity-sensitive content. The note explicitly disclaims an equivalence with that definition and identifies its own localized test-function reading. It labels the equivalence as a project lemma, so it does not claim either source prints this all-p theorem.

Independent proof: put v=(u−k)⁺. For a nonnegative smooth compactly supported ζ in B, the trace product rule gives T(ζv)=ζ(Tu−k)⁺. This product rule follows from smooth approximation and bounded multiplication, or from the same chartwise boundary limits. The kernel characterization makes ζv∈W₀1p equivalent to ζ(Tu−k)⁺=0 boundary-a.e. If Tu≤k on B, this holds because ζ vanishes off B. Conversely choose countably many nonnegative smooth bumps supported in B, positive on smaller balls covering B. Outside the countable union of exceptional null sets, positivity forces (Tu−k)⁺=0 throughout the boundary portion. Each witness w in BoundaryLEOn may depend on ζ,u,k,Ω,p; there is no demand for a single w for all tests.

Endpoint exclusion is valid: the tent u=max(0,1−|x|) on (−2,2), B=(−3/2,3/2), k=0 has an empty boundary portion. A bump equal to one on [−1,1] forces w=u, yet the jump in u′ at zero prevents approximation in W1∞ by smooth functions. This counterexample was checked independently; the older comparison mentioned in the note was not read. Thus the finite-p restriction prevents a real false endpoint, not merely a proof inconvenience. The equivalence is complete for the stated localized relation.

Binder inventory. Rows for definitions describe their universally or existentially quantified contents, as well as the outer theorem binders. Shared rows apply to each named declaration in this note where present.

| Binder or hypothesis | Classification | Ruling or explanation |
|---|---|---|
| n : ℕ; ambient dimension n+1 | standing | — |
| Ω : Opens (Ambient (n+1)), underlying set | source | — |
| Ω.isOpen (the proof field of Opens) | standing | — |
| hb : Ω is bounded | source | — |
| hΩ : HasLipschitzBoundary Ω | source | — |
| p : ENNReal | source | — |
| Fact (1 ≤ p), including its out proof | source | — |
| hp : p ≠ ⊤ (trace assertions only) | source | — |
| hΩ: x, an arbitrary ambient point | source | — |
| hΩ: x ∈ frontier Ω | source | — |
| hΩ: existential chart c at x | source | — |
| LipschitzChart.motion : affine isometric equivalence | source | — |
| LipschitzChart.graph : ℝⁿ → ℝ | source | — |
| LipschitzChart.lip : ℝ≥0 | source | — |
| LipschitzChart.radius : ℝ | source | — |
| LipschitzChart.lipschitz : LipschitzWith lip graph | source | — |
| LipschitzChart.radius_pos : 0 < radius | source | — |
| Fits: chart image of Ω∩ball equals graphRegion∩image(ball) | source | — |
| W1p carrier: Lp value-gradient jet (value field) | standing | — |
| W1p carrier: Lp weak-gradient field | standing | — |
| W1p membership: distributional derivative identity for every test φ and direction v | standing | — |
| Lp representatives: measurability and finite p-norm (essential bound at ∞) | standing | — |
| Real Euclidean/Borel/Haar/normed-space instances, fixed to Ambient and volume | typing | — |
| ContinuousLinearMap fields: underlying map, additivity, real homogeneity, continuity | source | — |
| IsBoundaryTrace: arbitrary w : W1p | source | — |
| IsBoundaryTrace: arbitrary f : ambient → ℝ | source | — |
| IsBoundaryTrace: ContinuousOn f (closure Ω) | source | — |
| IsBoundaryTrace: value w = f volume-a.e. on Ω | source | — |
| IsBoundaryTrace: boundary-a.e. variable z and equality T w = f | source | — |
| T : continuous real linear map W1p → boundary Lp | source | — |
| hT : IsBoundaryTrace Ω p T | source | — |
| u : W1p volume Ω p | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| k : ℝ | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| B : Opens ambient, underlying set | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| B.isOpen | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| BoundaryLEOn: ζ : ambient → ℝ | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| BoundaryLEOn: ContDiff ℝ ∞ ζ | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| BoundaryLEOn: HasCompactSupport ζ | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| BoundaryLEOn: tsupport ζ ⊆ B | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| BoundaryLEOn: every x has 0 ≤ ζ x | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| BoundaryLEOn: existential w : W1p | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| BoundaryLEOn: w ∈ w1p0Submodule | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| BoundaryLEOn: value w = ζ max(value u−k,0) a.e. | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |
| w1p0Submodule: smooth test functions | standing | — |
| w1p0Submodule: compact support contained in Ω | standing | — |
| boundary-a.e. z and premise z ∈ B | ruled | plan.md section 7, project-lemma decision of 22 November 2026 |

Definition closure and traps. Ambient is EuclideanSpace ℝ (Fin (n+1)), not a dimension-zero fallback. HasLipschitzBoundary expands to actual local graph charts. Each chart has exactly six fields, listed above, and Fits is an equality of the local open region with a strict epigraph. Global graph domains introduce no geometric restriction: extend a local scalar Lipschitz graph by the Lipschitz extension formula, and shrink the chart. Reflections in the affine isometry are harmless. No connectedness or nonemptiness is needed by the argument. A ball (or an interval when n=0) is a nonempty example; Ω=∅ is allowed and gives the expected zero spaces, not an inconsistency.

The project W1p and w1p0Submodule wrappers unfold directly to TauCeti. W1p is a subspace of Lp value-gradient jets with the weak derivative identity, not a freely chosen gradient. TauCeti's W1p/Basic.lean, mem_w1pSubmodule_iff, explicitly establishes integrability of both test products by Hölder. Smooth compactly supported test derivatives are genuine derivatives, so no junk integral or fderiv=0 fallback defines the space. Uniqueness of weak derivatives makes value determine the jet. All displayed a.e. equalities and inequalities respect the Lp representative; boundary values are obtained through T, never by restricting an arbitrary interior Lp representative.

Surface measure is (volume of the n-dimensional unit ball / 2^n) times diameter-gauge Hausdorff measure, restricted to frontier Ω. The coefficient is finite and strictly positive, including n=0, where it is 1 and H⁰ counts points. No division by zero or zero measure fallback occurs. The real scalar target has all required completeness and measurability properties. No L∞ duality, L¹ weak subsequence compactness, or vector-valued generalization is being asserted.



Mechanical warnings and verification limits. `python3 tools/mfg.py coherence` was attempted without --write; it stopped at PermissionError for ~/WorkLocal/lean4mfg/memory.lock before producing warnings. I streamed the existing .lake/build/lean4mfg/production.json (dated December 3) and inspected all 17 requested declaration records and their local_closure entries: no non-theorem entry has prop=true. This is cached-export evidence, not a fresh coherence pass. Direct source inspection of the definitions agrees: IsBoundaryTrace, HasLipschitzBoundary, Fits and BoundaryLEOn all take arguments; none hides an assumed fixed theorem. No rebuild or fingerprint update was performed.

