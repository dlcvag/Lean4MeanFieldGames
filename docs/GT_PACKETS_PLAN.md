# First Gilbarg–Trudinger packets

Planning snapshot: 20 November 2026, branch `work/GT-FIRST-PACKETS-PLAN`, base
`cf472ad386c3d3794c6942a9e3ada82cb452e6ec`. Book registry: `GilbargTrudinger2001`,
existing bibliography key `GilTru`. This is a proposed work breakdown, not a statement
approval, fidelity audit, coverage record or claim of newly checked proofs.

## Scope and confidence

The inventory contains **92 entries in the requested chapters**: 14 in chapter 2,
12 in chapter 3, 28 in chapter 7 and 38 in chapter 8. All are assigned below, once
each, to packets of two to six book entries. The inventory's 24 unread `Result`
entries include **15 in these chapters**. The other nine belong to chapters 4, 5,
6, 9 and 17 and are outside this plan. No inventory entry or bibliography key is changed.

The book scan is absent from this clone. The short statements below are planning
paraphrases, not complete contracts. In particular, OCR often preserves hypotheses
but loses the conclusion. The confidence column records the basis of each identification:

- **O**: the inventory words identify the result; any missing hypotheses still need checking.
- **O+M**: the words give a clue, but identification or completion also uses memory/inference.
- **M/U**: unread `Result` entry or unusable OCR; a best guess from memory/context,
  **unverified**. For `Result` entries the kind and page are also unknown.
  A dash preserves the inventory's unknown page.
- **O+M+W**: also corroborated against an external OCR transcription of the book, without
  verifying the printed page image. This is still provisional.

Every entry relying on memory has `M` in its flag. Even an `O` entry is not ready
for a challenge until its actual hypotheses, quantifiers and constants are read.
The publisher confirms the chapter scopes and pagination for
[chapter 2](https://link.springer.com/chapter/10.1007/978-3-642-61798-0_2) and
[chapter 3](https://link.springer.com/chapter/10.1007/978-3-642-61798-0_3).
The intentional external OCR cross-check was for 2.1 and 3.6, 3.8–3.12, using this
[transcription of the primary book](https://djvu.online/file/jxRRleAzbYjsl);
it does not replace the owner's scan. Searches also surfaced incidental chapter-7
and chapter-8 OCR snippets; none was accepted as verified text. The table keeps
2.1 unverified as requested.
No book proof or long source passage is copied.

Two apparent extraction errors need particular attention: **7.10, page 162**, has
an explanatory sentence instead of a theorem opening, and **8.1, page 217**, has
what looks like a later proof/problem fragment. Their reported pages are retained,
not silently corrected. Guessed neighboring page locations are not evidence.

## Settings, interfaces and acceptance conditions

The settings below implement `plan.md` §14. A packet's setting code is part of its
specification, with the extra domain assumptions in its row.

| Code | Proposed setting |
|---|---|
| E | Real-valued functions on open subsets of `EuclideanSpace ℝ (Fin n)`, Lebesgue measure, positive dimension; GT's dimension restrictions retained when the source is checked. Classical results use actual interior differentiability and continuity on the closure where needed. |
| B | E on a ball of positive radius with compact closure inside the ambient domain; scaling from the unit ball is an explicit lemma, not a change of theorem. |
| P | The explicit plane `EuclideanSpace ℝ (Fin 2)` for GT's planar results. |
| S | Euclidean `W^{k,p}(Ω)` and `W₀^{k,p}(Ω)`, using restricted Lebesgue measure and almost-everywhere classes; `W₀` means closure of compactly supported smooth functions. Exponents and endpoint restrictions are explicit. |
| V | Real `H₀¹(Ω)` on a bounded Euclidean open domain, with continuous/coercive bilinear forms and continuous linear functionals. Shared functional-analysis lemmas may be abstract real Hilbert/Banach results, then specialized. |
| W | Real scalar divergence-form weak elliptic equations on Euclidean open domains, tested against compactly supported smooth functions and then admissible Sobolev tests. Boundary inequalities are expressed by positive/negative parts in `H₀¹`, not pointwise evaluation of an arbitrary representative. |

GT's classical convention is `Lu = a:D²u + b·Du + c u`; local classical code
uses a negative principal part. The chapter-8 convention also needs a signed
bridge: the general GT operator has **two independent first-order vectors**, one
inside a divergence and one outside it. Removing one of them is a special case,
not coverage of the book theorem. Coefficient sign conditions such as GT (8.8)
must be transcribed in their distributional form before any contract is written.

Use Mathlib first, then TauCeti **through the local interface layer**, without
copying either library. Definitions needed by statements belong in `Spec/` or
`Interface/`; existing raw definitions are not permission to bypass this rule.
Euclidean Sobolev facts belong in `AnalysisBase`; elliptic facts in `PDEBase`.
`MFG` and paper packages consume them downstream. No library imports a paper,
and no paper imports another paper. Library challenges import only Mathlib,
`Spec/` and `Interface/`, with no transitive path to their own solution. A paper's
challenge remains independent, importing only Mathlib/TauCeti, with its own
definitions copied identically into that paper's `Spec/`.

For future implementation packets, prepare definition behavior evidence, the
note and independent challenge, and log any change to an existing trusted layer
in `docs/SPEC_CHANGES.md`. Establish instances before drafting a statement that
requires them. Check nonzero radii, finite/nonzero measure, integrability,
differentiability, boundedness of suprema and nonempty Perron families explicitly:
Lean's default values must not prove a vacuous version. Periodic and cylinder
corollaries come after Euclidean statements and require real bridges; a torus
result is not an arbitrary-domain result.

All existence claims below about code mean **a declaration and its proof body
were found by reading**. No build, challenge check, kernel replay or review was
run. Implemented, challenge checked and reviewed remain separate statuses.
There are no proposed Lean signatures in this document; all proposed statement
shapes and interface work are **not compiled**.

## Declaration evidence

Paths are relative to this clone. To keep the table readable, `TC/` expands to
`.lake/packages/TauCeti/TauCeti/` and `ML/` to `.lake/packages/mathlib/Mathlib/`.
Every evidence ID below specifies full declaration names and source line numbers;
packet rows refer to these IDs rather than repeating the long paths.
The inspected pins in `lake-manifest.json` are Mathlib
`074063781836922cb02701cd12943c9f51731afa` and TauCeti
`1f9b4414105d86e487a4ac4c3d3397076a44d0d2`, with Lean `v4.35.0`.

### Harmonic and classical elliptic evidence

| ID | Exact declarations and locations | What the evidence actually supplies |
|---|---|---|
| H0 | `InnerProductSpace.HarmonicAt`, `InnerProductSpace.HarmonicOnNhd` — `ML/Analysis/InnerProductSpace/Harmonic/Basic.lean:41,48`; `InnerProductSpace.HarmonicOnNhd.sub` — same file:144 | Mathlib's harmonic predicate includes local C² regularity and vanishing Laplacian; subtraction is available. |
| H1 | `PDEBase.Elliptic.harmonic_average_toSphere_eq`, `PDEBase.Elliptic.harmonic_setAverage_ball_eq` — `lean/PDEBase/Interface/Harmonic.lean:47,59`; `TauCeti.le_average_toSphere_of_laplacian_nonneg`, `TauCeti.le_setAverage_ball_of_laplacian_nonneg` — `TC/Analysis/InnerProductSpace/Harmonic/MeanValue/Basic.lean:407,464` | Existing local equalities; upstream submean inequalities for C² subharmonic functions. Supermean inequalities follow by negation. |
| H2 | `PDEBase.Elliptic.harmonicOnNhd_of_setAverage_ball_eq` — `lean/PDEBase/Interface/Harmonic.lean:71`; `TauCeti.eqOn_const_of_laplacian_nonneg_of_isMaxOn` — `TC/Analysis/InnerProductSpace/Laplacian/StrongMaximumPrinciple.lean:335`; `PDEBase.Elliptic.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen` — `lean/PDEBase/Interface/Harmonic.lean:95` | Ball-average converse; subharmonic strong maximum; local harmonic specialization. Preconnectedness matters. A spherical-average converse needs a bridge. |
| H3 | `PDEBase.Elliptic.harmonic_weak_maximum_principle`, `PDEBase.Elliptic.harmonic_dirichlet_uniqueness` — `lean/PDEBase/Elliptic/HarmonicMaximum.lean:68,104`; `PDEBase.Elliptic.eqOn_of_laplacian_eqOn_of_eqOn_frontier` — `lean/PDEBase/Interface/Harmonic.lean:107` | Local bounded-open harmonic results and compact-set Poisson uniqueness. The latter assumes C² regularity and equal Laplacians on `interior K`; substituting `K = closure Ω` can strengthen assumptions on an irregular open Ω. |
| H4 | `PDEBase.Elliptic.harnack_inequality` — `lean/PDEBase/Interface/Harmonic.lean:132`; `IsCompact.harnack_inequality` — `TC/Analysis/PDE/Harnack/Basic.lean:178` | Pairwise comparison on compact subsets of a connected open domain, constant nonnegative. Convert to a positive constant and sup/inf form only with the needed boundedness/nonemptiness. |
| H5 | `PDEBase.Elliptic.ballPoissonIntegral`, `PDEBase.Elliptic.harmonicOnNhd_ballPoissonIntegral`, `PDEBase.Elliptic.tendsto_ballPoissonIntegral` — `lean/PDEBase/Interface/Potential.lean:167,175,185`; `TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff` — `TC/Analysis/InnerProductSpace/Harmonic/Ball.lean:79` | Unit-ball Poisson solution, boundary limits, and harmonic scaling. General-radius formula and continuous extension still need assembly. |
| H6 | `TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn` — `TC/Analysis/InnerProductSpace/Harmonic/Convergence.lean:47`; `TauCeti.tendstoLocallyUniformlyOn_iSup_of_monotone`, `TauCeti.harmonicOnNhd_iSup_of_monotone` — `TC/Analysis/PDE/Harnack/Convergence.lean:54,90` | Locally uniform limits; monotone families bounded above at one point on a connected open domain. The alternative of divergence to infinity is not included in these declarations. |
| H7 | `InnerProductSpace.HarmonicOnNhd.norm_sub_le_of_norm_le` — `TC/Analysis/InnerProductSpace/Harmonic/Decay.lean:265`; `InnerProductSpace.HarmonicOnNhd.fderiv_apply` — `TC/Analysis/InnerProductSpace/Harmonic/Deriv.lean:74`; `BoundedContinuousFunction.arzela_ascoli` — `ML/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean:110` | Local Lipschitz estimate, harmonic directional derivatives and abstract compactness. Full higher-derivative constants and a compact-exhaustion subsequence theorem need assembly. |
| H8 | `TauCeti.perronFamily`, `TauCeti.perronSolution`, `TauCeti.harmonicOnNhd_perronSolution` — `TC/Analysis/PDE/Perron/Basic.lean:133,157,348` | Supremum of the specified continuous subharmonic family is harmonic on bounded open Ω, with a nonempty family and upper-bounded boundary data. Match this family to GT's definition. |
| H9 | `TauCeti.IsBarrier`, `TauCeti.tendsto_perronSolution_of_isBarrier`, `TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier`, `TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_exterior_sphere` — `TC/Analysis/PDE/Perron/Barrier.lean:73,162,212,281` | Barrier sufficiency and exterior-sphere existence. The full necessity direction in a barrier characterization is not supplied by these declarations. |
| C1 | `PDEBase.Elliptic.ellipticOperator`, `PDEBase.Elliptic.weak_maximum_principle`, `PDEBase.Elliptic.weak_maximum_principle_nonneg_zeroth_order`, `PDEBase.Elliptic.classical_dirichlet_uniqueness` — `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean:37,321,373,447` | Negative principal sign; continuous bounded symmetric coefficients, uniform positive ellipticity, and nonnegative local zeroth-order coefficient. These are useful specializations, not automatic coverage of GT's weaker assumptions. |
| C2 | `TauCeti.PDE.le_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`, `TauCeti.PDE.le_add_of_mul_sub_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier`, `TauCeti.PDE.abs_le_add_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_abs_le_frontier` — `TC/Analysis/PDE/MaximumPrinciple/NonDivergence.lean:255,419,536` | General-matrix maximum and forcing estimates on a compact set's interior, with positive uniform lower ellipticity and bounded drift. GT's pointwise ellipticity normalization and arbitrary-open-domain formulations require comparison. |
| C3 | `TauCeti.fderiv_pos_of_mul_le_laplacian_add_fderiv_of_lt_ball_of_le_sphere` — `TC/Analysis/InnerProductSpace/Laplacian/HopfLemma.lean:253`; `TauCeti.eqOn_const_of_mul_le_laplacian_add_fderiv_of_isMaxOn` — `TC/Analysis/InnerProductSpace/Laplacian/StrongMaximumPrinciple.lean:212` | Hopf and strong maximum with Laplacian principal part and lower-order terms. These do not prove the variable-matrix GT results. |

## Chapter 2: row identifications

| Inventory label | Page | Basis | Proposed statement in words | Packet |
|---|---:|---|---|---|
| Result 2.1 | — | M/U; W corroboration | Mean-value equalities for harmonic functions and inequalities for sub/superharmonic functions, on spheres and balls. **Unverified.** | L1 |
| Theorem 2.2 | 15 | O+M | A subharmonic function attaining its maximum inside a connected domain is constant; reversed minimum statement for superharmonic functions. | L1 |
| Theorem 2.3 | 15 | O+M | On a bounded domain, a sub/superharmonic function continuous on the closure has its extremum controlled by the boundary. | L1 |
| Theorem 2.4 | 15 | O+M | Equal Laplacians and equal Dirichlet boundary data imply equality on a bounded domain. | L1 |
| Theorem 2.5 | 16 | O+M | Harnack comparison for nonnegative harmonic functions on a relatively compact subdomain of a connected domain. | L3 |
| Theorem 2.6 | 20 | O+M | Poisson's formula solves the ball Dirichlet problem for continuous boundary data. | L2 |
| Theorem 2.7 | 21 | O+M | A continuous function is harmonic exactly when it has the mean-value property on interior balls; check whether GT states the spherical, solid or both versions. | L2 |
| Theorem 2.8 | 21 | O | A uniformly convergent sequence of harmonic functions has harmonic limit. | L3 |
| Theorem 2.9 | 22 | O+M | An increasing sequence of harmonic functions either diverges to infinity throughout the domain or converges locally uniformly to a harmonic function. | L3 |
| Theorem 2.10 | 23 | O+M | Interior derivative estimates for harmonic functions on compact subsets; check derivative order and distance-dependent constants. | L4 |
| Theorem 2.11 | 23 | O+M | A uniformly bounded harmonic sequence has a subsequence converging uniformly on compact subsets to a harmonic function. | L4 |
| Theorem 2.12 | 24 | O+M | The Perron upper envelope of the prescribed subfunctions is harmonic in the domain. | L5 |
| Lemma 2.13 | 25 | O+M | A barrier at a boundary point forces the Perron solution to attain continuous boundary data there. | L5 |
| Theorem 2.14 | 26 | O+M | Solvability for every continuous Dirichlet datum is characterized by regular boundary points/barriers; verify the equivalence and the book's definition of regularity. | L5 |

## Chapter 3: row identifications

| Inventory label | Page | Basis | Proposed statement in words | Packet |
|---|---:|---|---|---|
| Theorem 3.1 | 32 | O+M | Weak maximum/minimum principle for an elliptic operator with zero zeroth-order term, on a bounded domain. | C1P |
| Corollary 3.2 | 33 | O+M | With GT's `c ≤ 0`, the boundary positive part bounds a subsolution above; dual lower bound. | C1P |
| Theorem 3.3 | 33 | O+M | Comparison and uniqueness for classical Dirichlet solutions with the appropriate operator ordering and `c ≤ 0`. | C1P |
| Lemma 3.4 | 34 | O+M | Hopf boundary-point lemma under an interior sphere condition; strict normal derivative at a nonconstant boundary extremum. Check all zeroth-order variants. | C2P |
| Theorem 3.5 | 35 | O+M | Strong maximum/minimum principle for general uniformly elliptic operators, with sign restrictions on the extremum when `c ≤ 0`. | C2P |
| Theorem 3.6 | 35 | O+M+W | With c≤0, interior spheres and defined normal derivatives, zero Neumann data force constancy; c<0 somewhere forces zero. | C2P |
| Theorem 3.7 | 36 | O+M | Supremum estimate from boundary values and the forcing divided by the lower ellipticity bound, with controlled coefficient/domain dependence. | C3P |
| Corollary 3.8 | 37 | O+M+W | Absorb a small positive zeroth-order part in the forcing estimate; narrow domains give the required smallness. | C3P |
| Theorem 3.9 | 41 | O+M+W | Distance-weighted gradient bound and logarithmic gradient modulus for Poisson's equation. | C3P |
| Theorem 3.10 | 41 | O+M+W | Planar Harnack comparison for nonnegative solutions with uniformly elliptic variable principal coefficients. | C4P |
| Corollary 3.11 | 44 | O+M+W | Extend that planar comparison to compactly contained subdomains. | C4P |
| Corollary 3.12 | 44 | O+M+W | For uniformly elliptic principal-only equations, entire planar solutions bounded on one side are constant. | C4P |

## Chapter 7: row identifications

| Inventory label | Page | Basis | Proposed statement in words | Packet |
|---|---:|---|---|---|
| Result 7.1 | — | M/U | Mollification of a continuous function converges uniformly on compactly contained subdomains. **Unverified.** | S1 |
| Lemma 7.2 | 148 | O+M | Mollification converges in local Lᵖ, or globally for Lᵖ data after zero extension, for finite p. | S1 |
| Lemma 7.3 | 150 | O+M | Weak derivatives of any multi-index commute with interior mollification. | S1 |
| Result 7.4 | — | M/U | Weak derivatives can be characterized as local L¹ limits of classical derivatives of smooth approximants, with convergence of the functions too. **Unverified.** | S1 |
| Lemma 7.5 | 151 | O+M | Chain rule for weakly differentiable u composed with a C¹ scalar function whose derivative is bounded. Distinguish locally integrable weak derivatives from global W¹ᵖ. | S2 |
| Result 7.6 | — | M/U | Positive/negative parts and absolute-value truncations have weak derivatives given by indicator formulas. **Unverified; exact list of truncations unknown.** | S2 |
| Lemma 7.7 | 152 | O | The weak gradient vanishes almost everywhere on any level set where u is constant. | S2 |
| Result 7.8 | — | M/U | Weak chain rule for Lipschitz, piecewise C¹ scalar compositions, using vanishing gradients on corner levels. **Unverified; allowed nonsmooth set unknown.** | S2 |
| Theorem 7.9 | 154 | O+M | Smooth functions on Ω belonging to Wᵏᵖ(Ω) are dense in its Sobolev norm for finite p; neither compact support nor smoothness across the boundary is asserted. | S3 |
| Theorem 7.10 | 162 (!) | M/U | Zero-boundary Sobolev inequalities: critical-power embedding for 1 ≤ p < n and possibly a supercritical boundedness clause. **OCR is not statement text; exact clauses unverified.** | S3 |
| Result 7.11 | — | M/U | Higher-order Sobolev embeddings obtained by iteration, including continuous/classically differentiable representatives at sufficient order. **Unverified.** | S3 |
| Lemma 7.12 | 159 | O+M | Fractional potential Vμ maps Lᵖ to Lᑫ below the critical exponent on finite-measure sets; endpoint ranges need checking. | S4 |
| Lemma 7.13 | 160 | O+M | Critical fractional-potential exponential estimate for V₁/ₚ applied to Lᵖ data; check power and normalization. | S4 |
| Lemma 7.14 | 161 | O+M | A zero-boundary W¹¹ function is pointwise almost everywhere bounded by the order-one potential of its gradient. | S4 |
| Theorem 7.15 | 162 | O+M | Trudinger exponential integrability for W₀¹ⁿ, n ≥ 2, normalized by the gradient norm. | S4 |
| Lemma 7.16 | 162 | O+M | Convex-domain deviation from an average is controlled by a gradient potential, yielding Poincaré–Wirtinger estimates. Check the averaging subset. | S5 |
| Theorem 7.17 | 163 | O+M | W₀¹ᵖ functions for p > n admit Hölder representatives with exponent 1 − n/p and a norm estimate. | S5 |
| Result 7.18 | — | M/U | A fractional potential of Morrey-class data is bounded above the critical potential order. **Unverified; recover exact exponent convention.** | S5 |
| Theorem 7.19 | 165 | O+M | Gradient-integral growth of order rⁿ⁻¹⁺ᵅ gives an interior α-Hölder representative and oscillation bounds; check boundary variants. | S5 |
| Lemma 7.20 | 165 | O+M | Critical-potential exponential integrability for Morrey-class Mᵖ data, distinct from Lᵖ data. | S6 |
| Result 7.21 | — | M/U | Exponential integrability of Sobolev oscillation under critical gradient growth, of John–Nirenberg type. **Unverified.** | S6 |
| Theorem 7.22 | 167 | O+M | Compact zero-boundary Sobolev embeddings into subcritical Lᑫ and, in the supercritical regime, lower Hölder exponents. Check all endpoint exclusions. | S7 |
| Result 7.23 | — | M/U | Interior Lᵖ difference quotients are bounded by the weak gradient norm. **Unverified.** | S7 |
| Lemma 7.24 | 169 | O+M | Uniform interior difference-quotient bounds imply Lᵖ weak derivatives, with norm control, for 1 < p < ∞. | S7 |
| Theorem 7.25 | 170 | O+M | Density up to the boundary and bounded Sobolev extension on Cᵏ⁻¹,¹ domains; verify support and operator bounds. | S8 |
| Theorem 7.26 | 171 | O+M | Embeddings and compact embeddings for general W¹ᵖ on Lipschitz domains via extension. Recover the full list of cases. | S8 |
| Theorem 7.27 | 171 | O+M | Intermediate derivatives of a zero-boundary Wᵏᵖ function are bounded by ε times its top derivative norm plus Cε times its function norm. | S9 |
| Theorem 7.28 | 173 | O+M | On a C¹,¹ domain, the gradient Lᵖ norm can be absorbed into ε times the second derivative norm plus Cε times the function norm. | S9 |

For 7.1 and 7.4, an additional unofficial search snippet seen during research
agreed with the guesses; neither was verified against page images. The `M/U`
flags deliberately remain. TauCeti's references to GT are corroboration of a
topic, not evidence that its statement equals the corresponding GT statement.

### Sobolev declaration evidence

| ID | Exact declarations and locations | Scope and remaining distinction |
|---|---|---|
| S0 | `MeasureTheory.Lp.dense_hasCompactSupport_contDiff` — `ML/Analysis/Normed/Lp/SmoothApprox.lean:102`; `ContDiffBump.convolution_tendsto_right_of_continuous` — `ML/Analysis/Calculus/BumpFunction/Convolution.lean:94` | Ordinary Lᵖ smooth density and pointwise mollifier convergence. Neither alone proves Sobolev density or uniform compact convergence. |
| S10 | `TauCeti.tendsto_eLpNorm_normed_convolution_sub` — `TC/MeasureTheory/Function/Lp/ApproximateIdentity.lean:161`; `TauCeti.tendsto_normedBumpLp_extendByZero_restrict` — `TC/MeasureTheory/Function/Lp/LocalApproximateIdentity.lean:82` | Whole-space and zero-extend/restrict Lᵖ convergence for finite p. |
| S11 | `TauCeti.HasWeakFDerivOn`, `TauCeti.HasWeakFDerivOn.ae_eq` — `TC/Analysis/Sobolev/WeakDeriv/Basic.lean:256,836`; `TauCeti.HasWeakFDerivOn.fderiv_indicator_convolution_normed` — `TC/Analysis/Sobolev/Mollification/Interior.lean:110`; `TauCeti.Wkp.hasFDerivAt_indicator_convolution_iteratedGradient` — `TC/Analysis/Sobolev/Wkp/Mollification.lean:76` | Weak derivative definition/uniqueness and first-/higher-order mollifier commutation; multi-index and local-limit bridges still need specification. |
| S12 | `TauCeti.W1p.hasWeakFDerivOn_comp`, `TauCeti.W1p.hasWeakFDerivOn_posPart`, `TauCeti.W1p.gradient_posPart_ae` — `TC/Analysis/Sobolev/W1p/ChainRule.lean:375,873,960`; `TauCeti.W1p.gradient_ae_eq_zero_on_level_set` — `TC/Analysis/Sobolev/W1p/LevelSet.lean:47`; `TauCeti.W1p.posPart_mem_w1p0Submodule` — `TC/Analysis/Sobolev/W1p/Truncation.lean:205` | Finite-p chain/truncation/level-set calculus, including zero-boundary truncation. Global composition integrability must not be substituted for the local GT hypothesis. |
| S13 | `TauCeti.Wkp.exists_contDiffOn_approximation`, `TauCeti.Wkp.dense_contDiffOn_representatives` — `TC/Analysis/Sobolev/Wkp/MeyersSerrin.lean:277,291` | Arbitrary-order full Sobolev norm density on an arbitrary open domain for 1 ≤ p < ∞. |
| S14 | `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq` — `ML/Analysis/FunctionalSpaces/SobolevInequality.lean:602`; `AnalysisBase.Sobolev.gagliardo_nirenberg_sobolev_c1` — `lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean:84`; `TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient` — `TC/Analysis/Sobolev/Embedding.lean:263` | Mathlib and local compactly supported C¹ versions; TauCeti zero-boundary Sobolev version for critical finite exponent p* = np/(n−p), including p=1<n. |
| S15 | `TauCeti.eLpNorm_setLIntegral_enorm_sub_rpow_mul_le` — `TC/MeasureTheory/Integral/RieszPotential.lean:173`; `TauCeti.enorm_le_lintegral_enorm_fderiv_mul_enorm_sub_rpow`, `TauCeti.enorm_sub_setAverage_le_of_convex` — `TC/Analysis/Sobolev/Poincare/Potential.lean:281,266` | Subcritical potential estimates and smooth compact-support/convex-domain pointwise estimates. Full critical and Morrey-class potential statements were not located. |
| S16 | `TauCeti.W1p.setLIntegral_exp_abs_value_div_rpow_le` — `TC/Analysis/Sobolev/Trudinger.lean:391`; `TauCeti.W1p.exists_setLIntegral_exp_mul_abs_value_sub_setAverage_ball_le` — `TC/Analysis/Sobolev/W1p/BoundedMeanOscillation.lean:187` | Zero-boundary critical exponential bound and local W¹ⁿ exponential oscillation. Finite-measure and zero-gradient cases matter. W¹ⁿ is stronger than a general Morrey-growth assumption. |
| S17 | `TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex` — `TC/Analysis/Sobolev/Poincare/Wirtinger/W1p.lean:173`; `TauCeti.W1p.exists_holderWith_ae_eq_value` — `TC/Analysis/Sobolev/W1p/Morrey.lean:92`; `TauCeti.W1p0.extendByZeroL` — `TC/Analysis/Sobolev/W1p/Extension.lean:225`; `TauCeti.W1p.holderOnWith_preciseRepresentative_of_setIntegral_norm_gradient_le` — `TC/Analysis/Sobolev/W1p/DirichletGrowth.lean:167` | Weak convex-domain estimate, whole-space finite-p Morrey, zero-boundary extension and interior growth criterion. |
| S18 | `TauCeti.Wkp.exists_contDiffOn_ae_eq` — `TC/Analysis/Sobolev/Wkp/ContDiffRepresentative.lean:101`; `TauCeti.W1p.exists_lipschitzOnWith_preciseRepresentative_of_isCompact` — `TC/Analysis/Sobolev/W1p/InteriorMorrey.lean:265` | Interior higher-order embedding at p=2 and local p=∞ Lipschitz representative. These do not cover every GT higher-order/boundary exponent. |
| S19 | `TauCeti.W1p0.isCompactOperator_valueL` — `TC/Analysis/Sobolev/RellichKondrachov.lean:141`; `AnalysisBase.Sobolev.box_c1_rellich_subsequence` — `lean/AnalysisBase/Sobolev/BoxRellich.lean:941` | First gives W₀¹ᵖ→Lᵖ compactness for bounded Ω, finite p; second concerns smooth functions on boxes. Full subcritical Lᑫ/Hölder compactness needs interpolation/Ascoli. |
| S20 | `TauCeti.W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le` — `TC/Analysis/Sobolev/W1p/DifferenceQuotient.lean:253`; `TauCeti.exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le` — `TC/Analysis/Sobolev/DifferenceQuotient.lean:172`; `AnalysisBase.Sobolev.torus_differenceQuotient_criterion` — `lean/AnalysisBase/Sobolev/TorusDifferenceQuotients.lean:572` | Finite-p interior forward estimate; Euclidean converse only p=2; local torus converse is a different geometry. General 1<p<∞ converse remains work. |
| S21 | `TauCeti.W1p.normalEpigraphExtensionL` — `TC/Analysis/Sobolev/Trace/Epigraph/Extension.lean:92`; `TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_mem_wkp0Submodule`, `TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le` — `TC/Analysis/Sobolev/Wkp/Interpolation.lean:268,322` | First-order single-graph extension; order-two interpolation for zero boundary/whole space, finite p. Global arbitrary-order extension and interpolation are not provided by these results. |
| S22 | `AnalysisBase.Sobolev.morrey_inequality_c1` — `lean/AnalysisBase/Sobolev/MorreyC1.lean:224`; `AnalysisBase.Sobolev.sobolev_restricted_to_lines` — `lean/AnalysisBase/Sobolev/SobolevLines.lean:842`; `AnalysisBase.Sobolev.torus_gradient_eq_zero_on_level_set`, `AnalysisBase.Sobolev.torus_lipschitz_chain_rule` — `lean/AnalysisBase/Sobolev/TorusChainRule.lean:54,956` | Existing smooth Euclidean, whole-space directional and periodic results. Reuse mathematical components without presenting these as full arbitrary-domain GT theorems. |

Vault cross-checks: `vault/AnalysisBase/Sobolev/Morrey-Inequality-C1.md` and
`vault/AnalysisBase/Sobolev/Sobolev-Restricted-To-Lines.md` describe the smooth and
directional restrictions in S22. `vault/PDEBase/Elliptic/Elliptic-Weak-Maximum-Principle.md:7`
links C1 to its challenge and source; its statement records the stronger coefficient
assumptions. The adjacent zeroth-order and uniqueness notes agree on the sign convention.
These checks establish scope, not current review validity. The existing
`lean/AnalysisBase/Interface/Sobolev.lean` reexports periodic/cylinder material;
it does not by itself supply the proposed general-domain Euclidean interface.

## Chapter 8: row identifications

All chapter-8 identifications use memory/reconstruction beyond the short inventory
opening. In addition to the unread entries, **8.9 is particularly uncertain**:
its operator form and solvability conclusion must be recovered before dispatch.

| Inventory label | Page | Basis | Proposed statement in words | Packet |
|---|---:|---|---|---|
| Theorem 8.1 | 217 (!) | M/U | Weak maximum principle for generalized sub/supersolutions under the distributional sign condition. **Snippet and page do not identify the theorem.** | W2 |
| Corollary 8.2 | 180 | O+M | A zero-boundary weak solution of the homogeneous equation vanishes, giving uniqueness. | W2 |
| Theorem 8.3 | 181 | O+M | Unique generalized Dirichlet solvability with Sobolev boundary data and forcing g + div F under the sign condition. | W2 |
| Lemma 8.4 | 181 | O+M | Gårding lower bound: the energy controls a positive gradient norm minus a bounded L² error. | W1 |
| Result 8.5 | — | M/U | Compactness of the mass embedding H₀¹→H⁻¹, u ↦ (v ↦ ∫uv). **Unverified.** | W1 |
| Theorem 8.6 | 182 | O+M | Fredholm alternative and exceptional parameters for the shifted generalized Dirichlet problem. | W2 |
| Corollary 8.7 | 183 | O+M | Sobolev a priori estimate for Dirichlet solutions away from exceptional parameters. | W2 |
| Theorem 8.8 | 183 | O+M | Interior W²,² regularity and estimate for weak W¹,² solutions with sufficiently Lipschitz coefficients and L² forcing. | R1 |
| Theorem 8.9 | 185 | O+M; low confidence | Likely W¹,²∩W²,²loc existence/uniqueness for a nondivergence equation rewritten in divergence form. **Candidate identification only.** | R1 |
| Theorem 8.10 | 186 | O+M | Higher interior Wᵏ⁺²,² regularity from differentiable coefficients and Wᵏ,² forcing. | R1 |
| Corollary 8.11 | 186 | O+M | Smooth coefficients and forcing give an interior smooth representative of a weak solution. | R1 |
| Theorem 8.12 | 186 | O+M | Global W²,² estimate with appropriate boundary smoothness and W²,² boundary lift. | R2 |
| Result 8.13 | — | M/U | Higher global Wᵏ⁺²,² regularity and smoothness up to a sufficiently smooth boundary. **Unverified.** | R2 |
| Theorem 8.14 | 188 | O+M | Classical Dirichlet solvability for smooth data and smooth bounded domains via weak existence and regularity. | R2 |
| Result 8.15 | — | M/U | Global boundedness of weak sub/supersolutions controlled by an L² norm and forcing norms. **Unverified.** | R3 |
| Result 8.16 | — | M/U | Global maximum estimate from boundary data and forcing, removing the solution's L² term under the sign condition. **Unverified.** | R3 |
| Theorem 8.17 | 194 | O+M | Interior essential-supremum bound from an Lᵖ norm and inhomogeneous data. | R3 |
| Theorem 8.18 | 194 | O+M | Weak Harnack estimate for nonnegative supersolutions, with an inhomogeneous error. | R3 |
| Theorem 8.19 | 198 | O+M | Strong maximum principle for generalized sub/supersolutions. | R4 |
| Theorem 8.20 | 199 | O+M | Harnack inequality for nonnegative weak solutions with the allowed lower-order coefficients and forcing error. | R4 |
| Result 8.21 | — | M/U | Homogeneous Harnack consequence on compactly contained subdomains. **Unverified; precise lower-order assumptions unknown.** | R4 |
| Theorem 8.22 | 200 | O+M | Interior oscillation decay and Hölder estimate on nested balls. | R4 |
| Lemma 8.23 | 201 | O+M | A scale-contraction inequality for a nondecreasing function implies a power-decay bound. | R4 |
| Theorem 8.24 | 202 | O+M | Interior Hölder continuity and estimate on compactly contained subdomains. | R4 |
| Result 8.25 | — | M/U | Local boundedness up to the boundary by truncation and extension. **Unverified.** | R5 |
| Theorem 8.26 | 203 | O+M | Boundary weak Harnack estimate with the appropriate boundary truncation. | R5 |
| Theorem 8.27 | 203 | O+M | Boundary oscillation estimate at points satisfying an exterior cone condition. | R5 |
| Corollary 8.28 | 205 | O+M | Continuity up to an exterior-cone boundary when the boundary data have vanishing oscillation. | R5 |
| Theorem 8.29 | 205 | O+M | Hölder regularity near a boundary portion with uniform exterior cones and Hölder data. | R5 |
| Theorem 8.30 | 206 | O+M | Continuous-data Dirichlet solvability on exterior-cone domains, with local Sobolev regularity and closure continuity. | R6 |
| Theorem 8.31 | 209 | O+M | Extend continuous Dirichlet solvability to domains satisfying a Wiener condition. | R6 |
| Theorem 8.32 | 210 | O+M | Interior C¹,α a priori bound for divergence-form weak solutions initially assumed C¹,α. | R7 |
| Theorem 8.33 | 210 | O+M | Boundary/global C¹,α a priori estimate on C¹,α domains with suitable data. | R7 |
| Theorem 8.34 | 211 | O+M | C¹,α Dirichlet existence with Hölder coefficients and the ellipticity/sign assumptions. | R7 |
| Corollary 8.35 | 212 | O+M | Upgrade Sobolev weak solutions with the prescribed boundary data to the C¹,α regularity and estimate. | R7 |
| Corollary 8.36 | 212 | O+M | Local first-derivative Hölder regularity and estimate up to a smooth boundary portion. | R7 |
| Theorem 8.37 | 214 | O+M | Discrete self-adjoint Dirichlet spectrum and completeness of eigenfunctions. | SP |
| Theorem 8.38 | 214 | O+M | Positivity of a first eigenfunction and simplicity of the least eigenvalue on a connected domain. | SP |

### Weak elliptic declaration evidence

| ID | Exact declarations and locations | Scope and remaining distinction |
|---|---|---|
| W0 | `IsCoercive.continuousLinearEquivOfBilin` — `ML/Analysis/InnerProductSpace/LaxMilgram.lean:105`; `AnalysisBase.Monotone.existsUnique_stampacchia` — `lean/AnalysisBase/Monotone/Stampacchia.lean:73`; `AnalysisBase.FunctionalAnalysis.fredholm_alternative` — `lean/AnalysisBase/FunctionalAnalysis/CompactOperators.lean:404` | Real Hilbert Lax–Milgram, coercive variational inequality, and abstract Banach Fredholm alternative. PDE spaces, compact embeddings, forcing functionals and estimates still need assembly. |
| W10 | `TauCeti.PDE.energyIntegrand`, `TauCeti.PDE.energyIntegrand_apply` — `TC/Analysis/PDE/EnergyForm/Basic.lean:86,101`; `TauCeti.PDE.IsWeakSolutionDirichlet`, `TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction` — `TC/Analysis/PDE/DirichletProblem.lean:187,243` | Energy is ∇v·A∇u + (b·∇u)v + c u v. It has no independent u β·∇v term. Dirichlet solution uses zero boundary and L² forcing, with a smooth-test equivalence. |
| W11 | `TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_of_mass_lower_bound` — `TC/Analysis/PDE/EnergyForm/Sobolev.lean:857`; `TauCeti.PDE.isCompactOperator_dirichletMassOperator` — `TC/Analysis/PDE/FredholmAlternative.lean:89` | Gårding for that energy; compactness of the mass perturbation after a coercive inverse, not literally the raw H₀¹→H⁻¹ inclusion. |
| W12 | `TauCeti.PDE.UniformlyEllipticOn.value_le_const_of_measure_ne_top`, `TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_mass_nonneg` — `TC/Analysis/PDE/MaximumPrinciple/Drift.lean:313,446`; `TauCeti.PDE.fredholmAlternative_isWeakSolutionDirichlet_sub_const` — `TC/Analysis/PDE/FredholmAlternative.lean:188` | Weak maximum and bounded-domain existence with arbitrary bounded drift and nonnegative mass; shifted coercive-base Fredholm dichotomy. Full GT divergence drift, distributional sign, forcing functionals and adjoint compatibility need additional work. |
| W13 | `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith` — `TC/Analysis/PDE/Regularity/Basic.lean:293`; `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL` — `TC/Analysis/PDE/Regularity/Interior.lean:678` | Whole-space H² ingredient with Lipschitz principal coefficients and zero lower-order terms; interior H² with constant principal matrix and bounded lower-order terms. Neither directly supplies full GT 8.8. |
| W14 | `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL` — `TC/Analysis/PDE/Regularity/HigherOrder.lean:238`; `TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq` — `TC/Analysis/PDE/Regularity/Smooth.lean:75` | Higher-order interior and smooth representative theory, both with constant principal matrix and zero lower-order terms. |
| W15 | `TauCeti.PDE.exists_ae_value_le_add_mul_div_mul_rpow` — `TC/Analysis/PDE/MaximumPrinciple/GlobalBoundedness.lean:373`; `TauCeti.PDE.exists_ae_value_le_add_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder` — `TC/Analysis/PDE/Regularity/LocalBoundedness/LowerOrder.lean:110`; `TauCeti.PDE.exists_ae_abs_value_le_mul_add_of_memLp` — `TC/Analysis/PDE/Regularity/Inhomogeneous.lean:170` | Global bound with nonnegative mass and scalar Lʳ forcing, r>1 and 2r>n; homogeneous local bound with bounded drift; local scalar-forcing estimate without lower-order terms. Do not combine these hypotheses without a proof. |
| W16 | `TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value`, `TauCeti.PDE.exists_ae_ae_value_le_mul_value` — `TC/Analysis/PDE/Regularity/Harnack.lean:284,328`; `TauCeti.PDE.UniformlyEllipticOn.ae_value_eq_of_frequently_sub_lt` — `TC/Analysis/PDE/MaximumPrinciple/Strong.lean:165` | Weak/full Harnack and essential-attainment strong maximum for zero lower-order terms and zero RHS. Weak-Harnack exponent s satisfies s>0, (n−2)s<n; ball enlargement and representatives require bridges. |
| W17 | `TauCeti.PDE.exists_holderOnWith_preciseRepresentative`, `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_isCompact_drift` — `TC/Analysis/PDE/Regularity/HolderContinuity.lean:184,210`; `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_memLp` — `TC/Analysis/PDE/Regularity/Inhomogeneous.lean:514`; `TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add` — `TC/Analysis/SpecificLimits/DecayIteration.lean:109` | Interior Hölder for homogeneous equations, a bounded-drift variant, and a scalar-forcing variant; scalar decay iteration. Full GT combinations and boundary versions not established by these declarations. |
| W18 | `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient` — `TC/Analysis/PDE/Regularity/GradientHolder.lean:436` | Interior gradient Hölder estimate for −Δu=−div G with Hölder G. It is not variable-principal-coefficient or boundary Schauder theory. |
| W19 | `TauCeti.PDE.exists_hilbertBasis_forall_isDirichletEigenvalue`, `TauCeti.PDE.isLeast_rayleighQuotient_firstDirichletEigenvalue` — `TC/Analysis/PDE/Spectrum/Basic.lean:543,444` | Symmetric coercive Dirichlet spectral basis and least Rayleigh quotient. First-eigenfunction positivity/simplicity are additional work; mass shifts require care. |
| W20 | `PDEBase.Elliptic.interval_dirichlet_weak_solution` — `lean/PDEBase/Elliptic/IntervalDirichlet.lean:445`; `AnalysisBase.FunctionalAnalysis.exists_countable_hilbertBasis_eigenvectors` — `lean/AnalysisBase/FunctionalAnalysis/CompactNormal.lean:243` | Existing interval −u″+u=f result and abstract complex compact-normal spectral basis. Neither is a general real multidimensional GT statement. |

Additional vault checks: `vault/AnalysisBase/Monotone/Stampacchia.md:16,28`
distinguishes variational inequalities from Lax–Milgram;
`vault/AnalysisBase/FunctionalAnalysis/Compact-Normal-Hilbert-Basis.md:23`
concerns abstract compact-normal theory. The word “weak” in the local classical
maximum-principle filename refers to the strength of the principle, **not** to
generalized weak solutions.

## Registered-paper consumers

These consumer codes expand to existing registry slugs, not new bibliography keys.
“Documented” refers to a recorded mathematical need; it does not certify that the
analysis's old implementation-status comments remain current. No direct use of a
particular GT label is claimed unless established separately.

| Code | Registered paper and evidence | Relevance and limits |
|---|---|---|
| FGU | `FerreiraGomesUcer2025` — `paper_registry/analysis/FerreiraGomesUcer2025.md:48` | Documented weak derivatives, density, weak closure and periodic Poincaré. The analysis explicitly says compact embedding is not used; do not assign Rellich merely because this is an existence paper. |
| Draft | an unpublished draft (kept in the private drafts repository) | Documented strong subsequence convergence below the Sobolev exponent; embedding/Rellich consumer after the periodic bridge. |
| FGT | `FerreiraGomesTada2021` — `paper_registry/analysis/TimeDependent-GomesUcer2026-FerreiraGomesTada2021.md:136` | Documented higher-order cylinder Morrey, interpolation, compactness, traces and Lax–Milgram. Euclidean theorems still need cylinder and boundary bridges. |
| GU | `GomesUcer2026` — `paper_registry/GomesUcer2026.toml:315,331,483,499` | Documented one-sided mollification and admissible tests on cylinders; BV/transport needs go beyond GT. |
| GPS15 | `GomesPimentelSanchezMorgado2015` — `paper_registry/GomesPimentelSanchezMorgado2015.toml:211,251,275,323` | Documented maximum-principle and Sobolev energy/iteration needs. Its equations are parabolic; elliptic results are ingredients for later adaptations, not direct discharge of its estimates. |
| GPS16 | `GomesPimentelSanchezMorgado2016` — `paper_registry/GomesPimentelSanchezMorgado2016.toml:19,235` | Documented Sobolev estimates and a Hölder/Sobolev/compactness bootstrap. Same elliptic-to-parabolic limitation. |
| GR | `GomesRicciardi2026` — `paper_registry/analysis/GomesRicciardi2026-graph.md:219,227,234,267` | Documented extension, lateral traces and localized compactness. Its first-order transport boundary condition is not the classical Neumann problem of GT 3.6. |

For harmonic theory, general-matrix classical maximum principles, boundary
elliptic regularity and spectral theory, the book itself is the identified use
allowed by §14. Where no registered paper has an established direct need, the
packet table says so. This avoids presenting a plausible future application as
an existing dependency.

## Packets in dependency order

Read each packet together with its row-identification statements and evidence IDs
above: those give its book labels, proposed conclusions and exact declarations.
Dependencies here are the proposed **local interface** dependencies. Upstream
proofs may already contain a different order; using them through an interface
does not require re-proving the book in its printed order. Independent branches
can proceed in parallel. Resolve unread/misidentified statements before dispatch;
if their true content changes, regroup while preserving the two-to-six size rule.

Before theorem packets, review the minimal definitions/instances for E/S/V/W,
their equivalence to upstream objects, and the classical operator sign bridge.
This is preparatory specification work, not an extra one-statement GT packet.
Definition work must have its own allowed paths in a future delegation.

### Classical and harmonic branch

| Packet; book labels (count) | Dependencies; setting | Reuse and absent work | Difficulty and reason | Papers served |
|---|---|---|---|---|
| L1 — 2.1, 2.2, 2.3, 2.4 (4) | Definitions; E/B, connectedness for 2.2 and bounded Ω/closure continuity for boundary results | H0–H3; restate sub/supermean and subharmonic strong maximum through `PDEBase.Interface.Harmonic`. Add arbitrary-open-domain and equal-Laplacian bridges; do not rely solely on the compact-interior wrapper. | **Medium**: core proofs exist, but subharmonic scope and boundary geometry must match. | GPS15/GPS16 indirectly through future maximum-principle theory; no direct harmonic-paper dependency established. |
| L2 — 2.6, 2.7 (2) | L1; B, continuous boundary data | H5/H2; radius/translation scaling and continuous extension, plus GT's exact choice of mean-value converse. | **Medium**: interface and integral/scaling assembly. | No direct paper need established; foundation for L5 and R6. |
| L3 — 2.5, 2.8, 2.9 (3) | L1/L2; E, connected open domain where required | H4/H6; wrap harmonic Harnack and convergence. Add infinity alternative and sup/inf formulation if the source demands them. | **Medium**: strong upstream match, some order/limit bookkeeping. | No direct paper need established; compactness/barrier foundation. |
| L4 — 2.10, 2.11 (2) | L3; B/E, compact containment and uniform bounds | H7/H6; derive higher derivative bounds and use compact exhaustion plus Ascoli for a single subsequence. Exact book constants/derivative order unresolved. | **Medium**: mathematical ingredients exist, theorem assembly still substantial. | GPS15/GPS16 only as an indirect regularity foundation. |
| L5 — 2.12, 2.13, 2.14 (3) | L2/L3; E, bounded Ω, continuous boundary data | H8/H9; expose Perron/barriers through the interface, prove equivalence of definitions. Necessity of barriers/regularity in the guessed 2.14 equivalence was not located. L4 is useful but not required by the located upstream Perron proof. | **Hard** for the complete equivalence; sufficiency wrappers are medium. | No direct paper need established; serves GT coverage and R6. |
| C1P — 3.1, 3.2, 3.3 (3) | L1 and classical operator interface; E | C1/C2; sign conversion, GT coefficient normalization, comparison and arbitrary bounded open-domain formulation. No silent continuity/uniform-ellipticity strengthening. | **Medium**: local and upstream proofs exist with different hypotheses. | GPS15/GPS16 indirectly; their parabolic comparison remains separate. |
| C2P — 3.4, 3.5, 3.6 (3) | C1P; E, connectedness and explicit interior sphere/normal data | C3 is a Laplacian special case. General variable-matrix Hopf/strong principles and boundary derivative formulation were not located; Neumann constancy follows afterward. | **Hard**: matrix barriers and boundary calculus are genuine gaps. | No direct paper dependency established; in particular not GR's transport boundary result. |
| C3P — 3.7, 3.8, 3.9 (3) | C1P, L4; E/B, bounded-domain coefficient/forcing controls | C2 supplies forcing bounds; absorb a small positive mass part. H7 and potential interface are ingredients for 3.9, whose exact weighted/log-gradient estimate was not located. | **Hard** overall: first two are medium; 3.9 needs new estimate assembly. | GPS15/GPS16 indirectly as future a priori-estimate tools. |
| C4P — 3.10, 3.11, 3.12 (3) | C1P/C2P; P, uniform ellipticity ratios | H4 supplies harmonic comparisons only. General planar nondivergence Harnack, its chaining and entire-solution consequence remain work. | **Hard**: harmonic and divergence-form Harnack cannot replace the target. | No direct registered-paper use established. |

### Sobolev branch

| Packet; book labels (count) | Dependencies; setting | Reuse and absent work | Difficulty and reason | Papers served |
|---|---|---|---|---|
| S1 — 7.1, 7.2, 7.3, 7.4 (4) | Weak derivatives/tests and existing Lᵖ interface; S, local and global variants separated | S0/S10/S11; compact-uniform convergence, local L¹ closure and multi-index translation need assembly. | **Medium**: mostly upstream interfaces, with distinct convergence topologies. | FGU, GU, FGT; GR for approximation ingredients. |
| S2 — 7.5, 7.6, 7.7, 7.8 (4) | S1; S, local weak differentiability plus global finite-p corollaries | S12/S22; piecewise C¹ local chain rule, negative part and endpoint cases must match. Include zero-boundary positive-part preservation for chapter 8. | **Medium**: most finite-p ingredients exist; composition integrability and corner levels need care. | FGU, GU; GPS15/GPS16 for admissible energy/truncation tests. |
| S3 — 7.9, 7.10, 7.11 (3) | S1; S, arbitrary open Ω for interior density, zero boundary for first embedding | S13/S14/S18; exact 7.10/7.11 transcription, higher-order all-p embeddings and endpoints remain. Located imported embeddings can be used now; S4 need not be a local proof prerequisite. | **Hard** for the whole packet; density and first-order restatements are medium. | FGU for density; the draft, FGT, GPS15/GPS16 for embeddings. |
| S4 — 7.12, 7.13, 7.14, 7.15 (4) | S1/S3; S/E, finite measure where required, n≥2 for critical exponential bound | S15/S16; critical potential theorem and almost-everywhere weak pointwise bound not fully located. Keep a zero-gradient branch instead of division by zero. | **Hard**: critical estimates and weak-function passage, despite available Trudinger. | GPS15/GPS16 as energy-estimate foundations; exact critical-potential use not established. |
| S5 — 7.16, 7.17, 7.18, 7.19 (4) | S1/S3/S4; S/B, convexity for 7.16, finite p>n and separate p=∞ case | S15/S17/S18/S22; full weak convex pointwise and Morrey-class potential estimates remain. Define Hölder representatives rather than claiming pointwise regularity of arbitrary a.e. representatives. | **Hard** for the group; interior Hölder/growth restatements are medium. | FGT; GPS16 after a parabolic bridge. |
| S6 — 7.20, 7.21 (2) | S4/S5; S/B, critical Morrey growth | S16 gives a stronger-hypothesis W¹ⁿ version only. General Morrey-class critical potential and oscillation estimates were not located. | **Hard**: a substantive hypothesis gap. | No direct use of these exact critical results established; possible future GPS iteration tools. |
| S7 — 7.22, 7.23, 7.24 (3) | S1/S3/S5; S, bounded Ω for compactness and interior translated domains for quotients | S19/S20/H7; subcritical Lᑫ/Hölder compactness and general-p converse need completion. First expose the existing p=2 converse as a clearly named specialization. | **Hard** for full GT; forward quotient and same-p compactness wrappers are medium. | the draft, FGT, GR; GPS16 for later compactness. Not FGU's stated argument. |
| S8 — 7.25, 7.26 (2) | S1/S3/S5/S7; S, Cᵏ⁻¹,¹ or Lipschitz boundary as appropriate | S21 gives one first-order graph extension. Need global atlas/partition estimates, arbitrary-order extension and general-domain embedding corollaries. | **Hard**: boundary geometry and uniform norm control. | GR and FGT after their boundary/cylinder bridges. |
| S9 — 7.27, 7.28 (2) | S1/S3, S8 for general boundary data; S, zero boundary versus C¹,¹ domain | S21 gives order-two zero-boundary/whole-space finite-p interpolation; arbitrary order, general domains and applicable endpoints remain. | **Hard** for full range; the order-two specialization is medium. | FGT directly at the level of recorded needs; GPS15/GPS16 as estimate ingredients. |

### Generalized elliptic branch

| Packet; book labels (count) | Dependencies; setting | Reuse and absent work | Difficulty and reason | Papers served |
|---|---|---|---|---|
| W1 — 8.4, 8.5 (2) | S2/S3/S7, energy/dual interface; V/W | W0/W10/W11; include both first-order vectors in the form and distinguish raw compact mass inclusion from the solved mass operator. | **Medium**: functional-analysis assembly and operator comparison. | FGT for coercive-form methods; full GT operator use not established. |
| W2 — 8.1, 8.2, 8.3, 8.6, 8.7 (5) | W1, zero-boundary truncation from S2; W/V | W12/W0; add divergence drift, distributional sign, g+div F functionals, nonzero boundary lifts, full Fredholm compatibility and resolvent estimate. | **Hard** for full GT; existing narrower existence/max wrappers are medium. | FGT for the abstract method; GPS15/GPS16 indirectly. |
| R1 — 8.8, 8.9, 8.10, 8.11 (4) | W2, S7's p=2 quotient and S3 embeddings; W, local interior estimates | W13/W14; local variable-coefficient H² and higher-coefficient differentiation require work; resolve 8.9 before drafting. | **Hard**: neither constant-matrix interior nor whole-space estimates alone give full scope. | FGT/GPS16 as possible regularity ingredients, with cylinder/parabolic bridges; direct GT use unestablished. |
| R3 — 8.15, 8.16, 8.17, 8.18 (4) | W2, S2/S3; W, measurable uniformly elliptic coefficients and source-checked forcing exponents | W15/W16; combine full lower-order and divergence forcing scope, not independent special cases. Preserve essential suprema and weak-Harnack exponent restrictions. | **Hard**: iteration core exists, full GT perturbations still need proof. | GPS15/GPS16 indirectly for later parabolic iteration. |
| R4 — 8.23, 8.19, 8.20, 8.21, 8.22, 8.24 (6) | R3; W/B, connectedness where used | W16/W17; scalar iteration first internally, then essential maximum/Harnack/oscillation/Hölder. Full coefficient/forcing combinations, radii and representative bridges remain. | **Hard** for the group; scalar 8.23 is an easy interface comparison once transcribed. | GPS16 indirectly; no direct use of every elliptic label established. |
| SP — 8.37, 8.38 (2) | W1/W2, S7, R3/R4; V/W, bounded connected Ω, symmetric form | W19/W0; handle mass shifts and sign/indexing conventions, then prove first-eigenfunction positivity and simplicity. W20 is only partial abstract/interval evidence. | **Hard** overall; spectral-basis restatement is medium, positivity/simplicity additional. | No direct registered-paper dependency established. |
| R2 — 8.12, 8.13, 8.14 (3) | R1, S8/S9, boundary lift/trace definitions; W on source-checked smooth domains | W13/W14 only interior ingredients. Boundary flattening, tangential quotients, normal derivative recovery and higher boundary regularity were not located. | **Hard**: substantive geometry and PDE estimates. | FGT/GR share boundary infrastructure, but their equations require separate proofs. |
| R5 — 8.25, 8.26, 8.27, 8.28, 8.29 (5) | R3/R4, S8 and boundary truncation; W/B near exterior-cone boundary | W15–W17 are interior ingredients. Boundary weak Harnack, cone oscillation and data-sensitive boundary Hölder not located. | **Hard**: boundary measure geometry and iteration. | No direct elliptic-paper dependency established; GR may share domain infrastructure only. |
| R6 — 8.30, 8.31 (2) | W2/R5, L5, capacity definitions for Wiener branch; W/E | H8/H9 solve harmonic barrier special cases. Full operator continuous-data approximation and Wiener/capacity theory not located in the inspected sources. | **Hard**: substantial capacity and irregular-boundary theory. | No direct registered-paper dependency established. |
| R7 — 8.32, 8.33, 8.34, 8.35, 8.36 (5) | R1/R2/R5, potential estimates and coefficient-freezing infrastructure; W, C¹,α domains/boundary portions | W18 supplies a Laplacian interior ingredient. Full variable-principal-coefficient and boundary C¹,α estimates, existence and weak-solution upgrade remain. | **Hard**: new Schauder assembly and boundary theory. | GPS16 only as a possible future parabolic regularity foundation; no direct elliptic use established. |

The relative placement of SP and R2 is intentional: spectral work need not wait
for boundary Schauder theory. Conversely, weak Harnack/Hölder need no prior
classical C² regularity. The chapter-7 analytical branch can proceed independently
of the classical harmonic branch after its own definitions are ready.

## Permitted adaptation and remaining checks

`plan.md:1037` records the governing 17 November decision. After the Mathlib and
TauCeti checks above, **EllipticRegularityLean first, DeGiorgi second** are permitted
sources to inspect for genuine gaps: S7–S9 extension/compactness/interpolation,
R1–R2 variable-coefficient and boundary regularity, and R3–R5 missing
De Giorgi/Moser coefficient or boundary scope. C2P/C3P/C4P and R7 may also justify
targeted scouting. This is permission to investigate, **not evidence that those
repositories contain the required declarations**; neither was inspected here.

Any later adaptation must retain the source copyright, add the project's
modification copyright and authors, name the exact source file and commit in the
module docstring, say it was modified, and add `NOTICE.md` attribution. Adapt into
the normal library and refactor to its canonical definitions. Do not import those
repositories or edit `vendor/`. No EllipticPDE code or dependency is permitted.
Historical contrary instructions in the plan and old source surveys are superseded.
Mathlib/TauCeti remain dependencies and are never ported, including proof internals.

“Not located” means a scoped source search, not a proof of global absence. Searches
covered `lean/`, relevant `vault/` chapters, Mathlib harmonic/Lᵖ/Sobolev/Ascoli/
Lax–Milgram files, and TauCeti Sobolev, harmonic, potential, maximum-principle,
Perron, energy, Dirichlet, Fredholm, regularity and spectrum files at the pins
above. Search terms included weak derivatives, mollification, chain/truncation,
level set, potential, Morrey, Rellich, quotient, extension, interpolation, Hopf,
Harnack, Perron, Gårding, boundary, Hölder and eigenvalues. Read statement bodies
and namespaces rather than trusting filenames or theorem titles alone.

Before a future packet becomes a contract, recover its original page text/image,
particularly every `M/U` entry and 7.10, 8.1, 8.9. Compare all coefficients,
dimension/exponent endpoints, constants and boundary notions against the selected
upstream declaration. Prove encoding/sign equivalences, then compile/check/audit
under the normal workflow in a separately authorized implementation task. None
of those computational or approval steps was performed here. No reviewed status
or coverage count is upgraded by this plan.

## Ten statements to do first

This is a priority shortlist, not a strict implementation order, after the common
definition/instance work and book verification. Prerequisite packets and companion
statements may need completion first or alongside these choices. The enclosing
packets remain the dispatch units;
these ten are not ten independent one-statement packets. Choosing a statement
does not remove the unresolved companion statements from its packet.

| Order | Book label and statement | Why first |
|---:|---|---|
| 1 | **7.2 — Lᵖ convergence of mollification** | S10 gives a strong starting point for the general-domain Sobolev interface and all weak-solution approximation. |
| 2 | **7.3 — commutation of weak derivatives with mollification** | S11 connects the chosen derivative encoding to smooth approximants; fix the multi-index bridge early. |
| 3 | **7.7 — weak gradient zero on level sets** | S12 is already close and removes a key ambiguity in truncation/chain rules. |
| 4 | **7.6 — positive/negative-part calculus, candidate identification** | Verify the unread row first, then wrap S12; admissible positive-part tests unlock generalized maximum principles. |
| 5 | **7.9 — Meyers–Serrin density** | S13 provides arbitrary-order full-norm density and legitimizes transferring smooth estimates. |
| 6 | **7.10 — zero-boundary Sobolev embedding, candidate identification** | Recover the actual clauses first. S14 supports the central subcritical case used in energy and iteration; retain any further GT clauses as unfinished. |
| 7 | **7.23 — forward difference-quotient estimate, candidate identification** | Verify the unread row, then expose S20 for interior H² work with modest new mathematics. |
| 8 | **2.1 — mean-value formulas/inequalities, candidate identification** | Verify the unread row; H1 already contains the main equalities/inequalities and makes a small harmonic interface packet practical. |
| 9 | **2.2 — subharmonic strong maximum principle** | H2 is a close upstream match and extends the existing harmonic-only local wrapper. |
| 10 | **3.1 — classical weak maximum principle** | C1/C2 offer comparison evidence; resolving signs, coefficient normalization and open-domain boundaries now prevents later PDE contracts from inheriting stronger assumptions accidentally. |

