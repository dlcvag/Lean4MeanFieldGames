# Inventory of Alharbi, *On the L^p-Integrability of Green's Function for Elliptic Operators*

**Date:** 11 December 2026. **Record:** `paper_registry/Alharbi2019.toml`. **Data:** `paper_registry/inventory/Alharbi2019.csv`, the copy the registry names.

## What this is

Every numbered item of AbdulRahman M. Alharbi's KAUST MS thesis (May 2019, 79 pages), in the thesis's order: where it is, a description in our own words, what its proof uses, and a first verdict on where its formal counterpart is or would live. The thesis gives a self-contained account of the elliptic Green's function results of Fabes and Stroock (Duke Math. J. 51, 1984). No statement is copied: read the source for the statement itself.

- **Source.** `literature/papers/Alharbi2019/Alharbi2019-thesis.pdf` (ignored by Git), with its hash in the registry record. The text was extracted with `pdftotext -layout`, and page images were read wherever the text was unclear. Every misprint below was checked against the page image unless it says "text".
- **Pages.** `page` is the PDF page. The printed page numbers agree with the PDF pages.
- **Numbers.** The thesis numbers definitions, theorems and the rest with one counter per section (2.1.1, 2.1.2, ...). The appendices use A.1, B.1.1, B.1, C.1 and so on; B.1.1 and B.1 are different items. The two numbered assumptions, 2.1.2 and 2.2.1, are on the same counter and are listed with kind `assumption`. One unnumbered remark after Lemma C.1 is not listed.
- **How it was read.** Every statement and every proof was read, so `depends_on` is the proof's own use of numbered items. Results the thesis cites from other books (maximum principle, solvability of the Dirichlet problem, Lebesgue differentiation, L^p duality) are not items and are named in the text below.
- **Searches.** Verdicts come from `mfg.py search` and `mfg.py outline` on 11 December 2026, over this library, Mathlib and TauCeti at the current pins. Nothing was compiled. `library-partial` is used for a related declaration in the library, Mathlib or TauCeti that does not give the thesis's statement as it stands; `where` names it and its source, and says what differs. `mathlib` means Mathlib has the statement up to a one-line reduction.

## Counts

### By kind

| Section | Definitions | Assumptions | Theorems | Propositions | Lemmas | Corollaries | Examples | Remarks | Items |
|---|---|---|---|---|---|---|---|---|---|
| 2.1 ABP estimate | 4 | 1 | 2 | 1 | 2 |  | 2 | 4 | 16 |
| 2.2 A_p and A_∞ | 5 | 1 | 2 | 3 | 1 | 1 |  | 7 | 20 |
| 2.3 Green's function | 1 |  |  |  | 2 |  |  | 1 | 4 |
| 3 Fabes–Stroock estimates |  |  | 3 |  | 1 | 2 |  | 1 | 7 |
| A (ABP) |  |  |  |  | 3 |  |  |  | 3 |
| B (dyadic cubes, maximal functions) |  |  |  |  | 2 |  |  | 2 | 4 |
| C (reverse Hölder) |  |  |  |  | 4 |  |  | 2 | 6 |
| **All** | 10 | 2 | 7 | 4 | 15 | 3 | 2 | 17 | **60** |

### By verdict

| Section | `mathlib` | `library-partial` | `library-candidate` | `book` | `expository` |
|---|---|---|---|---|---|
| 2.1 | 1 | 3 | 11 |  | 1 |
| 2.2 |  | 6 | 13 |  | 1 |
| 2.3 |  |  | 2 | 1 | 1 |
| 3 |  |  |  | 7 |  |
| A | 1 | 2 |  |  |  |
| B |  | 4 |  |  |  |
| C |  | 1 | 2 | 1 | 2 |
| **All** | 2 | 16 | 28 | 9 | 5 |

Most of the thesis is general mathematics that belongs in the library: the ABP estimate in `PDEBase`, Muckenhoupt weights and dyadic analysis in `AnalysisBase`. The thesis's own targets are the seven items of Chapter 3, Lemma 2.3.4 and the arithmetic Lemma C.6.

## What each section needs, and what exists

**2.1, the ABP estimate (with Appendix A).** Needs: the concave envelope, the upper contact set and the upper normal mapping of a continuous function on a bounded domain; the cone lemma 2.1.12; an area inequality for a non-injective C^1 map; the AM–GM bound det(AB)^(1/d) ≤ tr(AB)/d for positive semidefinite A, B; then 2.1.14, 2.1.15, 2.1.16 and 2.1.13. Exists:
- the classical weak maximum principle, `PDEBase.Elliptic.weak_maximum_principle` and `gt_weak_maximum_principle`, and TauCeti's non-divergence version with a quantitative bound in terms of sup |f|, not ‖f‖_{L^d} (`TauCeti/Analysis/PDE/MaximumPrinciple/NonDivergence.lean`);
- the Hessian at a maximum, `PDEBase.hessian_apply_self_nonpos_of_isLocalMax`;
- TauCeti's Aleksandrov Monge–Ampère measure, subgradient images, the cone computation and the Aleksandrov maximum principle for convex functions (`TauCeti/Analysis/Convex/MongeAmpere/`);
- Mathlib's area inequality `MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv`;
- the convex envelope `AnalysisBase.Convex.convexEnvelopeInf`, in a different form.

There is no ABP estimate, and no contact set or normal mapping for a function that is not convex.

**2.2, A_p and A_∞ (with Appendix B).** Needs: dyadic cubes, the dyadic maximal function and a Calderón–Zygmund decomposition for a doubling measure; the A_p and A_∞ classes; A_p ⊂ A_∞; reverse Hölder implies A_p. Exists:
- TauCeti's dyadic cubes (half-open, level k of side 2^k);
- the Calderón–Zygmund cubes, for Lebesgue measure only;
- the centered Hardy–Littlewood maximal function and its lower semicontinuity;
- dyadic Lebesgue differentiation;
- John–Nirenberg, and `TauCeti.PDE.exists_setAverage_rpow_mul_setAverage_rpow_neg_le`, an A_2-type bound for supersolutions;
- Mathlib's `IsUnifLocDoublingMeasure`;
- the library's own Hardy–Littlewood and Lebesgue differentiation theorems (`lean/AnalysisBase/Lp/MaximalFunction.lean`).

Nothing about Muckenhoupt weights, A_∞ or reverse Hölder inequalities for weights was found.

**2.3, Green's function.** Needs: Green's function of a smooth-coefficient non-divergence operator on a domain and on balls, its positivity, and solvability with smooth solutions of Lu = φ, u = 0 on a ball. None of these is proved in the thesis. Exists: TauCeti has Green's functions of the Laplacian on balls, discs and half-spaces (`TauCeti/Analysis/PDE/GreenFunction/`), and Lax–Milgram existence for divergence-form operators. Nothing was found for a variable-coefficient non-divergence operator.

**3, the Fabes–Stroock estimates (with Appendix C).** Needs: a definition of a very weak solution of the double-divergence equation L*v = 0 (or ≤ 0), with test functions of class W^{2,∞} (C.2); the L^q norm as a supremum over nonnegative test functions (C.1); ABP in the form 2.1.15; the doubling Lemma 3.2.1; Green's function from 2.3. Exists: the duality bound `MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_mul_le` in TauCeti (`TauCeti/MeasureTheory/Function/Lp/Duality.lean`), which assumes L^q membership that C.1 does not.

## Main gaps

1. The ABP estimate itself, with contact sets and normal mappings for nonconvex functions. Only 2.1.15 (C^2, no lower-order terms) is used downstream.
2. Muckenhoupt theory: the A_p and A_∞ classes, A_p ⊂ A_∞, reverse Hölder ⇒ A_p, and a Calderón–Zygmund decomposition for a doubling measure rather than Lebesgue measure.
3. Very weak solutions of the double-divergence adjoint equation.
4. Green's functions for non-divergence operators with smooth coefficients: existence, positivity, the defining identity, and smooth solvability of the Dirichlet problem on balls. This is the largest gap. A first formalization may take a Green's function as a hypothesis (a structure carrying the representation identity and positivity), since every Chapter 3 constant depends only on λ and d.

## Misprints

| Page | Where | Printed | Meant | Checked |
|---|---|---|---|---|
| 10 | Introduction | "≤ a(x) ≤ λ^{-1}I", with no left-hand side; "Ω ∈ R^d" | λI ≤ a(x) ≤ λ^{-1}I; Ω ⊂ R^d | image |
| 18 | Example 2.1.11 | "let β > 0 be constant", while the cone uses a | a > 0 | text |
| 23 | Proof of 2.1.13, step 1 | α_d ∫_0^M (r^d + μ^d)^{-1} dr | d α_d ∫_0^M r^{d-1} (r^d + μ^d)^{-1} dr (the outer two expressions are right) | image; computed in polar coordinates |
| 24 | Proof of 2.1.13, step 2, (2.19), (2.20) | \|b\|\|Du\| − \|f\| | \|b\|\|Du\| + \|f\|, as (2.21) uses | image; from −f ≤ \|f\| |
| 24–25 | From (2.20) to (2.22)–(2.23) and the constant C | the factor 2^{d−2} of (2.20) disappears | 2^{d−2}/(α_d d^d) in the exponent | image; the factor comes from (2.17) and nothing later removes it |
| 25 | Proof of 2.1.13, step II | v := u − sup^+_{∂Ω} | v := u − sup_{∂Ω} u^+ | image |
| 31 | Proof of 2.2.7 | Ω_α | S_α, the set in the statement | text |
| 35 | Before 2.2.14 | "the A_p class (Definition 2.2.4)" | Definition 2.2.8 | text |
| 38 | Proof of 2.2.17, part II | exponent τ; γ := α^τ c | exponent p; γ := α^p c | image |
| 39 | Proof of 2.2.20, step 1 | "for some r > 0" | r > 1 | text |
| 42 | Proof of 2.2.20, step 3 | C_{δ,γ} "depending only on λ and δ" | on γ and δ | text |
| 47 | Proof of 2.3.3, step 2 | ε = Rαβ^{-2} | ε = rαβ^{-2}: y lies on ∂B_r, and y − εAν ∈ B_r needs ε < 2rα/β², which R fails when R ≥ 2r | image; computed \|y − εAν\|² |
| 54, 59 | Before 3.2.3; Corollaries 3.2.3 and 3.2.5 | circumscribed radius ½ d^{1/d} s, b = d^{1/d}/2 | ½ √d s, b = √d/2 (half the diagonal). They agree only for d = 2. Remark 2.2.11(iv) uses d^{d/2}, consistent with √d | image |
| 58 | After (3.19) | z ≤ c_2(w + (c_1/λ) w^{1/2} z^{1/2}), then the bound with c_1²/(4λ²) and c_1/(2λ) | the coefficient is (c_1/λ)^{1/2}, so Lemma C.6 gives [(c_2^{-1} + c_1/(4λ))^{1/2} − (c_1/λ)^{1/2}/2]^{-2} | image; constant only |
| 60 | Proof of 3.2.5 | \|Q_s\|/\|B_bs\| = b^{-d} α_d^{-1} = 2^d α_d/d | 2^d/(d^{d/2} α_d); α_d belongs in the denominator whichever b is meant. The final constant c_2 c_1^k b^{-1} α_d^{-1/d} is right | image |
| 64 | Proof of 2.1.12 | (y, u(k)); "since u ≤ 0 on Ω" | (y, u(y)); u ≤ 0 on ∂Ω, since z ∈ ∂Ω there | text |
| 68 | Proof of A.3 | V_i defined "for j = 1, …, m − 1" | i = 1, …, m − 1 | text |
| 71 | Remark B.2 | N^Δ = 0 | \|N^Δ\| = 0 | text |
| 73 | Proof of C.1 | second case headed "Case 1, q < p" | Case 2 | text |
| 74 | Lemma C.2 | "for every φ ∈ C_c^∞(Ω)", with h unrestricted | for every nonnegative φ, and nonnegative h, as in the definition of L*v ≤ 0 on pages 44 and 51. Otherwise the hypothesis forces equality | text |

## Errors and gaps beyond misprints

- **Lemma C.5 (p. 75).** The proof uses |μ_1| + … + |μ_d| ≤ d (|μ_1| ⋯ |μ_d|)^{1/d}, which reverses AM–GM and fails for eigenvalues 1 and 0. The stated bound is still true: |tr(aH)| ≤ λ^{-1} ‖H‖_trace ≤ λ^{-1} √d ‖H‖_F ≤ λ^{-1} d^{3/2} θ r^{-2}, and √d ≤ (d!)^{1/d}.
- **Lemma C.2 (p. 74).** The proof approximates h in the W^{2,∞} norm by smooth functions. That is impossible for the intended h of Lemma 3.2.1, whose Hessian jumps across a sphere. The proof also uses the bound |L(h − h_n)| ≤ dλ^{-1}|det D²(h − h_n)|^{1/d}, which is false. The lemma holds: mollify, so that D²h_n → D²h almost everywhere, boundedly, on a fixed compact set, and use dominated convergence with v ∈ L¹_loc.
- **Lemma B.1 (p. 69).** It says the dyadic maximal function is lower semicontinuous "by the same argument". This is false. In d = 1 with Ω = R and f the indicator of [0, 1], f^Δ(0) ≥ 1, but f^Δ = 0 at every x < 0, because every dyadic interval containing such an x lies in (−∞, 0]. Nothing later uses it.
- **Lemma C.1 (p. 72).** It assumes v ∈ L^p in order to bound ‖v‖_{L^q}. Theorems 3.2.4 and 3.3.1 apply it with p = d to an L¹_loc adjoint solution and to a Green's function, which are not known to be in L^d. The truncation proof works for any nonnegative measurable v, as the remark after the lemma says, so the hypothesis should be v ≥ 0 measurable.
- **Lemma A.3 (p. 67).** It assumes DF is positive semidefinite, but it is applied to F = Du on the contact set, where D²u ≤ 0; apply it to −Du instead. The limit ε → 0 is not justified, and the contact set need not be compact. Mathlib's area inequality settles the case g = 1. The weighted case follows from the area formula.
- **Theorem 2.2.20 (pp. 41–43).** Proposition 2.2.7 needs μ_ω̂ to be doubling, with its own constant, and the proof conflates that constant with the δ of (2.43). (2.43) is stated relative to the unit cube but applied relative to S_{k−1}, which needs a cube-by-cube argument, as in Stein. The statement is standard.
- **Theorem 3.4.1 (p. 63).** Theorem 2.2.20 concerns weights with a reverse Hölder inequality on all cubes in Ω. Theorem 3.3.1 gives one only on balls B_r with B_{10r/3} ⊂ Ω. A local version of 2.2.20, on a ball, is needed, together with the claim that τ depends only on λ and d.
- **Theorem 3.3.1, last step (p. 63).** The doubling Lemma 3.2.1 must be applied to G, the Green's function of Ω (B_{10r/3} ⊂ Ω), after G̃ ≤ G. It cannot be applied to G̃, the Green's function of B_{3r}, since B_{10r/3} ⊄ B_{3r}. The display writes G_r throughout, and the final combination with (3.21) is left to the reader.
- **Lemmas 2.3.3 and 2.3.4 (pp. 46–48).** These use, without proof, the existence, positivity and smoothness of Green's functions, the solvability of Lu = φ with smooth solutions, and the maximum principle. Lemma 2.3.4 takes the ball centred at 0 without saying so.
- **Remarks 2.1.6(ii) and 2.1.8(i).** "u is concave iff C_u = u" needs Ω convex.
- **Proposition 2.2.14.** The claim that the least constant equals the A_p bound is not proved; only c ≤ A is.

## What depends on Fabes and Stroock rather than being proved here

No numbered statement is quoted from Fabes–Stroock without proof. The thesis proves 3.2.1, 3.2.4, 3.3.1 and 3.4.1 itself, following their argument, and says it fills gaps and adjusts their constants. What the thesis takes from elsewhere, without proof:
- Proposition 2.2.18 (A_∞ ⇒ reverse Hölder), from Stein. It is not on the path to 3.4.1, which uses only the reverse-Hölder-to-A_p direction of 2.2.20.
- Existence, uniqueness, positivity and smoothness of Green's functions for smooth-coefficient operators on Ω and on balls. Definition 2.3.1 assumes them.
- Smooth solvability of the Dirichlet problem on balls (Evans).
- The maximum principle.
- The representation formula of Remark 2.3.2 (Miranda).
- L^p duality (Lieb–Loss).
- Lebesgue differentiation (Evans–Gariepy).

Fabes–Stroock's parabolic results and their results on fundamental solutions are not treated.

## Suggested order

1. Helpers: 2.1.3, the AM–GM determinant bound, A.1 (from Mathlib), A.2 (from `PDEBase`), C.5 (with a correct proof) and C.6.
2. Contact sets and normal mappings: 2.1.4–2.1.12, and A.3 from Mathlib's area inequality.
3. ABP in the C^2 cases: 2.1.14, then 2.1.15, which is all that Chapter 3 needs. Then 2.1.16 and the full 2.1.13 for W^{2,d}_loc, as library work.
4. Weights: 2.2.8–2.2.17 (A_p, A_∞, A_p ⊂ A_∞). Then dyadic maximal functions and a Calderón–Zygmund decomposition for doubling measures (2.2.2–2.2.7, generalizing TauCeti's Lebesgue-measure version). Then 2.2.20, reverse Hölder ⇒ A_p, in a local form for balls. 2.2.18 last, if at all.
5. Adjoint solutions: the definition of L*v ≤ 0 and L*v = 0, C.2, C.1, then 3.2.1, 3.2.3, 3.2.4, 3.2.5.
6. Green's function: settle its formal setting (likely a hypothesis structure), then 2.3.3, 2.3.4, 3.3.1 and 3.4.1.

## Most valuable targets

1. Theorem 3.4.1: comparability of G(x,·) dy with Lebesgue measure, the thesis's main result.
2. Theorem 3.3.1: reverse Hölder for Green's function.
3. Theorem 3.2.4: reverse Hölder for nonnegative adjoint solutions.
4. Theorem 2.1.13 (with 2.1.15): the ABP estimate, for the library, with wide use beyond this thesis.
5. Theorem 2.2.20: reverse Hölder implies A_p, with 2.2.17, the base of Muckenhoupt theory in `AnalysisBase`.
