# Fidelity comparison: Boundary-Inequality-Calculus

Auditor: codex (OpenAI), 2026-12-03.

## Source premises recorded before reading the target note and Lean

Sources checked in the main checkout at `literature/books/foundations/` (this worktree has no literature directory). Evans2010.pdf, EvansGariepy2015.pdf and GilbargTrudinger2001.pdf are the local reading copies. Relevant Evans endpoint formulas and GT pp. 94 and 171 were also checked on rendered pages. No other auditor comparison or seeded-test fixture was read.

GT §8.1, p. 179 starts with real u in W^{1,2}(Ω), Ω a domain in Euclidean space, and defines u ≤ 0 on ∂Ω by u⁺ ∈ W^{1,2}_0(Ω). It defines u ≤ v through u-v. §8.10, p. 202 localizes to a subset T of the closure through approximation avoiding T. These are definitions, not a printed list of six calculus theorems. No elliptic equation or coefficient hypothesis is part of the boundary predicate itself. Expected consequences: order, positive scaling, addition and localization, with all compared functions and levels universally quantified. General p and a cutoff definition require justification; at p=∞ closure of smooth functions is materially stronger than vanishing trace. On unbounded domains a negative constant level can impose integrability at infinity.

## Binder and hypothesis table

The shared rows apply to every target. Remaining rows are scoped by theorem name. Nested bundles/predicates and conclusion witnesses are expanded; repeated ambient parameters use the shared rows.

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| universe u_1 | typing | Universe of the finite-dimensional ambient space. |
| E : Type u_1 | ruled | docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces |
| MeasurableSpace E | typing | Needed to state measure and a.e. predicates. |
| NormedAddCommGroup E | ruled | docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces |
| InnerProductSpace ℝ E | ruled | docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces |
| FiniteDimensional ℝ E | ruled | docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces; excludes the vanishing-test-function trap. |
| BorelSpace E | typing | Measurable structure agrees with the Euclidean topology. |
| mu : Measure E | ruled | docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces |
| mu.IsAddHaarMeasure | ruled | docs/SPEC_CHANGES.md, 25 November 2026, owner ruling on the setting of the TauCeti Sobolev spaces; a positive multiple of Lebesgue measure, not the zero measure. |
| Omega : Opens E | source | Open Sobolev domain. |
| Omega.carrier | source | Underlying subset of E. |
| Omega.isOpen | source | Open-set field, not an extra regularity assumption. |
| p : ℝ≥0∞ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; GT prints p=2, and the note states the general exponent. |
| Fact (1≤p) | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; Banach Sobolev exponent, with endpoint qualifications below. |
| W1p value-gradient jet J | standing | Lp class of (u,g), with the Euclidean product norm. |
| jet AEStronglyMeasurable field | standing | Value and gradient measurable modulo null sets. |
| jet finite-eLpNorm field | standing | Value and gradient really lie in Lp. |
| jet membership in w1pSubmodule | standing | All weak integration-by-parts identities hold. |
| weak-derivative test φ : 𝓓(Omega,ℝ) | standing | Every compact smooth interior test. |
| TestFunction.toFun | typing | Ambient real-valued function. |
| TestFunction smoothness field | standing | Infinitely differentiable. |
| TestFunction compact-support field | standing | Compact closed support. |
| TestFunction support-subset field | standing | Closed support lies inside Omega. |
| weak-derivative direction v : E | standing | Every direction. |
| weak integral identity | standing | Integral of (D_v φ)u+φ⟨v,g⟩ is zero; both terms are integrable. |
| w1p0Submodule carrier | standing | Closure of the range of smooth interior tests in W1p. |
| w1p0Submodule zero_mem | typing | Derived from the zero test function. |
| w1p0Submodule add_mem | typing | Derived from adding test functions and taking closure. |
| w1p0Submodule smul_mem | typing | Derived from scaling test functions and taking closure. |
| w1p0Submodule isClosed | typing | Closed by the closure construction, not an assumed analytic theorem. |
| BoundaryLEOn: ζ : E→ℝ, universal | ruled | docs/SPEC_CHANGES.md, 25 November 2026, the portion B becomes open (owner decision); local cutoff predicate, explicitly defined in the linked note. |
| BoundaryLEOn: ContDiff ℝ ∞ ζ | ruled | docs/SPEC_CHANGES.md, 25 November 2026, the portion B becomes open (owner decision); smooth cutoff. |
| BoundaryLEOn: HasCompactSupport ζ | ruled | docs/SPEC_CHANGES.md, 25 November 2026, the portion B becomes open (owner decision); compact closed support in the ambient space. |
| BoundaryLEOn: tsupport ζ ⊆ B | ruled | docs/SPEC_CHANGES.md, 25 November 2026, the portion B becomes open (owner decision); support inside the open portion neighborhood. |
| BoundaryLEOn: x : E in sign condition | typing | Universal pointwise variable. |
| BoundaryLEOn: 0≤ζ x | ruled | docs/SPEC_CHANGES.md, 25 November 2026, the portion B becomes open (owner decision); nonnegative cutoff. |
| BoundaryLEOn: ∃ w : W1p mu Omega p | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; witness for the localized positive part. |
| BoundaryLEOn: w ∈ w1p0Submodule | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; membership is a real closure requirement. |
| BoundaryLEOn: value w =ᵐ ζ·(value u-k)⁺ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; equality on mu restricted to Omega. |
| x in a.e. positive-part equality | typing | Dummy ambient variable, interpreted a.e. in Omega. |
| of_ae_le: hp : p≠⊤ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; this rule fails for the W¹,∞ closure predicate, as checked below. |
| add: hp : p≠⊤ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; this rule fails for the W¹,∞ closure predicate, as checked below. |
| mono: hp : p≠⊤ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; this rule fails for the W¹,∞ closure predicate, as checked below. |
| boundaryLEOn_of_subset: hp : p≠⊤ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; this rule fails for the W¹,∞ closure predicate, as checked below. |
| of_ae_le: u : W1p | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| of_ae_le: v : W1p | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| of_ae_le: k : ℝ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| of_ae_le: B : Opens E | ruled | docs/SPEC_CHANGES.md, 25 November 2026, the portion B becomes open (owner decision); carrier and openness field specify the local neighborhood. |
| add: u : W1p | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| add: v : W1p | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| add: k : ℝ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| add: l : ℝ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| add: B : Opens E | ruled | docs/SPEC_CHANGES.md, 25 November 2026, the portion B becomes open (owner decision); carrier and openness field specify the local neighborhood. |
| smul: u : W1p | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| smul: k : ℝ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| smul: c : ℝ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| smul: B : Opens E | ruled | docs/SPEC_CHANGES.md, 25 November 2026, the portion B becomes open (owner decision); carrier and openness field specify the local neighborhood. |
| mono: u : W1p | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| mono: k : ℝ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| mono: l : ℝ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| mono: B : Opens E | ruled | docs/SPEC_CHANGES.md, 25 November 2026, the portion B becomes open (owner decision); carrier and openness field specify the local neighborhood. |
| mono: B′ : Opens E | ruled | docs/SPEC_CHANGES.md, 25 November 2026, the portion B becomes open (owner decision); carrier and openness field specify the local neighborhood. |
| boundaryLEOn_of_subset: u : W1p | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| boundaryLEOn_of_subset: k : ℝ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| boundaryLEOn_of_subset: B : Opens E | ruled | docs/SPEC_CHANGES.md, 25 November 2026, the portion B becomes open (owner decision); carrier and openness field specify the local neighborhood. |
| boundaryLEOn_univ_iff: u : W1p | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| boundaryLEOn_univ_iff: k : ℝ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universally quantified data of the stated calculus lemma. |
| of_ae_le: huv : value u ≤ value v a.e. | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; precisely the hypothesis in the note, not an unstated proof assumption. |
| of_ae_le: hv : BoundaryLEOn v k B | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; precisely the hypothesis in the note, not an unstated proof assumption. |
| add: hu : BoundaryLEOn u k B | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; precisely the hypothesis in the note, not an unstated proof assumption. |
| add: hv : BoundaryLEOn v l B | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; precisely the hypothesis in the note, not an unstated proof assumption. |
| smul: hc : 0≤c | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; precisely the hypothesis in the note, not an unstated proof assumption. |
| smul: hu : BoundaryLEOn u k B | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; precisely the hypothesis in the note, not an unstated proof assumption. |
| mono: hu : BoundaryLEOn u k B | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; precisely the hypothesis in the note, not an unstated proof assumption. |
| mono: hkl : k≤l | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; precisely the hypothesis in the note, not an unstated proof assumption. |
| mono: hB : B′≤B | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; precisely the hypothesis in the note, not an unstated proof assumption. |
| boundaryLEOn_of_subset: hB : B≤Omega | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; precisely the hypothesis in the note, not an unstated proof assumption. |
| boundaryLEOn_univ_iff: hOmega : IsBounded Omega | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; precisely the hypothesis in the note, not an unstated proof assumption. |
| BoundaryLE: ∃ w : W1p mu Omega p | source | Global positive part as a Sobolev element, as in GT at p=2; general p uses the explicit project-lemma convention. |
| BoundaryLE: w ∈ w1p0Submodule | source | The positive-part zero-boundary condition. |
| BoundaryLE: value w =ᵐ (value u-k)⁺ | standing | A.e. formulation independent of representatives. |

## Definitions and setting checks

The setting is the explicit owner-approved exception in `docs/SPEC_CHANGES.md`, 25 November 2026. Choose an orthonormal basis to identify E with R^d; additive Haar measure is a positive scalar multiple of Lebesgue measure. For finite p this multiplies both value and gradient norms by the same positive factor, and for p=∞ it preserves essential bounds. Hence a.e. order, closures and continuous multiplication/restriction are unchanged. This is an independent mathematical justification of the ruling, not an appeal to hidden geometry. Finite dimension is explicit; no infinite-dimensional space with only zero compact tests is admitted. Dimension zero is harmless and the usual line/plane cases are nonempty instances.

`W1p` abbreviates TauCeti’s closed submodule of Lp value-gradient jets. I inspected `Interface/Sobolev/WholeSpace.lean` and the pinned upstream `W1p/Basic.lean`, in particular `mem_w1pSubmodule_iff`, as well as `W1p/Zero.lean`. The underlying weak condition tests all smooth functions with compact support inside Omega; p≥1 makes the test pairings integrable. The value and gradient are projections, never `fderiv` with a nondifferentiability fallback. `w1p0Submodule` is precisely the **norm closure** of the test-function range, not the full subspace of functions with pointwise zero boundary values.

Separate definition checks for W1p and w1p0Submodule: **body PASS; carrier/type PASS; independence of representatives PASS; characterization PASS** as the weak Sobolev space and norm closure of tests; **arbitrary-choice dependence PASS**. In particular smooth density in W¹,∞ is not assumed. The Lp representative can be chosen noncanonically, but a.e. statements and the weak derivative are invariant under that choice. Weak derivatives are unique in this finite-dimensional, Haar-measure setting.

`BoundaryLEOn` from `Spec/Sobolev/BoundaryInequality.lean` quantifies every nonnegative smooth ambient cutoff with compact support inside the open B, then asks for a zero-boundary Sobolev element whose value equals the cutoff positive part a.e. Separate checks: **body PASS; carrier/type PASS; representative independence PASS; characterization PASS for the explicitly defined cutoff condition; arbitrary-choice dependence PASS**. A signed cutoff causes no loss: multiply by a nonnegative cutoff equal to 1 on its support and use stability under smooth multiplication. For finite p this is a local Sobolev boundary condition; it is not silently asserted to equal GT’s approximation definition on every arbitrary subset T. The linked definition note explicitly disclaims such an equivalence and cites the owner’s open-B ruling. Since B is open, a cutoff can detect every local boundary neighborhood; sets with empty interior are not smuggled in as portions.

At p=∞, **characterization as an ordinary boundary-only condition FAILS**, while the closure definition and the algebraic theorems below remain correct. On Omega=(-2,2), the tent u=max(0,1-|x|) vanishes near the boundary, but its gradient jumps at zero. It cannot be a W¹,∞ limit of smooth functions. A cutoff equal to 1 on the tent makes BoundaryLEOn u 0 (-3/2,3/2) false even though that boundary portion is empty. This is not a counterexample to the requested theorem: the linked `Boundary-Inequality-Sobolev-Sense` note explicitly defines the infinity case as the stronger closure predicate. The target note uses that link. Its phrases “on the boundary” at infinity must be read with that explicit qualification; wording could be clearer if it repeated the qualification locally.
## Source against note; note against Lean

All six production declarations in `BoundaryInequality.lean:223–308` were checked against `Challenges/AnalysisBase/Sobolev/BoundaryInequality.lean`. Majorization, addition, monotonicity and the interior statement retain p≠∞; positive scaling and the bounded-domain global/local equivalence do not. The note’s six items have exactly these quantifiers and conclusions. Its missing explicit opening “1≤p” is supplied by the linked definition of the spaces and their displayed Lean signatures, rather than a new restriction on the source.

GT prints the p=2 positive-part definition, not these six rules. The note has the required `project-lemma` tag and explicitly says its claims are unprinted consequences. The general p calculus is checked by the following independent proof, under the recorded setting and portion rulings; the unchecked Ladyzhenskaya–Ural'tseva reference is not used as evidence.

1. Majorization: for each ζ≥0, construct the localized positive part in W¹,p by the chain/product rule (a local smooth plateau handles negative k on infinite-volume domains). It lies between 0 and ζ(v-k)⁺. The order-ideal property of W¹,p_0 for finite p puts it in the closure.
2. Addition: 0≤ζ(u+v-k-l)⁺≤ζ(u-k)⁺+ζ(v-l)⁺, and the sum belongs to the closed subspace. Apply the same order-ideal property. This does not assume the conclusion as a bundle field.
3. Nonnegative scaling: (cu-ck)⁺=c(u-k)⁺, including c=0. Scale the existing closure witness; no chain-rule continuity or density at infinity is needed.
4. Raising the level decreases the positive part; a test supported in B′ is also supported in B. Use domination for finite p.
5. If B⊂Omega, every localized positive part has compact support inside Omega. Mollification strictly inside Omega proves its membership for finite p.
6. Boundedness gives a smooth nonnegative cutoff equal to 1 on closure Omega. Testing with it proves the global condition. Conversely multiply its global W¹,p_0 witness by an arbitrary smooth compactly supported ζ; multiplication is bounded in W¹,p and preserves tests, hence their closure for all p.

The domination step itself is the genuine finite-p Sobolev lattice ideal fact: truncate/clamp a Sobolev function by approximating zero-boundary majorants, use the chain rule and dominated convergence in value and gradient, then interior mollification. It fails at infinity, where uniform gradient convergence is unavailable. Concrete checks: take a nonnegative smooth interior bump a with maximum above 1 and transverse level a=1. Majorization fails for u=min(a,1), v=a, k=0; level raising fails for (a-1)⁺; addition fails for u=a, v=-1, k=l=0. Their positive parts acquire corners although the required initial positive parts are smooth or zero. The interior rule fails for the tent. Thus all four finite-exponent hypotheses have an actual endpoint reason; they are not mere limitations of a proof tactic.

`BoundaryLE` separately passes **body, carrier, representative-independence and choice** checks. It characterizes the prescribed global closure condition, and the classical boundary reading is restricted as in the linked definition note. Without boundedness the local/global equivalence would fail: on Omega=R, u=0, k=-1, p=2 every compact cutoff belongs to W¹,2_0(R), so the local condition with B=R holds, but the global positive part 1 is not in L². Boundedness in item 6 prevents this extra condition at infinity from being mistaken for boundary behavior.

There are no uniform constants in these theorems. The existential w in each predicate may depend on u,k,ζ and fixed data; no source demands it be independent of the cutoff. Every rule has nonempty substantive instances on an interval with finite p and smooth functions; p=∞ scaling and equivalence also have smooth positive-part instances. Empty portions/domain cases are legitimate degeneracies, not the only cases. Negative k is handled locally, not by assuming integrability of a global constant on an infinite-volume set. All headline values are a.e. or max/product operations; there is no junk integral or pointwise classical derivative. Scalar functions and finite dimension avoid the other known traps. The actual six rules are stated, rather than a lemma merely suggesting them.

## Mechanical checks and limits

The read-only `python3 tools/mfg.py coherence` attempt failed before warnings at `memory_place()`: `PermissionError` for `~/WorkLocal/lean4mfg/memory.lock`. No successful mechanical warning enumeration is claimed. I inspected the target signatures, the local Spec and Interface definitions, and the upstream Sobolev closure/weak-derivative definitions. None of these predicates is a zero-argument Prop hiding an assumed fixed theorem; in particular BoundaryLE and BoundaryLEOn take the function, level and geometric parameters, and the weak Sobolev membership uses genuine test identities. This manual inspection does not certify the full compiled closure or unrelated coherence warnings. The mechanical limitation is retained explicitly.

Production signatures match their named challenge targets, including all section variables and finite-exponent restrictions. No rebuild or audit/approve/review command was run, no git writes were used, and no other auditor comparison was read. This is a fidelity verdict, not a fresh kernel-check certificate.

Final format checks: the repository’s `comparison_table_problems` and `comparison_verdict` functions accept this report. Read-only `mfg.py preflight` passes. A direct comparison of all 22 requested production/challenge signatures found exact agreement after whitespace normalization; section variables were checked separately. These checks do not replace the blocked coherence run.

Verdict: PASS

The six statements are faithful project calculus lemmas with the indicated endpoint restrictions. Their definitions are genuine closure conditions; the linked infinity qualification is essential and has been checked explicitly.
