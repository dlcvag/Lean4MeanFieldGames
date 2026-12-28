# Fidelity comparison: W1p0-Cutoff-Restriction

Auditor: codex (OpenAI), 2026-12-03.

## Source premises recorded before reading the target note and Lean

Sources checked in the main checkout at `literature/books/foundations/` (this worktree has no literature directory). Evans2010.pdf, EvansGariepy2015.pdf and GilbargTrudinger2001.pdf are the local reading copies. Relevant Evans endpoint formulas and GT pp. 94 and 171 were also checked on rendered pages. No other auditor comparison or seeded-test fixture was read.

GT §8.10, p. 202 defines local boundary inequalities for real W^{1,2}(Ω) functions through approximation away from T ⊂ closure Ω; §8.1, p. 179 supplies the global positive-part convention. No separate cutoff-restriction theorem is printed there. The expected auxiliary assertion is: for every open V, every smooth compactly supported ζ with support inside V, and every u in W^{1,p}_0(Ω), the restriction of ζu lies in W^{1,p}_0(Ω∩V). Its proof should multiply the approximating tests and restrict them. For local inequalities ζ must be nonnegative; an arbitrary localizing cutoff for membership need not be. All data are universal, the resulting Sobolev representative is existential. The p=∞ closure interpretation must be retained.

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
| cutoff restriction: V : Opens E | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universal data; Opens includes its underlying set and openness field. |
| cutoff restriction: w : W1p mu Omega p | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universal data; Opens includes its underlying set and openness field. |
| cutoff restriction: ζ : E→ℝ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universal data; Opens includes its underlying set and openness field. |
| BoundaryLEOn.restrict: V : Opens E | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universal data; Opens includes its underlying set and openness field. |
| BoundaryLEOn.restrict: u : W1p mu Omega p | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universal data; Opens includes its underlying set and openness field. |
| BoundaryLEOn.restrict: k : ℝ | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universal data; Opens includes its underlying set and openness field. |
| BoundaryLEOn.restrict: B : Opens E | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; universal data; Opens includes its underlying set and openness field. |
| hw : w ∈ w1p0Submodule | source | Zero-boundary input, understood as closure of tests. |
| hζ : ContDiff ℝ ∞ ζ | source | Smooth multiplier. |
| hζc : HasCompactSupport ζ | source | Compact closed support. |
| hζV : tsupport ζ ⊆ V | source | Support strictly inside the open V, not just closure V. |
| w′ : W1p mu (Omega⊓V) p, existential | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; resulting Sobolev element. |
| w′ ∈ w1p0Submodule mu (Omega⊓V) p | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; actual zero-boundary membership on the intersection. |
| x in value w′ =ᵐ ζ·value w | typing | A.e. variable on the restricted intersection measure. |
| hu : BoundaryLEOn u k B | ruled | plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026; independent proof sketch below; precisely the assumed local inequality. |
| w1p_restrictL domain U=Omega⊓V | typing | Intersection of open sets. |
| w1p_restrictL inclusion inf_le_left | typing | The intersection is a subset of Omega. |
| BoundaryLEOn conclusion portion B⊓V | ruled | docs/SPEC_CHANGES.md, 25 November 2026, the portion B becomes open (owner decision); omits the artificial new boundary outside V. |

## Definitions and setting checks

The setting is the explicit owner-approved exception in `docs/SPEC_CHANGES.md`, 25 November 2026. Choose an orthonormal basis to identify E with R^d; additive Haar measure is a positive scalar multiple of Lebesgue measure. For finite p this multiplies both value and gradient norms by the same positive factor, and for p=∞ it preserves essential bounds. Hence a.e. order, closures and continuous multiplication/restriction are unchanged. This is an independent mathematical justification of the ruling, not an appeal to hidden geometry. Finite dimension is explicit; no infinite-dimensional space with only zero compact tests is admitted. Dimension zero is harmless and the usual line/plane cases are nonempty instances.

`W1p` abbreviates TauCeti’s closed submodule of Lp value-gradient jets. I inspected `Interface/Sobolev/WholeSpace.lean` and the pinned upstream `W1p/Basic.lean`, in particular `mem_w1pSubmodule_iff`, as well as `W1p/Zero.lean`. The underlying weak condition tests all smooth functions with compact support inside Omega; p≥1 makes the test pairings integrable. The value and gradient are projections, never `fderiv` with a nondifferentiability fallback. `w1p0Submodule` is precisely the **norm closure** of the test-function range, not the full subspace of functions with pointwise zero boundary values.

Separate definition checks for W1p and w1p0Submodule: **body PASS; carrier/type PASS; independence of representatives PASS; characterization PASS** as the weak Sobolev space and norm closure of tests; **arbitrary-choice dependence PASS**. In particular smooth density in W¹,∞ is not assumed. The Lp representative can be chosen noncanonically, but a.e. statements and the weak derivative are invariant under that choice. Weak derivatives are unique in this finite-dimensional, Haar-measure setting.

`BoundaryLEOn` from `Spec/Sobolev/BoundaryInequality.lean` quantifies every nonnegative smooth ambient cutoff with compact support inside the open B, then asks for a zero-boundary Sobolev element whose value equals the cutoff positive part a.e. Separate checks: **body PASS; carrier/type PASS; representative independence PASS; characterization PASS for the explicitly defined cutoff condition; arbitrary-choice dependence PASS**. A signed cutoff causes no loss: multiply by a nonnegative cutoff equal to 1 on its support and use stability under smooth multiplication. For finite p this is a local Sobolev boundary condition; it is not silently asserted to equal GT’s approximation definition on every arbitrary subset T. The linked definition note explicitly disclaims such an equivalence and cites the owner’s open-B ruling. Since B is open, a cutoff can detect every local boundary neighborhood; sets with empty interior are not smuggled in as portions.

At p=∞, **characterization as an ordinary boundary-only condition FAILS**, while the closure definition and the algebraic theorems below remain correct. On Omega=(-2,2), the tent u=max(0,1-|x|) vanishes near the boundary, but its gradient jumps at zero. It cannot be a W¹,∞ limit of smooth functions. A cutoff equal to 1 on the tent makes BoundaryLEOn u 0 (-3/2,3/2) false even though that boundary portion is empty. This is not a counterexample to the requested theorem: the linked `Boundary-Inequality-Sobolev-Sense` note explicitly defines the infinity case as the stronger closure predicate. The target note uses that link. Its phrases “on the boundary” at infinity must be read with that explicit qualification; wording could be clearer if it repeated the qualification locally.
## Source against note; note against Lean

Checked `BoundaryInequality.lean:314,373` against both challenge targets. The first conclusion is an existential element of W¹,p_0(Omega∩V), with equality only a.e. **on the intersection**, exactly as stated. ζ is arbitrary signed, with no accidental positivity assumption; its closed support is a subset of V. The second uses the actual continuous restriction map and has portion B∩V, so it does not assert a boundary condition on the newly cut face Omega∩∂V. There is no p≠∞ hypothesis in either target.

GT’s local boundary definitions motivate these results but do not print them. The note is tagged project lemma, explicitly says this, and correctly does not rely on the unavailable Ladyzhenskaya–Ural'tseva book. The owner setting and open-portion rulings authorize the finite-dimensional Haar and open-B formulations. As above, at infinity the phrase “boundary inequality” refers to the linked closure definition, whose stronger interior requirement is explicit there; it must not be interpreted as trace-only data.

Independent proof sketch, including infinity: choose interior tests w_j→w in W¹,p by the definition of w∈W¹,p_0. The map v↦(ζv)|_{Omega∩V} is bounded linear, since ζ and its derivative are bounded and restriction decreases the value-gradient norm. Each ζw_j is smooth with compact support inside Omega∩V, so their norm limit gives the required element. This argument uses approximation of w **already in the test closure**, not false density of tests in all W¹,∞. For the second assertion, take a nonnegative test ζ supported in B∩V and obtain w∈W¹,p_0(Omega) representing ζ(u-k)⁺. Choose η smooth, compactly supported inside V, equal to 1 on tsupport ζ. Apply the first result to ηw, then restrict a.e. identities; ηζ=ζ. This proves precisely BoundaryLEOn of the restricted input on B∩V.

`w1p_restrictL` is an abbreviation of TauCeti’s genuine restriction of the Lp jet followed by the induced weak-derivative membership; the upstream `W1p/Restriction.lean` identifies both components a.e. and proves contractivity. Separate definition checks: **body PASS; carrier/type PASS; representative independence PASS; characterization PASS; arbitrary-choice dependence PASS**. The inclusion proof is purely structural. It never chooses a zero function as a fallback for a function lacking regularity.

The support requirement matters. For example, let Omega=(-2,2), V=(-1,0)∪(0,1), choose a smooth ζ supported in [-1,1] and equal to 1 near zero, and choose w a smooth interior bump equal to 1 there. Then tsupport ζ⊆closure V, but the restriction ζw has nonzero one-sided values at the puncture and is not in W¹,p_0(Omega∩V). Thus replacing V by its closure in the support premise would break the result, even for p=2. The actual stronger support premise excludes this example.

The witness w′ may depend on w,ζ,Omega,V,p,mu; no quantitative uniform constant is asserted. Inputs exist with genuine nonzero product: take intervals with a smaller V and two interior bumps with overlapping supports. For the second rule, take smooth zero-positive-part or compactly supported positive data and B meeting the boundary. Empty intersections are harmless. The predicates use a.e. identities and smooth products, no divergent integrals or division. The first conclusion’s finite norms come from actual Sobolev membership. No unjustified vector-valued target, L∞ duality statement, or L¹ weak subsequence is involved. Both targets are the advertised localization results and not weaker existence assertions.

## Mechanical checks and limits

The read-only `python3 tools/mfg.py coherence` attempt failed before warnings at `memory_place()`: `PermissionError` for `~/WorkLocal/lean4mfg/memory.lock`. No successful mechanical warning enumeration is claimed. I inspected the target signatures, the local Spec and Interface definitions, and the upstream Sobolev closure/weak-derivative definitions. None of these predicates is a zero-argument Prop hiding an assumed fixed theorem; in particular BoundaryLE and BoundaryLEOn take the function, level and geometric parameters, and the weak Sobolev membership uses genuine test identities. This manual inspection does not certify the full compiled closure or unrelated coherence warnings. The mechanical limitation is retained explicitly.

Production signatures match their named challenge targets, including all section variables and finite-exponent restrictions. No rebuild or audit/approve/review command was run, no git writes were used, and no other auditor comparison was read. This is a fidelity verdict, not a fresh kernel-check certificate.

Final format checks: the repository’s `comparison_table_problems` and `comparison_verdict` functions accept this report. Read-only `mfg.py preflight` passes. A direct comparison of all 22 requested production/challenge signatures found exact agreement after whitespace normalization; section variables were checked separately. These checks do not replace the blocked coherence run.

Verdict: PASS

Both localization statements have the right support, domain and quantifier conditions and remain valid at infinity for the explicitly defined test-function closure. No excess hypothesis or junk-value loophole was found.
