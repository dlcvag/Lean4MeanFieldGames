# AG-Energy-Reading — fidelity audit

## Source premises and quantifiers

Section 5.1 of `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, lines 1102–1137 and 1161–1170, uses §§2 and 4 (362–404, 611–635, 698–710, 726–757). On the standing bounded simply connected planar Lipschitz domain, use unit density and any signed L¹ boundary flux of arclength integral zero. Fix its primitive and a W¹,¹ lift b of that primitive with Tb in L¹. For every ψ in the class A, ψ is W¹,¹, ψ−b has zero trace and its distribution Tψ = (2ψₓᵧ,ψₓₓ−ψᵧᵧ) has an integrable vector density g. Then ψ belongs to B and the relaxed energy |Tψ|(Ω)/π equals J[ψ] = ∫Ω |g|/π. Length and variation use the Euclidean norm.

The identification here is distributional. For every smooth compactly supported vector test Φ in Ω, Tψ acts by integrating ψ against 2∂ₓᵧΦ₁ + (∂ₓₓ−∂ᵧᵧ)Φ₂. For **any** proposed integrable g, representing this distribution means equality with the action of g times planar Lebesgue measure on all such tests. Smoothness of ψ and existence of a full L¹ Hessian are not premises. The singular-part formula at lines 1146–1160 is a distinct assertion.

For the measure reading, §2 (396–404) fixes finite vector Radon measures and C₀ duality. In the definition of X_T, first take any ψ in W¹,¹. The question is whether there exists a finite vector measure on Ω giving this action for every test field. The measure, when it exists, has the dual total variation used at 1212–1224. No prescribed trace is needed to interpret Tψ.

I also checked the authors’ 21 December revision of `main_lipschitz_final.tex` (SHA-256 `70a5d998a3a075ee0555b01636b68217e134234b85bba8393d90619044926156`). It gives the distribution formula at 1127–1146, the energy identity at 1187–1196, and uses smooth density and Riesz for the passage to a measure at 1224–1233.

Verdict: PASS

The two targets identify the energy on the whole of A and prove that finite variation is equivalent to existence of a representing measure. They also give its mass and uniqueness. Neither takes a representation theorem as a hypothesis.

## Source against note

In the registered version the note’s citation to line 1160 points to the end of the discussion of concentration. The explicit equality follows at 1161–1170. The note’s description of the items as reading lemmas is important. Item 1 is printed in running text. Item 2 spells out what it takes to replace the paper’s finite-measure condition by a supremum of test pairings. The sentence after `eq:XT_definition` defines the action. It does **not** state a separate uniqueness theorem. The note explicitly disclaims such an attribution. The revision’s Riesz argument and the paper’s dual characterization support this reading.

The note has no `project-lemma` tag. For section 7 I count it as a note on a printed identity with an explicit interpretation of the measure space. `docs/SPEC_CHANGES.md:771–784` records both targets in precisely those roles. I give an independent proof of the interpretation below and count no extra theorem of the paper for it.

The open-set version is sufficient for the local distribution theory on which the later relaxation argument relies. The trace and the regularity of the lift play no role once A membership supplies a density. Item 2 concerns every W¹,¹ function, including those outside B.

## Binders and hypotheses

E stands for `CrowdCollision.energyB_eq_energyA` and R for `CrowdCollision.representsTD2_iff`. Repeated predicate bodies are expanded once. The November closure ruling is recorded as AG-W110-CLOSURE in `paper_registry/AshrafyanGomes2026.toml` and is in the revised text at 396–399.

| Binder or hypothesis | Classification |
|---|---|
| E, Ω arbitrary planar set subject only to openness | ruled (plan.md section 14, concrete Euclidean setting) |
| E, hΩ open | standing |
| E, ψb arbitrary boundary datum b | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| E, ψ arbitrary stream function | source |
| E, hψ membership in classA Ω b | source |
| classA, candidate function in the set description | typing |
| classA, W¹,¹ membership | source |
| First density witness for T | source |
| Second density witness for T | source |
| HasTD2Density for those witnesses | source |
| classA, zero-trace difference from the given lift | source |
| Evaluation point in the classA trace difference | typing |
| HasTD2Density, first component integrable | source |
| HasTD2Density, second component integrable | source |
| Every first component Φ₁ of a test field | source |
| Every second component Φ₂ of a test field | source |
| Φ₁ satisfies IsTestFn | standing |
| Φ₂ satisfies IsTestFn | standing |
| TD2Pairing equals the integral of the density dotted with the test field | source |
| Point in the density action integral | typing |
| energyA, pair of candidate density functions | typing |
| Existence test for a pair satisfying HasTD2Density | source |
| Integration point in the chosen density norm | typing |
| MemW110, integrability of the difference or zero-trace function | ruled (owner decision, 29 November 2026, AG-W110-CLOSURE) |
| MemW110, first candidate limit derivative | ruled (owner decision, 29 November 2026, AG-W110-CLOSURE) |
| MemW110, second candidate limit derivative | ruled (owner decision, 29 November 2026, AG-W110-CLOSURE) |
| First limit derivative integrable | ruled (owner decision, 29 November 2026, AG-W110-CLOSURE) |
| Second limit derivative integrable | ruled (owner decision, 29 November 2026, AG-W110-CLOSURE) |
| Approximating sequence of test functions | ruled (owner decision, 29 November 2026, AG-W110-CLOSURE) |
| Every natural index of that sequence | ruled (owner decision, 29 November 2026, AG-W110-CLOSURE) |
| IsTestFn at each index | ruled (owner decision, 29 November 2026, AG-W110-CLOSURE) |
| Sequence index in the closure limit | typing |
| Integration point in the closure error | typing |
| Integral of the sum of the three absolute errors tends to zero | ruled (owner decision, 29 November 2026, AG-W110-CLOSURE) |
| R, Ω arbitrary planar set subject only to openness | ruled (plan.md section 14, concrete Euclidean setting) |
| R, hΩ open | standing |
| R, ψ arbitrary scalar function | source |
| R, hψ membership in W¹,¹ | source |
| R, finite TD2Variation on the left of the equivalence | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| R, existential vector measure μ on the right | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| R, RepresentsTD2 Ω ψ μ for that witness | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| R, arbitrary μ in the mass assertion | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| R, RepresentsTD2 Ω ψ μ for the mass assertion | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| R, first measure μ in uniqueness | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| R, second measure ν in uniqueness | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| R, RepresentsTD2 Ω ψ μ for uniqueness | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| R, RepresentsTD2 Ω ψ ν for uniqueness | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| RepresentsTD2, finite total variation on the whole space | source |
| RepresentsTD2, zero variation on the complement of Ω | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| RepresentsTD2, arbitrary first scalar test component | source |
| RepresentsTD2, arbitrary second scalar test component | source |
| First component is a test | standing |
| Second component is a test | standing |
| Distributional action equals measurePairing | source |
| Point of integration against μ for the first coordinate | typing |
| Point of integration against μ for the second coordinate | typing |
| TD2Variation, first scalar test component | standing |
| TD2Variation, second scalar test component | standing |
| First component satisfies IsTestFn | standing |
| Second component satisfies IsTestFn | standing |
| Every point in the norm constraint | standing |
| Sum of the two squared components at most one | standing |
| Integration point in the distributional pairing | typing |
| MemW11, integrability of the function | standing |
| First weak derivative witness | standing |
| Second weak derivative witness | standing |
| First derivative integrable | standing |
| Second derivative integrable | standing |
| HasWeakGrad for this pair | standing |
| HasWeakGrad, each scalar test φ | standing |
| φ satisfies IsTestFn | standing |
| x integration-by-parts identity | standing |
| Integration point for u ∂ₓφ | typing |
| Integration point for the first weak derivative times φ | typing |
| y integration-by-parts identity | standing |
| Integration point for u ∂ᵧφ | typing |
| Integration point for the second weak derivative times φ | typing |
| IsTestFn, smooth on the plane | standing |
| IsTestFn, compact support | standing |
| IsTestFn, topological support contained in Ω | standing |

## Note against Lean

The generated block displays only E. I checked R separately in the challenge, solution and target list. E converts the nonnegative real J into ENNReal. R has three conjuncts. Existence is equivalent to finiteness. The equality of variation holds for **every** representative. The final two arbitrary measures satisfying the same predicate must be equal, even as measures on the plane. There is no implicit assumption that a measure already exists in the forward implication. The sole measure witness depends on Ω and ψ, independently of any test or lift. The chosen density need only agree a.e., while equality of measures is literal.

I compared `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:603–613` with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedEnergy.lean:94 and 34`. The signatures match verbatim. The relevant definition bodies agree with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean`. The current export records the requested targets from `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.json` as passing. `mfg.py coherence` reported no warnings, including no argument-free proposition in the statement dependencies.

## Definitions and independent proof

- **Body.** Lines 161–194 use the mixed derivative twice, subtract the yy term in the second component, and use the same positive π⁻¹ in the two energies. At 308–316 each scalar test is integrated against the vector measure and the matching coordinate selected. Their sum is precisely the dot-product action.
- **Carrier.** `Plane` at 260 is EuclideanSpace over Fin 2. This gives Euclidean variation. The underlying Borel plane has the usual topology even though its coordinate product has the sup metric. Finite Borel variation is Radon there. Restriction and extension by zero identify measures on Ω with the specified measures on the plane.
- **Representatives.** Equal a.e. stream functions give the same distribution. Density representatives agree a.e. by separate scalar tests. Zero variation on Ωᶜ is essential. For example, an extra vector atom on the boundary of the unit disk is invisible to all interior tests but fails that condition.
- **Characterization.** For V the supremum in line 183, negating fields shows that taking positive parts preserves the absolute supremum. If V is finite, scaling gives |⟨Tψ,Φ⟩| ≤ V‖Φ‖∞. Smooth interior fields are dense in C₀(Ω,ℝ²) for any open Ω, by compact approximation and mollification. The extension has norm V. Vector Riesz in finite dimension gives a measure of exactly that mass. Conversely every representing measure bounds the supremum by its mass. Density gives equality of the functionals on C₀, hence uniqueness on Ω and, by the exterior condition, on the whole plane. This proves all of R.
- **Choice and junk values.** For E the L¹ density g supplied by A gives a representing measure g dx on Ω with zero extension and mass ∫Ω ‖g‖₂. R therefore proves E after scaling. This also proves independence of `Classical.choose` in `energyA`. Its zero fallback is unreachable. The norm is integrable by the component bounds, and π is positive, so conversion to ENNReal loses nothing. The weak-gradient and density tests are globally smooth with compact `tsupport ⊆ Ω`. Testing only differentiates those functions. The L¹ bound on ψ protects the distributional integrals, and boundedness of tests against finite variation protects both vector integrals.

**Vacuity and strength.** On the unit square take b = ψ = xy. The difference is zero, Tψ has density (2,0), and both energies are 2/π. For ψ = |x| on (−1,1)² the second component is twice line measure on x = 0, of mass 4. R handles this singular case too. For ψ = √x on the unit square, the gradient is integrable but the second derivative has infinite variation. There is then no finite representing measure. These tests distinguish the two domains of applicability.

The note’s L¹ duality shorthand only requires computing a norm by bounded tests. Riesz on C₀ supplies the smooth-test step. No assertion identifies the full dual of L∞ with L¹ or extracts a weak subsequence from an L¹ bound. Class inclusion and the singular-part energy formula also have separate targets at lines 617 and 625. Both items here are readable in the usual language of distributions.
