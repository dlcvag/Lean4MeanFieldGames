# AG-Normalization-Invariance-Domains — fidelity audit

## Source premises and quantifiers

Equation (4.16) and the sentences around it in `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, lines 1035–1052, refer to Proposition 4.4 (944–982). For every bounded connected Lipschitz domain Ω in the plane fix any b in W¹,¹ with Tb in L¹. For every ψ in W¹,¹ with Tψ a finite vector Radon measure and ψ−b in W¹,¹₀, form ψ̂ = ψ−P₀ψ. Here T = (2∂ₓᵧ,∂ₓₓ−∂ᵧᵧ) distributionally and P₀ is zero off disks. On a disk of center c and radius R > 0 it is the moment against q₀ = (|·−c|²−R²)/2 divided by ∫Ω q₀², times q₀.

The difference ψ̂−b must still have zero trace, Tψ̂ must be the **same measure** as Tψ, and P₀ψ̂ must vanish. For every ψ in A the normalized function also lies in A and has the same J = ‖Tψ‖₁/π (698–710, 745–757). Off disks ψ̂ = ψ. No claim that velocities coincide appears here. The boundary flux in the dense problem enters through the fixed trace.

I also checked the authors’ 21 December revision of `main_lipschitz_final.tex` (SHA-256 `70a5d998a3a075ee0555b01636b68217e134234b85bba8393d90619044926156`). It retains the full normalization statement at 1059–1076. The relaxed counterpart is explicit for each term of Proposition 5.2 at 1255–1276, also in the registered text at 1248–1269.

Verdict: PASS

The two targets preserve the given trace class, every distributional pairing and both energies. The projection of the normalized representative is identically zero. The first target includes the off-disk equality for the original representative.

## Source against note

The cited range 1045–1052 contains the end of the display and both consequences. The definition and first two displayed assertions start earlier, at 1035–1044. The note includes them all. For the first assertion it removes the regularity of b, the finiteness of the measure and all geometric restrictions. Equality as distributions still yields equality of the entire measures whenever the source hypotheses hold. For the second it keeps only openness and membership in the respective class. The B assertion also follows from Proposition 5.2 by taking a constant sequence of any one member of B in the original setting.

The new scope is recorded in `docs/SPEC_CHANGES.md:1602–1615`. It allows one formula for both cases in the compactness argument. On arbitrary nonopen sets the first statement concerns precisely the linked test and closure predicates. There is no claim of a boundary trace theorem on an arbitrary set. The energy consequences are expressly for open sets.

## Binders and hypotheses

I stands for `CrowdCollision.normalization_invariance` and E for `CrowdCollision.normalization_energy`. Repeated predicate bodies appear once. The ruling on the closure is AG-W110-CLOSURE in `paper_registry/AshrafyanGomes2026.toml`, also explicit for open sets in the revised §2 at 396–399.

| Binder or hypothesis | Classification |
|---|---|
| I, Ω any planar set | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Prop. 4.4 and (4.16)) |
| I, ψb arbitrary datum b | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Prop. 4.4 and (4.16)) |
| I, ψ arbitrary representative | source |
| I, hψ membership in MemW11 | source |
| I, htr membership of ψ−b in MemW110 | source |
| I, p in the input trace difference | typing |
| I, p in the normalized trace difference | typing |
| I, first scalar test Φ₁ | source |
| I, second scalar test Φ₂ | source |
| I, IsTestFn Ω Φ₁ | standing |
| I, IsTestFn Ω Φ₂ | standing |
| I, p in the normalized representative tested against Φ | typing |
| I, p in the normalized input to the second projection | typing |
| I, off-disk antecedent excludes all positive disks | source |
| I, c arbitrary candidate center | source |
| I, R arbitrary candidate radius | source |
| I, positive R | source |
| I, Ω different from the candidate disk | source |
| I, p in the off-disk function equality | typing |
| E, Ω arbitrary planar set subject only to openness | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Prop. 4.4 and (4.16)) |
| E, hΩ openness | standing |
| E, ψb arbitrary datum b | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Prop. 4.4 and (4.16)) |
| E, ψ arbitrary representative | source |
| E, hypothesis of the first implication, ψ in A relative to b | source |
| E, p in the output classA member | typing |
| E, p in the normalized energyA argument | typing |
| E, hypothesis of the second implication, ψ in B relative to b | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Prop. 4.4 and (4.16)) |
| E, p in the output classB member | typing |
| E, p in the normalized energyB argument | typing |
| kernelProj disk test, center | source |
| kernelProj disk test, radius | source |
| Strict positivity of that radius | source |
| Equality of Ω with that open Euclidean disk | source |
| Pair packaging the disk parameters for classical choice | typing |
| Candidate point in the Euclidean disk description | typing |
| Point where the disk generator is evaluated | typing |
| Integration variable in the numerator of diskProj | typing |
| Integration variable in the denominator of diskProj | typing |
| Evaluation point of the output function | typing |
| classA, candidate function in the set description | typing |
| classA, W¹,¹ membership | source |
| First density witness for T | source |
| Second density witness for T | source |
| HasTD2Density for those witnesses | source |
| classA, zero-trace difference from the given lift | source |
| Evaluation point in the classA trace difference | typing |
| classB, candidate function in the set description | typing |
| classB, W¹,¹ membership | source |
| classB, finite TD2Variation | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| classB, zero-trace difference from the given lift | source |
| Evaluation point in the classB trace difference | typing |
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
| IsTestFn, smooth on the plane | standing |
| IsTestFn, compact support | standing |
| IsTestFn, topological support contained in Ω | standing |
| HasTD2Density, first component integrable | source |
| HasTD2Density, second component integrable | source |
| Every first component Φ₁ of a test field | source |
| Every second component Φ₂ of a test field | source |
| Φ₁ satisfies IsTestFn | standing |
| Φ₂ satisfies IsTestFn | standing |
| TD2Pairing equals the integral of the density dotted with the test field | source |
| Point in the density action integral | typing |
| Integration point in the distributional pairing | typing |
| energyA, pair of candidate density functions | typing |
| Existence test for a pair satisfying HasTD2Density | source |
| Integration point in the chosen density norm | typing |
| TD2Variation, first scalar test component | standing |
| TD2Variation, second scalar test component | standing |
| First component satisfies IsTestFn | standing |
| Second component satisfies IsTestFn | standing |
| Every point in the norm constraint | standing |
| Sum of the two squared components at most one | standing |

## Note against Lean

The generated note excerpt shows only I. I checked the second declaration independently. The first target universally quantifies the two scalar tests without a norm restriction. It gives the same b in the output trace condition, literal function equality to zero for the projection and literal identity in the off-disk implication. E is a conjunction of **two separate implications**. In particular the second does not require the existence of an L¹ density. It covers singular derivatives. Each conclusion has both membership at the original datum and exact energy equality. There is no existential choice of a more convenient normalization, constant, lifting or test-dependent function.

I compared `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:558–575` with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/KernelProjection.lean:222 and 239`. The signatures match verbatim. The relevant definition bodies agree with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean`. The current export records the requested targets from `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.json` as passing. `mfg.py coherence` reported no warnings, including no argument-free proposition in the statement dependencies.

## Definitions and independent proof

- **Body.** Lines 150–156, 199–201 and 290–293 use the strict Euclidean disk and q₀ from the paper. Off disks the formula gives zero for every input. Hence subtraction is the identity even on an empty set or a set with no nonzero interior tests. On a disk write a = ∫Ω ψq₀ / ∫Ω q₀². The polynomial aq₀ vanishes on the circle, has Hessian aI, and lies in W¹,¹₀. Subtracting it retains W¹,¹ and the trace difference. Its action under T is zero. The moment of ψ−aq₀ against q₀ is zero, so the second projection vanishes everywhere.
- **Carrier.** Real plane functions are tested under restricted planar volume. On open sets the signed identities of lines 115–122 are the two weak derivatives. Lines 127–131 take the closure by joint L¹ convergence of functions and derivative components. On Lipschitz domains this yields precisely zero trace. No Sobolev interpretation beyond the specified predicates is needed off the open-set setting.
- **Representatives.** A null-set change to the input on Ω does not change the moment, weak identities, density, energy or trace class. The normalized input changes by that same null-set change. Both exact function equalities are valid on the plane because the projection outputs the prescribed polynomial or zero. Uniqueness of a representing measure on Ω follows by density of smooth tests in C₀. For a finite measure this rules out loss of its singular part.
- **Characterization.** At 161–194, the factor two, the order of the pure derivatives, the Euclidean test ball and π⁻¹ are correct. Preserving **all** pairings transports the original L¹ density on A. The suprema on B coincide term by term, with negative tests available to remove positive-part truncation. Thus the original witnesses suffice for each membership and the energies agree. This proves the two extensions. It makes no claim that the zero-trace kernel is trivial on every irregular nondisk.
- **Choice and junk values.** The center and positive radius are determined by the infimum and supremum of each coordinate on the disk. Its denominator is πR⁶/12 > 0. The numerator is finite by |q₀| ≤ R²/2 and the integrability of ψ, which each class also requires. The new function has the same integrability. On A the original and transported density exist and are unique a.e. on the open set, so neither the choice nor the zero fallback of `energyA` affects the result. The density norm is integrable. B imposes finite variation. Only smooth tests are differentiated in the distributional definitions. They have compact support with `tsupport ⊆ Ω`, so their derivatives are bounded and the integrals are genuine.

**Vacuity and strength.** On the unit disk take b = 0 and ψ = q₀. The hypotheses hold in both classes and normalization removes a nonzero rotation. See `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/KernelDisk.lean:297` and `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Normalization.lean:220–236` for the trace, moment positivity and vanishing operator. Taking b = ψ = |x| instead gives a finite line measure in Tψ without an L¹ density. Thus the B implication has independent content. On the unit square the polynomial ψ = b = xy tests the off-disk clause. The theorem preserves the full distribution, going beyond equality of total masses. No duality for L∞, infinite-dimensional target assumption or weak L¹ compactness is involved.
