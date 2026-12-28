# AG-Disk-Coercivity-Failure — fidelity audit

## Source premises and quantifiers

Example 4.3, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, lines 926–942, uses the generator in Proposition 4.2 (844–860). Take **any** open Euclidean disk in the plane, with arbitrary center c and R > 0. Put q₀(z) = (|z−c|²−R²)/2. The domain meets the bounded, simply connected Lipschitz convention of §2. In the dense regime the density is one. For any compatible integrable signed flux of integral zero, fix its boundary primitive up to the chosen constant and any lift b of that trace in W¹,¹ with distributional Tb = (2bₓᵧ,bₓₓ−bᵧᵧ) in L¹ (611–635, 698–710, 726–755). Admissibility uses the **same** b throughout.

For every natural n, b+nq₀ must have this trace, belong to the unrelaxed class and have energy J[b], where J is the L¹ norm of the Euclidean vector density divided by π. As n tends to infinity its W¹,¹ norm tends to infinity. The registered November text uses W¹,¹ at line 937. The registry reports L¹ for this assertion in the December revision. The latter implies the former.

I also checked the authors’ 21 December revision of `main_lipschitz_final.tex` (SHA-256 `70a5d998a3a075ee0555b01636b68217e134234b85bba8393d90619044926156`). Example 4.3 there (935–951) has the same premises and explicitly gives L¹ divergence at line 946.

Verdict: PASS

The theorem gives the entire sequence, fixed trace, exact energy and divergence for every admissible lift. The conclusion agrees with the revision and implies the November conclusion.

## Source against note

The title and link to AG-Euclidean-Disk supply the positive-radius convention of §2 (387–389). The note uses the same translated disk and the same factor 1/2 in q₀. Its Fidelity paragraph about a stronger norm conclusion describes the cited November text. It would be inaccurate to describe this as a strengthening of the December display.

AG-Class-A uses b itself as the boundary datum. Every lift in A3 has the two properties imposed here. The argument uses only those properties, since the trace is fixed by subtracting b. It never has to construct the flux or its primitive. The treatment of the boundary data is recorded in `examples/AshrafyanGomes2026/CONVENTIONS.md` and `docs/SPEC_CHANGES.md:771–783`.

## Binders and hypotheses

Repeated definitions are expanded once. Write D for the disk and T for TD². The closure ruling is recorded in `paper_registry/AshrafyanGomes2026.toml`, finding AG-W110-CLOSURE, and is explicit in the revision at 396–399.

| Binder or hypothesis | Classification |
|---|---|
| c, arbitrary center in the plane | source |
| R, real radius | source |
| hR, R > 0 | source |
| ψb, arbitrary lifting b represented on the plane | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| hψb, MemW11 D b | source |
| hTD, existence of an L¹ density of Tb | source |
| hTD, first density component g₁ | source |
| hTD, second density component g₂ | source |
| hTD, HasTD2Density D b g₁ g₂ | source |
| n in the universal membership and energy clause | source |
| p in the definition of the nth class member | typing |
| p in the nth energy argument | typing |
| n in the sequence whose limit is taken | source |
| p in the real absolute-value integral | typing |
| Point tested for membership of D | typing |
| Evaluation point of q₀ | typing |
| classA, candidate function in the set description | typing |
| classA, W¹,¹ membership | source |
| First density witness for T | source |
| Second density witness for T | source |
| HasTD2Density for those witnesses | source |
| classA, zero-trace difference from the given lift | source |
| Evaluation point in the classA trace difference | typing |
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
| HasTD2Density, first component integrable | source |
| HasTD2Density, second component integrable | source |
| Every first component Φ₁ of a test field | source |
| Every second component Φ₂ of a test field | source |
| Φ₁ satisfies IsTestFn | standing |
| Φ₂ satisfies IsTestFn | standing |
| TD2Pairing equals the integral of the density dotted with the test field | source |
| Point in the density action integral | typing |
| Integration point in the distributional pairing | typing |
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
| energyA, pair of candidate density functions | typing |
| Existence test for a pair satisfying HasTD2Density | source |
| Integration point in the chosen density norm | typing |

## Note against Lean

`CrowdCollision.disk_coercivity_failure` binds b before n. The existential pair in hTD describes the two components of Tb, distinct from the first derivatives in MemW11. The conjunct under ∀ n gives both membership relative to **b** and equality to the energy of **b**, including n = 0. The final `Filter.Tendsto` goes from the natural-number atTop to real atTop. This requires eventual exceedance of every threshold along the full sequence. Mere unboundedness or growth of a selected subsequence would be weaker.

I compared `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:491–497` with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Normalization.lean:298`. The signatures match verbatim. The relevant definition bodies agree with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean`. The current export records the requested target from `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.json` as passing. `mfg.py coherence` reported no warnings, including no argument-free proposition in the statement dependencies.

## Definitions and independent checks

- **Body.** The disk inequality at lines 150–156 uses squared Euclidean distance, avoiding the product metric’s square. The Hessian of q₀ is the identity, so its mixed derivative and the difference of its pure second derivatives vanish. Its boundary value is zero. Lines 161–180 test the correct operator and use π⁻¹ times the integral of the Euclidean length of its density.
- **Carrier.** Real representatives on the plane are restricted by planar volume on D. Both components belong to L¹. The norm is bounded by the sum of their absolute values. All energy integrals are finite real integrals.
- **Representatives.** The weak identities, closure and integrals depend only on a.e. values in D. Two densities with identical pairings agree a.e. by testing one component at a time.
- **Characterization.** At lines 111–131 the smooth tests have compact support with `tsupport ⊆ D`. The two signed weak identities give W¹,¹. Passing to the limit in them identifies the derivative limits in MemW110. The component sum gives the same topology as Euclidean length. On this Lipschitz disk the closure is the trace kernel. No full integrable Hessian is imposed.
- **Choice and junk values.** The density of b also represents T(b+nq₀), by linearity against tests. Thus both `energyA` calls take their density branch. The choice cannot change the integral. The derivatives computed using `fderiv` in the pairings are of smooth tests, whose derivatives are bounded and compactly supported. The only divisors are 2 and π, both positive.

**Witnesses and proof check.** The trace difference nq₀ is in W¹,¹₀ by the boundary value above, so the common density proves both assertions for each n. Polar integration gives ∫D |q₀| = πR⁴/4 > 0. Thus ‖b+nq₀‖₁ ≥ nπR⁴/4 − ‖b‖₁. The threshold index may depend on the bound, disk and b. No free constant or choice of sequence is left. For R = 0 this argument would fail on the empty disk, which hR excludes.

The centered unit disk with b = xy has density (2,0), J = 2 and a genuinely growing sequence. `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/DiskSaddleMin.lean:95–108` supplies the lifting through `DiskMin.denseAssumptions_disk` with κ = 1. The zero lift also works. The argument uses finite-dimensional Euclidean length and the triangle inequality. It invokes neither a dual identification for L∞ nor weak compactness of bounded L¹ sets. The statement reads directly as failure of coercivity at fixed trace.
