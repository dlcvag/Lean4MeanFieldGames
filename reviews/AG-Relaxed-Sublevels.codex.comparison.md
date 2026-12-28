# AG-Relaxed-Sublevels — fidelity audit

## Source premises and quantifiers

Corollary 5.3 of `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, lines 1310–1354, invokes both boundary and lifting assumptions (611–635, 726–740). Take any bounded simply connected Lipschitz domain Ω in the plane, compatible signed L¹ flux j of arclength integral zero and a fixed primitive. Fix any W¹,¹ lift b with that trace and integrable T b, for T = (2∂ₓᵧ,∂ₓₓ−∂ᵧᵧ) in distributions. B consists of all W¹,¹ functions with this trace and Tψ a finite vector Radon measure. Its energy is |Tψ|(Ω)/π (1102–1145). P₀ is the moment projection of lines 948–960 on disks, zero elsewhere.

For **each finite real M ≥ 0**, including zero, take all ψ in B of energy at most M. Its P₀ = 0 subset is compact for strong W¹,¹ convergence. Every sequence there must have a subsequence converging to a member of that same subset. Off disks the two sets coincide. On a disk every **nonempty full** sublevel is unbounded in W¹,¹, i.e. for every bound there is a member exceeding it. Lines 1325–1326 and 1341–1353 use W¹,¹. The registry describes the December revision as asserting unboundedness already in L¹.

I also checked the authors’ 21 December revision of `main_lipschitz_final.tex` (SHA-256 `70a5d998a3a075ee0555b01636b68217e134234b85bba8393d90619044926156`). Corollary 5.3 at 1305–1349 retains A2–A3 and strong W¹,¹ compactness. Lines 1320–1321 and 1341–1344 now use L¹ for the disk conclusion and its estimate.

Verdict: PASS

The limit remains in the same normalized sublevel, the off-disk equality follows directly from the projection definition, and the disk branch proves strict exceedance of every real bound inside the full sublevel. The finite-level guard is present.

## Source against note

The note cites the correct November passage. Its Fidelity discussion of a strengthened norm conclusion describes that version. The L¹ assertion matches the revised text exactly. Strong W¹,¹ compactness is equivalent to sequential compactness in the norm metric on a.e. classes. The note’s last sentence about equality off disks follows from P₀ = 0 there, independently of any sequence.

A2 still includes simple connectivity, even though Proposition 4.4 only needs connectedness. AG-Dense-Assumptions retains both. It records the boundary data through b as specified in `docs/SPEC_CHANGES.md:771–783` and `examples/AshrafyanGomes2026/CONVENTIONS.md`. Every A2–A3 datum gives this bundle. The hypothesis b ∈ A(b) imposes just W¹,¹ and an integrable T-density, since b−b is approximated by zero. The compactness and disk arguments below use only a fixed trace class and this regularity. Neither needs to recover j from b or assume existence of minimizers.

## Binders and hypotheses

The six fields in lines 279–285 are expanded individually. The table expands each repeated predicate once for all occurrences, including the lift, sequence, limit and disk witnesses. The trace ruling is recorded in `paper_registry/AshrafyanGomes2026.toml`, AG-W110-CLOSURE, and in the revised §2 at 396–399.

| Binder or hypothesis | Classification |
|---|---|
| Ω, planar domain | source |
| ψb, fixed representative of the lifting b as boundary datum | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| hA, DenseAssumptions Ω ψb | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| hA.isOpen, openness of the domain | standing |
| hA.bounded, boundedness | source |
| hA.connected, nonempty connected domain | standing |
| hA.simplyConnected, simple connectivity | source |
| hA.lipschitz, Lipschitz boundary | source |
| hA.lifting, ψb belongs to classA Ω ψb | ruled (docs/SPEC_CHANGES.md, 10 December 2026, §5) |
| M, nonnegative energy level in ENNReal | source |
| hM, M < ⊤ | ruled (docs/SPEC_CHANGES.md, 11 December 2026, finite level in Corollary 5.3) |
| ψs, arbitrary sequence of real plane functions | source |
| Each natural index n of the input sequence | source |
| ψs n in classB Ω ψb | source |
| energyB Ω (ψs n) ≤ M | source |
| kernelProj Ω (ψs n) = 0 | source |
| φ, existential subsequence map from ℕ to ℕ | source |
| StrictMono φ | standing |
| ψ, existential limit | source |
| ψ in classB Ω ψb | source |
| energyB Ω ψ ≤ M | source |
| kernelProj Ω ψ = 0 | source |
| TendstoW11 of the selected subsequence to ψ | source |
| n in the composition of ψs with φ | typing |
| Disk antecedent, existence of a positive-radius open disk equal to Ω | source |
| c, witness center | source |
| R, witness radius | source |
| Strict positivity of R | source |
| Ω = euclDisk c R | source |
| ψ, arbitrary starting member in the disk branch | source |
| ψ in classB Ω ψb in that branch | source |
| energyB Ω ψ ≤ M in that branch | source |
| C, arbitrary real threshold | source |
| χ, existential large member | source |
| χ in classB Ω ψb | source |
| energyB Ω χ ≤ M | source |
| Strict exceedance of C by the integral of the absolute value of χ | source |
| p in that integral | typing |
| TendstoW11, first sequence of derivative representatives g₁ | standing |
| Second sequence of derivative representatives g₂ | standing |
| First limit derivative h₁ | standing |
| Second limit derivative h₂ | standing |
| Limit function integrable | standing |
| h₁ integrable | standing |
| h₂ integrable | standing |
| HasWeakGrad for the limit and h₁,h₂ | standing |
| Each selected index in the derivative conditions | standing |
| Selected function integrable | standing |
| Selected first derivative integrable | standing |
| Selected second derivative integrable | standing |
| HasWeakGrad for the selected function and its two derivatives | standing |
| Index in the convergence expression | typing |
| Integration point of the error sum | typing |
| Integral of absolute function error plus both absolute derivative errors tends to zero | standing |
| Boundary chart, arbitrary point x | standing |
| x belongs to the frontier | standing |
| Local affine Euclidean isometry e | standing |
| Graph function on the real line | standing |
| Nonnegative Lipschitz constant L | standing |
| Chart radius r | standing |
| LipschitzWith L for the graph function | standing |
| Strict positivity of r | standing |
| Equality with the strict epigraph inside the transformed ball | standing |
| Plane coordinate y in the epigraph description | typing |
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
| TD2Variation, first scalar test component | standing |
| TD2Variation, second scalar test component | standing |
| First component satisfies IsTestFn | standing |
| Second component satisfies IsTestFn | standing |
| Every point in the norm constraint | standing |
| Sum of the two squared components at most one | standing |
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

## Note against Lean

`CrowdCollision.relaxed_sublevels` first quantifies over all sequences with the three required properties at **each** n. It produces a strictly increasing index map and a limit with all three properties at the very same b and M. The convergence refers to the selected original functions. A constant reindexing, convergence of scalar energies alone, or a limit outside the sublevel cannot satisfy it. The sequence map and limit may depend on the data, level and sequence. The gradient witnesses serve those representatives.

The second conjunct has the disk test followed by an arbitrary ψ in the full sublevel, then ∀ C ∈ ℝ and ∃ χ in that same sublevel. This is equivalent to unboundedness when nonempty. The witness may depend on Ω, b, M, ψ and C. There is deliberately no P₀χ = 0 requirement. The projection at 290–293 is literally the zero function when the disk test fails, so the omitted standalone set equality follows by unfolding. This accounts for every clause of the corollary.

I compared `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:666–673` with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedSublevels.lean:43`. The signatures match verbatim. The relevant definition bodies agree with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean`. The current export records the requested target from `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.json` as passing. `mfg.py coherence` reported no warnings, including no argument-free proposition in the statement dependencies.

## Independent proof and endpoint tests

For finite M the mass bound is πM. The normalized estimate of Proposition 4.4 controls the W¹,¹ norms uniformly since P₀ψₙ = 0. Its constant depends on Ω and b, and the resulting bound may also use M. Equation (4.12) then bounds D⊥ψₙ in BD. The **compact BD embedding** on bounded Lipschitz domains yields a strongly L¹-convergent subsequence of the gradients after undoing the rotation. Poincaré applied to differences in W¹,¹₀ makes the functions Cauchy in L¹. Completeness gives a W¹,¹ limit. Closedness of W¹,¹₀ preserves the trace and continuity of the moment preserves normalization. For each fixed test the pairing passes to the limit by L¹ convergence, hence its supremum stays ≤ πM. This gives membership, the same energy bound and compactness. The argument works with b alone.

For a disk and a given member ψ, put A₀ = ∫Ω |q₀| = πR⁴/4 > 0. Take t = (|C| + ‖ψ‖₁ + 1)/A₀ and χ = ψ+tq₀. Zero trace and Tq₀ = 0 give membership at the same energy, and ‖χ‖₁ ≥ tA₀−‖ψ‖₁ = |C|+1 > C. There is no assumption of a positive energy or a positive threshold.

The endpoint M = 0 exercises both conclusions. For b = 0 on the unit disk, the constant zero sequence is normalized, while every tq₀ belongs to the full zero sublevel. `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/DiskSaddleMin.lean:95–108` constructs `DiskMin.denseAssumptions_disk` for κxy, including κ = 0. This exercises all six fields. The open unit square with zero lift gives a nondisk example. If a level is empty, compactness is automatic and the second clause makes no existence claim. If M = ⊤ were admitted, multiples of a nonzero smooth interior bump in the unit square would all be normalized with finite individual energies and unbounded L¹ norms. The current hM excludes precisely that defect, as recorded in `docs/SPEC_CHANGES.md:807–815`.

## Definition checks

- **Body.** Lines 111–131 give weak derivatives and the joint closure of functions and gradients. Lines 161–194 impose the correct distributional combination, density for the lift, finite variation for B, and π⁻¹ times that variation for the energy. The unit test bound is Euclidean. Sign reversal of tests makes the positive-part conversion harmless.
- **Carrier.** The domain predicate at 269–273 uses rigid motions and genuine Euclidean balls. A local Lipschitz graph extends to the real line. The plane’s equivalent product norm does not affect topology, boundedness or simple connectivity. The convergence predicate at 297–304 sums the componentwise L¹ errors. For vectors v in the plane, ‖v‖₂ ≤ |v₁|+|v₂| ≤ √2‖v‖₂. This gives exactly the strong topology at exponent one.
- **Representatives.** On the open domain, weak gradients agree a.e. by the two distributional identities. Changing any representative on a null set leaves membership, energies, convergence and projection unchanged. Pointwise P₀ψ = 0 is equivalent to its a.e. version since the output is zero or a multiple of q₀, nonzero throughout the disk for nonzero coefficient.
- **Characterization.** Smooth tests have compact support with `tsupport ⊆ Ω`. Passing to the limit in their integration-by-parts identities identifies the closure derivatives. On a Lipschitz domain this is exactly the trace kernel. Density in C₀ and finite-dimensional vector Riesz identify the finite supremum with the variation of the representing measure, as in `representsTD2_iff`. This includes singular measures. No identification of the dual of L∞ with L¹ or extraction from mere L¹ boundedness is used.
- **Choice and junk values.** The coordinate projections of a disk are intervals whose endpoints determine its center and positive radius. The denominator ∫Ω q₀² = πR⁶/12 is positive and the generator is bounded. All functions entering the projection, convergence integrals and final norm have explicit integrability. Smooth test derivatives are bounded and compactly supported, and no classical derivative of a Sobolev representative is required. The real factor π⁻¹ is finite and positive. The density-choice energy `energyA` is absent even in the lifting condition. No fallback value can yield the compactness or unboundedness assertion.
