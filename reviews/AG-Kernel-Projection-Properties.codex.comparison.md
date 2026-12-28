# AG-Kernel-Projection-Properties — fidelity audit

## Source premises and quantifiers

Proposition 4.4, first assertion, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, lines 944–963 and 984–988, explicitly takes **any bounded connected Lipschitz domain** in the plane. This overrides simple connectivity in §2. Lines 835–860 define K₀ as the zero-trace W¹,¹ kernel of T = (2∂ₓᵧ,∂ₓₓ−∂ᵧᵧ) in distributions and give its geometry. A disk has arbitrary center c and positive radius R, with q₀(z) = (|z−c|²−R²)/2.

For all u in W¹,¹ set P₀u = q₀ ∫Ω u q₀ / ∫Ω q₀² on a disk and zero otherwise. This single map must be real-linear, continuous, take values in K₀ and fix every element of K₀. Thus its bound can be chosen for the domain before u is chosen. Neither zero boundary data nor finiteness of |Tu| is required of the input. The two coercive estimates that follow have different premises and are separate claims.

I also checked the authors’ 21 December revision of `main_lipschitz_final.tex` (SHA-256 `70a5d998a3a075ee0555b01636b68217e134234b85bba8393d90619044926156`). Lines 844–869 and 972–990 retain the kernel, hypotheses, formula and projection claim.

Verdict: PASS

The four conclusions together give a continuous linear projection onto the full zero-trace kernel. The unrestricted range assertion uses the total function defined in AG-Kernel-Projection. The operator bound and linearity are confined to integrable inputs, where the defining moment exists.

## Source against note

The cited sentence begins at line 961. The note retains the explicit connected Lipschitz setting of Proposition 4.4. It does not import the simple-connectivity or flux assumptions from the variational problem. The first and fourth items extend the input class to L¹. With the norm ‖u‖₁ + ‖Du‖₁, this bound immediately implies the required W¹,¹ continuity. The second item records a property of the formula even outside the linear operator’s domain. The third is equality a.e. on Ω, precisely the equality in the Sobolev space. The note identifies which part of the proposition it covers and refers the two estimates to AG-Coercivity.

## Binders and hypotheses

Numbers refer to the four items. The chart and kernel predicates are expanded below. The closure ruling is recorded in `paper_registry/AshrafyanGomes2026.toml`, AG-W110-CLOSURE, and in the revised §2 at 396–399.

| Binder or hypothesis | Classification |
|---|---|
| Ω, subset of the real plane | source |
| hΩ, openness of a domain | standing |
| hb, boundedness | source |
| hc, connectedness including nonemptiness | source |
| hL, HasLipschitzBoundary Ω | source |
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
| 1, u arbitrary input | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Prop. 4.4 and (4.16)) |
| 1, v arbitrary input | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Prop. 4.4 and (4.16)) |
| 1, integrability of u | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Prop. 4.4 and (4.16)) |
| 1, integrability of v | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Prop. 4.4 and (4.16)) |
| 1, a arbitrary real scalar | source |
| 1, b arbitrary real scalar | source |
| 1, p in the input linear combination | typing |
| 1, p in the linear combination of output functions | typing |
| 2, every plane function u, with no integrability assumption | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Prop. 4.4 and (4.16)) |
| 3, q arbitrary scalar function | source |
| 3, q belongs to zeroTraceKernel Ω | source |
| 3, a.e. equality uses volume restricted to Ω | standing |
| 4, existence of a single operator bound C | source |
| 4, C strictly positive | source |
| 4, u arbitrary input | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Prop. 4.4 and (4.16)) |
| 4, integrability of u | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Prop. 4.4 and (4.16)) |
| 4, first output gradient component g₁ | standing |
| 4, second output gradient component g₂ | standing |
| 4, integrability of g₁ | standing |
| 4, integrability of g₂ | standing |
| 4, HasWeakGrad Ω (P₀u) g₁ g₂ | standing |
| 4, p in the output norm integral | typing |
| 4, p in the input norm integral | typing |
| zeroTraceKernel, candidate function in the set description | typing |
| zeroTraceKernel, MemW110 of the candidate | source |
| zeroTraceKernel, TD2VanishesOn for the candidate | source |
| TD2VanishesOn, arbitrary scalar φ | source |
| IsTestFn Ω φ | standing |
| Mixed derivative pairing vanishes | source |
| Integration point in the mixed derivative test | typing |
| Integration point in the pure derivative test | typing |
| Difference of pure derivative pairings vanishes | source |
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

`CrowdCollision.kernelProj_isProjection` has the four conjunctions in this order. The first is pointwise as a function equality on the entire plane. In the third, `=ᵐ[volume.restrict Ω]` allows both null-set changes and arbitrary values outside Ω. Applying it to the second gives idempotence in the quotient and shows the image is all of K₀. In the fourth, ∃ C > 0 precedes **every** u and gradient. No C may be adjusted after observing the input. The output has an integrable gradient independently of the conditional bound, as verified below. The constant here belongs to the projection estimate, distinct from the coercivity constants later in the proposition.

I compared `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean:519–528` with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/KernelProjection.lean:204`. The signatures match verbatim. The relevant definition bodies agree with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean`. The current export records the requested target from `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.json` as passing. `mfg.py coherence` reported no warnings, including no argument-free proposition in the statement dependencies.

## Definitions and independent proof

- **Body.** Lines 145–156, 196–201 and 287–293 give the zero-trace distributional kernel, the Euclidean disk and the correct normalized moment, with zero off disks. Omitting the nonzero factor two in the *vanishing* mixed test at 135–137 leaves exactly the same kernel.
- **Carrier.** `HasLipschitzBoundary` at 269–273 uses rigid motions and balls in Euclidean coordinates, with a strict one-sided graph at each frontier point. A local Lipschitz graph extends to a real-line Lipschitz function, so the global type of the graph adds no geometric restriction. The coordinate product and Euclidean plane have the same topology and bounded sets.
- **Representatives.** A change on a null set in Ω or outside Ω leaves every moment unchanged. The output is a specified polynomial or zero on the whole plane. K₀ membership and weak identities depend only on a.e. values inside. The integrable weak gradients are unique a.e. because Ω is open.
- **Characterization.** At 111–137 the smooth tests have compact support and `tsupport ⊆ Ω`. Weak gradients have both signed identities. In the closure, passing to the limit in integration by parts gives the weak derivatives, and the sum of absolute component errors gives an equivalent gradient norm. This is the trace kernel on Lipschitz domains. By Proposition 4.2, off disks K₀ is zero in the quotient. On disks q₀ has zero trace and scalar Hessian, and all kernel members equal tq₀ a.e. The moment of tq₀ divided by ∫Ω q₀² is t, so the formula fixes them all.
- **Choice and denominators.** A positive disk determines its center and radius by its two coordinate projections. `Classical.choose` cannot change them. On the disk, N = ∫Ω q₀² = πR⁶/12 > 0, |q₀| ≤ R²/2 and |Dq₀| ≤ R. In particular u q₀ is integrable for every u in L¹. The moment is then genuinely linear. Every output is a scalar multiple of a smooth polynomial on a bounded disk or zero, with an integrable gradient. Thus one may take C = 1 + (R²/2)‖q₀‖W¹,¹/N on a disk and C = 1 elsewhere. This proves the claimed extension with dependence on Ω alone.

**Test of the unrestricted quantifier.** On the unit disk take u(z) = ‖z‖⁻² away from zero and set u(0) = 0. The product u q₀ fails to be integrable near zero. The linked definition `vault/Papers/AshrafyanGomes2026/AG-Kernel-Projection.md`, Statement, explicitly sets that numerator to zero, so the output is zero. Item 2 holds for **any** real coefficient multiplying q₀. Its truth does not depend on selecting zero. One cannot extend item 1 to this domain of arbitrary functions. Both u and q₀−u would project to zero while their sum projects to q₀. The actual conjunction keeps the integrability guards on linearity and boundedness. No source claim uses a fallback integral.

**Vacuity and scope.** The unit disk satisfies the hypotheses by `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/DiskSaddleMin.lean:50,95–108`. Taking u = q₀ exercises a nonzero fixed point. The open unit square exercises the zero operator, with boundary charts proved in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/SquareMin.lean:362`. Derivatives in the test identities are of smooth functions, all products there are integrable, and the controlling vector norm is Euclidean. No assertion about the dual of L∞ or compactness of L¹ balls enters. The four familiar operator properties make the content and the two different input ranges explicit.
