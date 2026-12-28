# AG-Coercivity · Proposition 4.4

## Premises and quantifiers from the source

I used `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`
(the copy matching the registry SHA-256, beginning `c493b0e2`).

Lines 394–404, 698–703, 835–860 and 944–982 fix any bounded connected Lipschitz
planar domain Ω, explicitly allowing mere connectedness. TD²u = (2uₓᵧ, uₓₓ−uᵧᵧ)
is distributional. K₀ is its kernel in the zero-trace space W¹,¹₀.
For **every** W¹,¹ input u the map P₀ is zero off disks, and on B_R(c), R > 0,
it is q₀ times (∫Ω u q₀)/(∫Ω q₀²), q₀(z) = (‖z−c‖²−R²)/2.
It must be a continuous linear projection onto K₀.

There must exist C₀(Ω) > 0 such that every zero-trace u ∈ W¹,¹ with TD²u
a finite ℝ²-valued Radon measure satisfies ‖u−P₀u‖_{W¹,¹} ≤ C₀ |TD²u|(Ω).
For each fixed b ∈ W¹,¹ with TD²b an L¹ field there must exist C(Ω,b) > 0
such that for every ψ ∈ W¹,¹ with ψ−b ∈ W¹,¹₀ and TD²ψ a finite vector
measure, ‖ψ−P₀ψ‖_{W¹,¹} ≤ C(1+|TD²ψ|(Ω)). The bars mean total variation,
including singular mass. Neither constant may depend on the tested function
or its measure. The flux and primitive of lines 611–635 do not enter these
quantifiers. The second assertion takes any such lifting.

## Binder check

The first table follows the target in order. The second expands its project
predicates. The same expansion applies at each occurrence. The two constants
named C in Lean have separate scopes.

| Binder or hypothesis | Classification |
|---|---|
| Ω, a planar set | source |
| hΩ, open as a domain | standing |
| hb, bounded | source |
| hc, connected and nonempty | source |
| hL, HasLipschitzBoundary Ω | source |
| Linearity — every real function u | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Proposition 4.4) |
| Linearity — every real function v | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Proposition 4.4) |
| IntegrableOn u Ω | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Proposition 4.4) |
| IntegrableOn v Ω | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Proposition 4.4) |
| Every real coefficient a | source |
| Every real coefficient b | source |
| p in the pointwise linear combination of inputs | typing |
| p in the pointwise linear combination of outputs | typing |
| Range — every real function u, even outside L¹ | ruled (plan.md section 14) |
| Identity — every q | source |
| q ∈ zeroTraceKernel Ω | source |
| Identity — a.e. point on Ω | standing |
| Projection bound — some real C for Ω | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Proposition 4.4) |
| Projection bound — 0 < C | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Proposition 4.4) |
| Projection bound — every u | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Proposition 4.4) |
| Projection bound — IntegrableOn u Ω | ruled (docs/SPEC_CHANGES.md, 20 December 2026, Proposition 4.4) |
| Projection bound — every g₁ | standing |
| Projection bound — every g₂ | standing |
| Projection bound — IntegrableOn g₁ Ω | standing |
| Projection bound — IntegrableOn g₂ Ω | standing |
| Projection bound — HasWeakGrad Ω (P₀u) g₁ g₂ | standing |
| Projection bound — p integrated over Ω in the Sobolev norm | standing |
| p integrated over Ω in the L¹ norm of u | standing |
| Zero trace — some real C₀ for Ω | source |
| 0 < C₀ | source |
| Zero trace — every u | source |
| MemW110 Ω u | source |
| TD2Variation Ω u < ⊤ | source |
| p in the pointwise difference u−P₀u | typing |
| Zero trace — every g₁ | standing |
| Zero trace — every g₂ | standing |
| Zero trace — IntegrableOn g₁ Ω | standing |
| Zero trace — IntegrableOn g₂ Ω | standing |
| Zero trace — HasWeakGrad Ω (u−P₀u) g₁ g₂ | standing |
| Zero trace — p integrated over Ω in the Sobolev norm | standing |
| Prescribed trace — every fixed lifting ψb | source |
| MemW11 Ω ψb | source |
| Existence of an L¹ density of TD²ψb | source |
| Density witness g₁ | source |
| Density witness g₂ | source |
| HasTD2Density Ω ψb g₁ g₂ | source |
| Prescribed trace — some real C for Ω and ψb | source |
| Prescribed trace — 0 < C | source |
| Prescribed trace — every ψ | source |
| MemW11 Ω ψ | source |
| TD2Variation Ω ψ < ⊤ | source |
| MemW110 Ω (ψ−ψb) | source |
| p in the pointwise trace difference ψ−ψb | typing |
| p in the pointwise difference ψ−P₀ψ | typing |
| Prescribed trace — every g₁ | standing |
| Prescribed trace — every g₂ | standing |
| Prescribed trace — IntegrableOn g₁ Ω | standing |
| Prescribed trace — IntegrableOn g₂ Ω | standing |
| Prescribed trace — HasWeakGrad Ω (ψ−P₀ψ) g₁ g₂ | standing |
| Prescribed trace — p integrated over Ω in the Sobolev norm | standing |

### Domain, projection, Sobolev spaces and distributional tests

| Binder or hypothesis | Classification |
|---|---|
| HasLipschitzBoundary — every x | standing |
| x ∈ frontier Ω | standing |
| Some rigid motion e of the Euclidean plane | standing |
| Some real graph function φ of one variable | standing |
| Some nonnegative Lipschitz bound L | standing |
| Some chart radius r | standing |
| LipschitzWith L φ | standing |
| 0 < r | standing |
| Equality with the strict epigraph inside the transformed ball | standing |
| kernelProj — existence of a pair of planar centre and radius | source |
| Positive radius of that pair | source |
| Ω equal to its open Euclidean disk | source |
| diskProj — x in the numerator integral over the disk | source |
| diskProj — x in the denominator integral over the disk | source |
| zeroTraceKernel — MemW110 Ω q | source |
| zeroTraceKernel — TD2VanishesOn Ω q | source |
| TD2VanishesOn — every scalar φ | source |
| IsTestFn Ω φ in the two kernel tests | source |
| Pairing of q with ∂xy φ is zero | source |
| Pairing of q with (∂xx − ∂yy)φ is zero | source |
| MemW11 — input integrable on Ω | standing |
| MemW11 — some first gradient component | standing |
| MemW11 — some second gradient component | standing |
| MemW11 — integrability of the first component | standing |
| MemW11 — integrability of the second component | standing |
| MemW11 — HasWeakGrad for this pair | standing |
| MemW110 — integrability of the input on Ω | standing |
| MemW110 — some first gradient component | standing |
| MemW110 — some second gradient component | standing |
| Integrability of the first component | standing |
| Integrability of the second component | standing |
| A sequence φ of smooth compactly supported approximants | ruled (owner decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| Every natural index n | ruled (owner decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| IsTestFn Ω (φ n) | ruled (owner decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| Convergence of the sum of the three L¹ errors to zero | ruled (owner decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| HasWeakGrad — every scalar test φ | standing |
| HasWeakGrad — IsTestFn Ω φ | standing |
| First weak integration-by-parts identity | standing |
| Second weak integration-by-parts identity | standing |
| HasTD2Density — integrability of the first density component | source |
| HasTD2Density — integrability of the second density component | source |
| HasTD2Density — every Φ₁ | source |
| HasTD2Density — every Φ₂ | source |
| HasTD2Density — IsTestFn Ω Φ₁ | source |
| HasTD2Density — IsTestFn Ω Φ₂ | source |
| Equality of TD2Pairing with the density pairing | source |
| TD2Variation — every Φ₁ | standing |
| TD2Variation — every Φ₂ | standing |
| TD2Variation — IsTestFn Ω Φ₁ | standing |
| TD2Variation — IsTestFn Ω Φ₂ | standing |
| TD2Variation — every point p in the field bound | standing |
| TD2Variation — Φ₁(p)² + Φ₂(p)² ≤ 1 | standing |
| IsTestFn — smoothness on the plane | standing |
| IsTestFn — compact support | standing |
| IsTestFn — tsupport contained in Ω | standing |

## Source, note and Lean

`prop:dense_coercivity` at 944–982 and the revised text at 972–1010 give
the projection, the homogeneous estimate and the fixed-lifting estimate.
The note gives all three. No simple connectivity, smooth boundary, bound
on the full Hessian or prescribed flux beyond the stated lifting has entered.
The note's display of the norm in item 2 uses the gradient of the difference,
as required, and item 3 keeps the additive 1 inside the factor multiplied by C.

I compared `CrowdCollision.dense_coercivity` at
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:418–439`
and `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean:91–113`.
The signatures are identical. The proof joins `KernelProjection.lean:204`
and `Coercivity.lean:261` in the solution directory. This includes the
projection assertion in the headline theorem itself, as recorded at
`docs/SPEC_CHANGES.md:1602–1614,1688–1703`. The hypotheses use ordinary
predicates. In particular `DenseAssumptions` is absent.

## Projection, choices and range

**Body and carrier.** Challenge lines 143–149, 192–194 and 249–252 match
the solution's `Spec/Definitions.lean`. The choice in `kernelProj` is a
positive-radius Euclidean disk representation of Ω, with zero returned
exactly by the off-disk branch when there is no such representation.
Each coordinate projection of the disk is an open interval with midpoint
the corresponding centre coordinate and length 2R. Thus `Classical.choose`
cannot change the centre or radius. For R > 0 the denominator is
∫₀ᴿ (R²−r²)² 2πr dr / 4 = πR⁶/12 > 0, also positive by
`Normalization.lean:220`. There is no division-by-zero case.

**Characterization and representatives.** On L¹ the numerator exists
because q₀ is bounded. It ignores null sets and values off Ω. Linearity
holds pointwise even for the output polynomials on the whole plane.
On a disk, every output is a multiple of q₀, and the coefficient of tq₀
is t. Off disks the kernel is zero. Hence the range and a.e. identity
give surjectivity and idempotence on Sobolev classes. The bound
‖P₀u‖_{W¹,¹} ≤ ‖q₀‖∞ ‖q₀‖_{W¹,¹} ‖u‖₁ / ∫Ω q₀²
proves the stronger L¹ continuity on a disk. Off disks any positive
constant works. This supplies continuity in the paper's W¹,¹ norm.

**Unrestricted range clause.** The extra universal input to the range
assertion is genuine. For example, on the open unit disk take
u(z) = ‖z‖⁻² away from zero and set u(0) = 0. Then u q₀ is nonintegrable
near zero. The linked definition `vault/Papers/AshrafyanGomes2026/AG-Kernel-Projection.md`
explicitly sets such a numerator to zero via the integral convention.
The range assertion holds for **any** real coefficient, by the disk
classification, as seen directly in `KernelProjection.lean:40–47`. Thus its
truth is independent of that fallback. It asserts neither linearity nor
a norm estimate on arbitrary inputs. Every input to the source projection,
its identity on K₀, and both coercivity inequalities is integrable.

## Domain, norms and measures

- **Domain.** `HasLipschitzBoundary` at challenge lines 219–232 transports
  to Euclidean two-space and uses a rigid motion and a local strict epigraph
  at every boundary point. The graph function being defined on the whole
  line causes no loss. Shrink the chart and extend a Lipschitz function on
  a smaller closed interval constantly past its ends. There is no global
  chart or uniform radius assumption.
- **Weak derivatives.** Lines 104–130 and 138–139 test against smooth
  functions with both compact support and `tsupport φ ⊆ Ω`. The two
  first-derivative identities have the minus signs. The kernel tests have
  positive second-derivative signs, with 2 cancelled in the vanishing mixed
  term. `MemW11` supplies the integrable input and weak gradient.
  `MemW110` uses compact approximants as in the 29 November decision and
  revised lines 396–399. Passing to the limit against tests proves the
  limiting pair is a weak gradient. The componentwise error norm gives
  the same closure as the Euclidean gradient norm, and on this domain
  closure is equivalent to zero trace.
- **Existence of the gradients being quantified over.** P₀u is polynomial
  or zero. Its gradient is integrable on the bounded domain. Subtracting
  it from a Sobolev input preserves W¹,¹. See `Coercivity.lean:43` for the
  zero-trace case and `KernelProj.lean:170` for general W¹,¹. Weak gradients
  are unique a.e. by testing each difference as a distribution. Thus
  universal quantification over these gradients cannot make an estimate
  vacuous. The displayed square root is bounded by the sum of the two
  integrable absolute values, so the norm integral exists.
- **Density and mass.** Challenge lines 154–161 and 176–178 give exactly
  the pair of test components in the paper at 1111–1122, including 2 on
  ∂xy and the difference ∂xx−∂yy. The density clause requires two L¹
  components and all tests. The variation supremum uses the Euclidean
  pointwise unit bound. It includes zero and is symmetric under negation
  of tests, so `ENNReal.ofReal` discards no part of the supremum. The bound
  outside Ω is automatic by support. Finiteness extends the pairing by
  uniform density to C₀(Ω,ℝ²). Riesz representation identifies its norm
  with the variation of the unique finite vector measure, also expressed
  by `RelaxedEnergy.lean:34–38`. Singular parts are included. Both uses of
  `.toReal` are guarded by strict finiteness.
- **Well-definedness.** These predicate bodies agree with
  `Spec/Definitions.lean`. Derivatives taken by `fderiv` in the tests
  are of smooth functions. Products of integrable inputs with bounded
  compactly supported test derivatives are integrable. All distributional
  and norm statements descend to a.e. classes. No unknown derivative,
  density or measure is selected by an arbitrary pointwise convention.

## Constants, nonvacuity and strength

The projection bound and C₀ are chosen after Ω alone. The lifting density
is existential inside the premise. The final C is chosen after ψb and
before ψ or its gradient. It can be taken to be
1 + max(C₀, ‖ψb−P₀ψb‖_{W¹,¹} + C₀‖TD²ψb‖₁),
by applying the zero-trace bound to ψ−ψb, linearity and subadditivity
of variation. Density representatives do not affect that number. This
recovers precisely the dependence at lines 961–981 and 1018–1032.

The disk and square have boundary witnesses in `DiskSaddleMin.lean:50`
and `SquareMin.lean:362`. Take b constant, and ψ = b plus a smooth compact
bump. Taking b = 0 and a multiple of q₀ on the disk tests the zero right
side and the need for the projection. For a singular example multiply
the absolute value of the first coordinate by a smooth interior cut-off
equal to one near the origin in the unit disk. This Lipschitz zero-trace
function has finite TD² with a line measure in the second component.
It qualifies even though that component has no L¹ density.

The three parts have direct mathematical readings and include the full
measure case. The compactness argument at 990–1016 uses the BD bound on
the rotated gradients, then strong L¹ compactness and Poincaré. Mere L¹
boundedness would not suffice. The duality used for variation is that of
C₀ with measures. No identification of the dual of L∞ with L¹ is needed.
All vector norms are explicitly planar. `mfg.py coherence` gave no warning
for this theorem, including no fixed proposition hidden in the definitions.

Verdict: PASS

The projection and both estimates have the required domains, constants and
norms. The additional L¹ bound strengthens continuity, and no assertion
about a Sobolev input relies on an undefined integral or an absent gradient.
