# Independent fidelity comparison (codex)

## Source reconstruction, written before opening the notes or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`,
the authors' later manuscript identified by `paper_registry/AshrafyanGomes2026.toml`,
not arXiv v1. The bibliography key is
`ashrafyanQuantifyingMinimizingCollision2026`.

Standing conventions (lines 360–418) and Assumptions `ass:dense_boundary`
and `ass:dense_lifting` (lines 611–739): fix a bounded, simply connected open
planar domain Ω with Lipschitz boundary Γ; fix signed j ∈ L¹(Γ), with
integral zero. Fix the additive constant of its arclength primitive j̄,
and a lifting ψ_b ∈ W¹,¹(Ω) with distributional TD²ψ_b ∈ L¹ and trace j̄.
The outward normal is ν, the positive tangent is (−ν₂,ν₁), and
D-perp ψ = (ψ_y,−ψ_x). TD²ψ = (2ψ_xy,ψ_xx−ψ_yy).
The dense regime has density one and divergence-free velocity.

A consists of all W¹,¹ functions with integrable distributional TD² and
ψ−ψ_b ∈ W¹,¹₀. B instead allows finite vector Radon measures TD²ψ.
J = π⁻¹ ∫ |TD²ψ| on A and the relaxed energy is π⁻¹ |TD²ψ|(Ω) on B.
All derivatives are distributional here; boundary equality is Sobolev trace,
not equality of arbitrarily chosen pointwise representatives.

Proposition `prop:dense_smooth_optimality` (lines 1942–1971): for every
R²-valued Z of class C² on a neighborhood of the closure, bounded in norm
by one on that closure, assume 2∂xy Z₁+(∂xx−∂yy)Z₂=0 throughout Ω and
2Z₁ν₁ν₂+Z₂(ν₁²−ν₂²)=0 arclength-almost everywhere on Γ.
Then for every h ∈ W¹,¹₀ with finite measure TD²h, its measure pairing
with Z is zero. For every ψ_* ∈ B whose pairing with Z equals
|TD²ψ_*|(Ω), ψ_* minimizes the relaxed energy on B. If also in A,
it minimizes J on A. The conclusion is sufficient optimality, not existence
of a calibrating Z or uniqueness of a minimizer. There are no quantitative
constants or auxiliary existential witnesses in the conclusion.

## Verdict and source-to-note / note-to-Lean comparison

Verdict: PASS

The Statement preserves all three assertions of Proposition 5.8, including
the measure-valued zero-trace variations, the relaxed minimization and the
additional unrelaxed conclusion. The signatures at
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/SmoothOptimality.lean:174`
and `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:734`
agree, including every hypothesis and conclusion. The current compiled export
also reports identical signatures. No extra analytic assumption is hidden
in `DenseAssumptions` or the normal predicate.

The source fixes j and its primitive before choosing ψb. The formal statement
encodes boundary data by ψb, as recorded in `docs/SPEC_CHANGES.md` (10 December
2026, Section 5). This covers every source instance. The slightly broader
lifting-based statement is valid: the annihilation proof uses only the domain
and the zero trace of h; the calibration step uses only that ψ and χ have
the same trace. It never differentiates the trace of ψb or uses j. Thus omission
of j as a separate binder introduces no extra premise and does not assume a
conclusion. No claim to produce a lifting from arbitrary flux data is made.

## Binder and hypothesis inventory

Rows in the closure tables apply at every occurrence of that predicate,
including lifting membership and competitor membership. Conjunction fields
are listed individually. Existential and conclusion binders are included.

| Binder or hypothesis | Classification | Meaning / source correspondence |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | standing | Fixed planar domain. |
| `ψb` | source | Fixed finite-energy lifting. |
| `hA : DenseAssumptions Ω ψb` | source | A2–A3, expanded below. |
| `hA.isOpen` | standing | Domain is open. |
| `hA.bounded` | source | A2. |
| `hA.connected` | standing | Domain is nonempty and connected. |
| `hA.simplyConnected` | source | A2. |
| `hA.lipschitz` | source | A2, chart predicate expanded below. |
| `hA.lifting` | ruled (docs/SPEC_CHANGES.md, 10 December 2026, Section 5 and Proposition 4.4) | Data encoded by ψb ∈ classA Ω ψb; classA fields expanded below. |
| `U` | source | Neighborhood of the closure. |
| `hU` | source | The neighborhood is open. |
| `hΩU` | source | It contains closure Ω. |
| `Z₁` | source | First component of the arbitrary field. |
| `Z₂` | source | Second component. |
| `hZ₁` | source | C² on U. |
| `hZ₂` | source | C² on U. |
| `hZ` | source | Euclidean norm at most one on the closure. |
| `p` and membership in closure Ω inside `hZ` | source | Every point of the closure, including boundary points. |
| `hint` | source | The printed interior Euler–Lagrange equation. |
| `p` and membership in Ω inside `hint` | source | Every interior point. |
| `ν` | standing | Measurable representative of the outward unit normal. |
| `hν` | standing | Geometric normal, not an arbitrary unit field. |
| `hbdry` | source | Printed natural boundary condition, arclength-a.e. |
| `y` in `hbdry` | source | Arclength-a.e. boundary point in Euclidean coordinates. |
| Conclusion 1: `h` | source | Every zero-trace variation. |
| Conclusion 1: `MemW110 Ω h` | source | Variation has zero trace. |
| Conclusion 1: `μ` | typing | Explicit measure representing the source’s TD²h. |
| Conclusion 1: `RepresentsTD2 Ω h μ` | source | Finite measure derivative; expanded below. |
| Conclusion 2: `ψ` | source | Every candidate ψ_*. |
| Conclusion 2: `ψ ∈ classB Ω ψb` | source | Relaxed admissibility. |
| Conclusion 2: `μ` | typing | Explicit representing measure for ψ_*. |
| Conclusion 2: `RepresentsTD2 Ω ψ μ` | source | The measure is its TD² derivative. |
| Conclusion 2: pairing equals `(TD2Variation Ω ψ).toReal` | source | Exactly the saturation hypothesis. |
| Conclusion 2: competitor `χ` | source | Every relaxed competitor. |
| Conclusion 2: `χ ∈ classB Ω ψb` | source | Same trace and finite relaxed energy. |
| Conclusion 3: `ψ ∈ classA Ω ψb` | source | Additional unrelaxed admissibility. |
| Conclusion 3: competitor `χ` | source | Every unrelaxed competitor. |
| Conclusion 3: `χ ∈ classA Ω ψb` | source | Same trace and integrable TD². |

| Binder or hypothesis | Classification | Meaning / source correspondence |
|---|---|---|
| `classA`: function `u` | source | An arbitrary admissible stream function. |
| `classA.MemW11` | source | The source requires W¹,¹ membership. |
| `classA`: existence of a TD² density | source | The distributional derivative must be L¹. |
| `classA.MemW110 (u − ψb)` | source | The fixed trace condition. |
| `MemW11`: `IntegrableOn u Ω` | source | The function is L¹. |
| `MemW11`: witness `g₁` | source | First weak gradient component. |
| `MemW11`: witness `g₂` | source | Second weak gradient component. |
| `MemW11`: `IntegrableOn g₁ Ω` | source | First derivative is L¹. |
| `MemW11`: `IntegrableOn g₂ Ω` | source | Second derivative is L¹. |
| `MemW11.HasWeakGrad` | source | The witnesses really are distributional derivatives. |
| `HasWeakGrad`: test `φ` | standing | Every scalar test function. |
| `HasWeakGrad`: `IsTestFn Ω φ` | standing | Compactly supported smooth tests in Ω. |
| `HasWeakGrad`: x integration-by-parts identity | standing | Defines ∂x u. |
| `HasWeakGrad`: y integration-by-parts identity | standing | Defines ∂y u. |
| `IsTestFn`: `ContDiff ℝ ∞ φ` | standing | Smooth tests. |
| `IsTestFn`: `HasCompactSupport φ` | standing | Compact support in the ambient plane. |
| `IsTestFn`: `tsupport φ ⊆ Ω` | standing | Support lies inside the open domain. |
| `MemW110`: `IntegrableOn u Ω` | source | Zero-trace functions are L¹. |
| `MemW110`: witness `g₁` | source | Candidate first weak derivative. |
| `MemW110`: witness `g₂` | source | Candidate second weak derivative. |
| `MemW110`: integrability of `g₁` | source | Finite first derivative norm. |
| `MemW110`: integrability of `g₂` | source | Finite second derivative norm. |
| `MemW110`: sequence `φ : ℕ → (ℝ × ℝ → ℝ)` | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner’s recorded decision of 29 November 2026) | Closure of C_c∞ in W¹,¹. |
| `MemW110`: index `n` | typing | Quantifies every term of the approximating sequence. |
| `MemW110`: every `φ n` is a test | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner’s recorded decision of 29 November 2026) | Compactly supported smooth approximants. |
| `MemW110`: integral of function and gradient errors tends to zero | ruled (examples/AshrafyanGomes2026/CONVENTIONS.md, owner’s recorded decision of 29 November 2026) | Equivalent component-sum W¹,¹ norm; implies the weak-gradient identities. |
| `HasTD2Density`: density component `g₁` | source | First component of TD²u. |
| `HasTD2Density`: density component `g₂` | source | Second component of TD²u. |
| `HasTD2Density`: integrability of `g₁` | source | Finite L¹ norm. |
| `HasTD2Density`: integrability of `g₂` | source | Finite L¹ norm. |
| `HasTD2Density`: test `Φ₁` | standing | First component of every vector test. |
| `HasTD2Density`: test `Φ₂` | standing | Second component of every vector test. |
| `HasTD2Density`: `IsTestFn Ω Φ₁` | standing | First test admissible. |
| `HasTD2Density`: `IsTestFn Ω Φ₂` | standing | Second test admissible. |
| `HasTD2Density`: equality of distributional and density pairings | source | Equation defining TD²u as an L¹ density. |
| Integration variables `p`, derivative evaluation points, and scalar test evaluations | typing | Dummy variables in the displayed operators and integrals; no hypothesis on data. |

| Binder or hypothesis | Classification | Meaning / source correspondence |
|---|---|---|
| `HasLipschitzBoundary`: `x` | source | Every boundary point. |
| `HasLipschitzBoundary`: `x ∈ frontier Ω` | source | Charts are required at the boundary. |
| Chart rigid motion `e` (existential for the boundary, universal for the normal) | standing | Orthonormal affine coordinates. |
| Chart graph `φ` | standing | Real Lipschitz graph function. |
| Chart Lipschitz constant `L` | standing | A nonnegative finite local constant. |
| Chart radius `r` | standing | Local neighborhood size. |
| Chart hypothesis `LipschitzWith L φ` | source | Lipschitz regularity. |
| Chart hypothesis `0 < r` | standing | Nondegenerate chart. |
| Chart equality with the strict epigraph in the ball | source | Actual one-sided Lipschitz boundary, not just boundary containment. |
| `IsOutwardNormal`: `Measurable ν` | standing | A measurable version of the geometric normal. |
| `IsOutwardNormal`: center `x` | typing | Any center of a valid local epigraph description. |
| `IsOutwardNormal`: boundary point `y` | standing | Arclength-almost every point. |
| `IsOutwardNormal`: `y` in the chart ball | standing | Local agreement is required only where the chart applies. |
| `IsOutwardNormal`: `ν y = chartNormal e φ y` | standing | Agreement with the outward, normalized chart normal. |
| `classB`: function `u` | source | Every relaxed admissible stream function. |
| `classB.MemW11` | source | W¹,¹ membership. |
| `classB`: `TD2Variation Ω u < ⊤` | source | Finite Radon measure derivative. |
| `classB.MemW110 (u − ψb)` | source | Fixed trace. |
| `RepresentsTD2`: finite total variation on `univ` | source | Finite vector measure. |
| `RepresentsTD2`: variation of Ω-complement equals zero | typing | Extension by zero of a measure on Ω; excludes boundary mass. |
| `RepresentsTD2`: test `Φ₁` | standing | Every first scalar component. |
| `RepresentsTD2`: test `Φ₂` | standing | Every second scalar component. |
| `RepresentsTD2`: `IsTestFn Ω Φ₁` | standing | First test admissible. |
| `RepresentsTD2`: `IsTestFn Ω Φ₂` | standing | Second test admissible. |
| `RepresentsTD2`: equality of measure and distribution pairings | source | Defines the distributional derivative measure. |
| `TD2Variation`: supremum variable `Φ₁` | standing | First test component. |
| `TD2Variation`: supremum variable `Φ₂` | standing | Second test component. |
| `TD2Variation`: `IsTestFn Ω Φ₁` | standing | First test admissible. |
| `TD2Variation`: `IsTestFn Ω Φ₂` | standing | Second test admissible. |
| `TD2Variation`: Euclidean test norm at most one at every `p` | standing | Dual definition of total variation; global bound is equivalent because tests vanish off Ω. |

## Definitions, representatives and junk values

These checks concern the definitions in the statement closure, not unrelated
pointwise energies or kernel projections. The challenge uses Mathlib alone.
Its relevant definitions agree with `Spec/Definitions.lean`.

- **Bodies: PASS on the stated domains.** `TD2Pairing` is the positive-sign
  second distributional derivative (2∂xy, ∂xx−∂yy). `HasTD2Density` explicitly
  requires both components integrable. `MemW11` has function and derivative
  integrability. `MemW110` has an L¹ function, L¹ gradient candidates and
  compactly supported smooth approximation of all three components. Passing
  its integral identities to the limit proves that the candidates are weak
  derivatives; that identity need not be an additional conjunct.
- **Carriers/types: PASS.** Functions are global representatives restricted to
  Ω. Tests have `tsupport ⊆ Ω`. The product coordinate space has the sup norm,
  but energy uses the written Euclidean square root, not that norm. The
  component-sum norm used for Sobolev convergence is equivalent to the Euclidean
  gradient norm and gives exactly the same zero-trace closure.
- **Representative independence: PASS.** All weak identities and class
  membership are invariant under volume-almost-everywhere equality on Ω.
  Densities of an integrable function's distribution agree almost everywhere:
  test one component at a time and use the distributional fundamental lemma
  on the open set. Thus the energy is independent of the density representative.
- **Characterization: PASS.** Integrable functions tested against all C_c∞
  tests give actual distributional derivatives, not a merely consistent
  substitute. On Lipschitz domains the recorded closure definition of W¹,¹₀
  equals zero Sobolev trace. `classA` is the source's affine admissible class.
- **Arbitrary choice: PASS in these statements.** `energyA` chooses a density
  using `Classical.choose`, but a.e. uniqueness makes the value independent of
  that choice. Its fallback zero is unreachable on `classA`. This is not an
  assertion that `energyA` defines the physical energy off that class.

Every scalar distributional integral used here is integrable: the function
is L¹ and the smooth test derivatives are bounded with compact support.
The norm of an L¹ density is bounded by the sum of its two absolute components.
The differentiations in these weak formulas apply to smooth tests, not to
nonsmooth stream functions. π is strictly positive. No division by a possibly
zero norm occurs in a target.

Additional definition checks: **body PASS; carrier PASS; representative
independence PASS; characterization PASS; arbitrary-choice check PASS** for
`Plane`, `toPlane`, `chartNormal`, `arclength`, `IsOutwardNormal`,
`measurePairing`, `RepresentsTD2`, `TD2Variation`, `classB`, and `energyB`.
The vector-measure carrier has the Euclidean norm. Finite Borel measures on
this Euclidean space are Radon; zero extension has no boundary mass.
Distributional uniqueness on Ω, plus zero mass off Ω, makes the representing
measure unique on the whole space. The test supremum is its total variation
by the finite-measure Riesz representation/variation characterization, so
finite variation characterizes the source's X_T, rather than merely being
compatible with it. `energyB` is the ENNReal form of exactly π⁻¹ times this mass.

The normal of the epigraph x₀ > φ(x₁) is (−1, φ′)/sqrt(1+φ′²), transported
back by the orthogonal map. This checks both sign and normalization. The
denominator is at least one. Lipschitz graphs are differentiable a.e.; their
exceptional parameter sets have zero arclength image, so the total derivative's
zero fallback is immaterial. Consistent chart normals agree a.e.; a finite
chart cover on the compact boundary gives a measurable global representative.
The normal condition is therefore satisfiable, not an arbitrary universal
constraint. `arclength` is H¹ in the Euclidean plane, whose normalization agrees
with length. It is not H¹ in the product sup metric.

For Z, openness of U and C² regularity imply actual first and second
Fréchet derivatives at every point where `hint` is evaluated. Z is continuous
on the closure and bounded there; each representing measure is finite and
concentrated in Ω. Consequently both vector integrals in `measurePairing`
are integrable with respect to variation. Arbitrary values of Z off U do not
matter: it agrees measure-a.e. with a continuous compactly supported extension
obtained by cutoff. There is no junk integral. The `.toReal` in saturation
is safe because membership in B explicitly excludes infinite variation.

## Independent mathematical check, vacuity and scope

Put w=(h_y,−h_x). Its distributional symmetric gradient is the matrix measure
with entries μ₁/2, −μ₂/2, −μ₁/2. Thus w is BD and divergence free.
Zero trace of h gives zero normal trace of w by first-order integration by
parts. For S=[[Z₁,−Z₂],[−Z₂,−Z₁]], the BD Green identity yields
∫Z·dμ = ∫Γ(Sν)·w + ∫Ω h[2∂xyZ₁+(∂xx−∂yy)Z₂].
The second term vanishes by `hint`. The first vanishes because
(Sν)·τ=−2Z₁ν₁ν₂−Z₂(ν₁²−ν₂²)=0 and w·ν=0.
For χ,ψ in B their difference is zero trace. The preceding identity makes
∫Z·TD²χ=∫Z·TD²ψ. The norm bound gives this at most the variation of χ;
saturation gives minimality of ψ. On A the relaxed energy equals energyA.
This proof checks the actual conclusion and its signs without assuming any
optimality theorem as a bundled hypothesis.

A nonvacuous instance is the unit disk, ψb=0, U the whole plane, Z=0 and the
usual outward radial normal (extended measurably off the circle). The zero
stream, zero gradient, zero approximating sequence and zero measure satisfy
all relevant memberships and saturation; its energy is zero. This is a
mathematical witness, not a newly elaborated Lean example. Nonzero boundary
data are also permitted; neither a minimizer nor a certificate is assumed
inside `DenseAssumptions`.

There are no existential constants in the conclusion. Each variation h and
each candidate ψ is universally quantified after the same fixed Ω, ψb and Z.
Chart constants may depend on the local chart, as in the source. The explicit
measure binder has no extra freedom, by uniqueness. The target is the full
sufficient criterion, not just weak optimality for smooth competitors.
All hypotheses have ordinary mathematical interpretations. The known compact
support trap is blocked by `tsupport ⊆ Ω`; no scalar L∞ dual identification,
unsupported infinite-dimensional vector claim, or L¹ weak compactness is used.

## Mechanical checks and limits

The export was current when inspected. The coherence `disguised_theorems`
check was run on both production and challenge closures for this note and
reported no warnings: every project Prop-valued definition in this closure
has arguments. No fixed unproved theorem is hidden in a hypothesis.
The note's generated status still points to the challenge, whereas the current
production export locates the theorem in `SmoothOptimality`; this is stale
status prose, not a mathematical statement discrepancy. This audit checks
fidelity and does not claim a new build, kernel replay, or recorded approval.
The full read-only `mfg.py coherence` run passed: 1,171 notes, zero problems,
and no warning for this note. The comparison form passed `mfg.py audit-form`.
