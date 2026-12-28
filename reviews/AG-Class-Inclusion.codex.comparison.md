# AG-Class-Inclusion — fidelity comparison

## Premises and quantifiers from the source

`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`

Lines 362–404, 588–635 and 726–757 fix any bounded simply connected Lipschitz
planar domain Ω, density one and incompressible flow. For any signed L¹ boundary
flux with zero arclength integral, fix a weak W¹,¹ primitive along (−ν₂,ν₁)
including its additive constant. Fix one W¹,¹ lifting b having that trace and
integrable distributional T D²b. Here T D²ψ = (2ψ_xy, ψ_xx − ψ_yy) and traces
are L¹ boundary traces.

Lines 1102–1137 assert b ∈ A ⊆ B. For every ψ ∈ W¹,¹(Ω) with ψ − b ∈ W¹,¹₀(Ω)
and T D²ψ represented by an L¹ planar field g, the same ψ has the same trace and
a finite vector Radon derivative on Ω. The identification is g times planar
Lebesgue measure. The inclusion asks for neither a full integrable Hessian nor
a normalization. Membership of the fixed lift is a distinct part of the line.

## Binders and hypotheses

The subset relation expands to a universal implication. I list its premises
and the conditions in the two class predicates below. The class definitions
use conjunctions and witnesses, with no additional project structure.

| Binder or hypothesis | Classification |
| --- | --- |
| `Ω : Set (ℝ × ℝ)` ranging over arbitrary planar open sets | ruled (docs/SPEC_CHANGES.md, 21 December 2026, and plan.md section 14) |
| `hΩ : IsOpen Ω` | standing |
| `ψb : ℝ × ℝ → ℝ` arbitrary lifting datum, with no A3 hypothesis | ruled (docs/SPEC_CHANGES.md, 21 December 2026, and plan.md section 14) |
| Functions given on the ambient plane | typing |
| `ψ` arbitrary stream in the subset test | source |
| `ψ ∈ classA Ω ψb` | source |
| Common condition `MemW11 Ω ψ` | source |
| `MemW11` · integrability of the stream | standing |
| `MemW11` · first coordinate of the weak gradient w₁ | standing |
| `MemW11` · second coordinate of the weak gradient w₂ | standing |
| `MemW11` · w₁ integrable on Ω | standing |
| `MemW11` · w₂ integrable on Ω | standing |
| `HasWeakGrad` · every scalar test φ | standing |
| `HasWeakGrad` · φ satisfies `IsTestFn Ω φ` | standing |
| `HasWeakGrad` · x integration by parts | standing |
| `HasWeakGrad` · y integration by parts | standing |
| `classA` · density component g₁ | source |
| `classA` · density component g₂ | source |
| `HasTD2Density` · g₁ integrable on Ω | source |
| `HasTD2Density` · g₂ integrable on Ω | source |
| `HasTD2Density` · pairing equals the integral against g for each test pair | source |
| Test pair · first scalar field Φ₁ | source |
| Test pair · second scalar field Φ₂ | source |
| Test pair · `IsTestFn Ω Φ₁` | source |
| Test pair · `IsTestFn Ω Φ₂` | source |
| `IsTestFn` · smoothness of each test | standing |
| `IsTestFn` · compact support of each test | standing |
| `IsTestFn` · topological support contained in Ω | standing |
| Common trace condition `MemW110 Ω (ψ − ψb)` | ruled (owner’s decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| `MemW110` · integrability of the difference from the lift | standing |
| `MemW110` · limit of the x derivatives | ruled (owner’s decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| `MemW110` · limit of the y derivatives | ruled (owner’s decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| `MemW110` · x derivative limit integrable on Ω | standing |
| `MemW110` · y derivative limit integrable on Ω | standing |
| `MemW110` · approximating sequence of scalar functions | ruled (owner’s decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| `MemW110` · each index n in ℕ | typing |
| `MemW110` · each approximant is a test in Ω | ruled (owner’s decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| `MemW110` · convergence of functions and gradients in L¹ | ruled (owner’s decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| `classB` · finite variation of T D²ψ, to be proved | source |
| `TD2Variation` · every point p of the plane | standing |
| `TD2Variation` · Φ₁(p)² + Φ₂(p)² ≤ 1 | standing |

Verdict: PASS

The theorem carries the same stream and trace from A to B. The generalization
to an arbitrary open set and lifting datum is valid even when no boundary
flux has been specified.

## Source against note

The inclusion appears in the chain at line 1137 and is used in exactly this
direction at 1763–1768. The paper's subset symbol does not require a witness
of strict inclusion. The note explicitly takes the inclusion part. The other
claim b ∈ A uses A3, since b has the required density and b − b is zero.
The note does not assert membership of an arbitrary lifting in either class
without that premise. Nor does inclusion alone assert attainment of a minimum.

## Note against Lean

I compared the statements in
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:696–697` against
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/SectorSign.lean:114–116`.
The source files and the current export agree on the signatures. The challenge
definitions used here match those in
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean`.

The top-level `CrowdCollision.classA_subset_classB` states inclusion of sets
with the same Ω and ψb. It delegates the elementwise implication to
`CrowdCollision.Relaxed.classA_subset_classB` in
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedIdentity.lean:45`.
No sector geometry is imported into the statement by its location. The
definitions at challenge lines 114–134 and 163–193 require precisely the weak
gradient, the trace difference, and either a density or finite variation.
There is no full second-order Sobolev assumption.

**Proof of the broader statement.** Take any member ψ of A with density g.
For every admissible test field Φ, the pairing is ∫Ω g·Φ, bounded above by
∫Ω ‖g‖₂ ≤ ∫Ω (|g₁| + |g₂|) < ∞. Taking the nonnegative part and supremum
preserves this finite bound. Retain the original weak gradient and trace
approximants. Equivalently, g times restricted volume represents the derivative.
This argument works independently on any open set. It uses no regularity of b
beyond what membership already supplies. The generality serves the arbitrary
open-set relaxation identity at challenge lines 777–784.

## Definitions and failure checks

* **Body.** The adjoint test operator is 2∂xyΦ₁ + (∂xx − ∂yy)Φ₂. The two
  derivatives give a positive distributional sign. Each test is smooth with
  compact topological support inside Ω. The bound is Euclidean.
* **Carrier.** Real pairs encode planar coordinates. Componentwise L¹ is
  equivalent to vector L¹ in this finite dimension. Variation takes values
  in [0,∞] and B explicitly excludes infinity.
* **Representatives.** Integrals and approximation errors are unchanged by
  null modifications inside Ω or arbitrary exterior values. Passing to the
  limit in integration by parts identifies the two gradient limits in
  `MemW110` as weak derivatives. On Lipschitz domains this closure is the
  zero-trace space. On general open sets the closure is used directly.
* **Characterization.** Negating tests shows that taking positive parts
  retains the full variation. The measure interpretation follows by density
  of interior smooth tests in C₀ and Riesz representation, also expressed by
  `representsTD2_iff` at challenge lines 689–692.
* **Choice and junk values.** Smooth test derivatives are bounded and
  compactly supported. The L¹ factors make every pairing and approximation
  integral finite. No selected density, arbitrary constant or division is
  required by the inclusion. A witnessing measure may depend on ψ through
  its a.e. unique density.
* **Nonvacuity, strength and readability.** On (0,1)² take b = ψ = xy.
  The gradient is (y,x), the density is (2,0), and the zero difference has
  the constant zero test sequence. The variation is 2. Some arbitrary data
  can give empty classes, but this implication applies to every actual member.
  It is exactly the printed inclusion. No identification of the dual of L∞
  or weak compactness of bounded L¹ sets is used.
* **Mechanical check.** `mfg.py coherence` gave no finding for this note.
  The exported closure contains no fixed proposition without arguments.
