# AG-Sector-Radial-Flow-Sign — fidelity comparison

## Premises and quantifiers from the source

`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`

Lines 362–404, 588–635, 726–755 and 1102–1156 set unit density, incompressible
velocity D⊥ψ = (ψ_y, −ψ_x), positive tangent (−ν₂,ν₁) and a fixed trace lift on
a bounded simply connected Lipschitz planar domain. Both classes use W¹,¹ with
zero trace of the difference from the lift. The distributional pair (2ψ_xy,
ψ_xx − ψ_yy) is L¹ in A and a finite vector Radon measure in B. Energies are
the corresponding L¹ norm and total variation divided by π.

Lines 2091–2101, 2167–2189, 2197–2217 and 2285–2295 take every 0 < ρ < R and
0 < α < 2π, on ρ < r < R, 0 < θ < α. The proposition takes κ > 0 and the
following paragraph explicitly includes every κ < 0. Use the smooth angle
branch on this sector and lift κθ. Inner, outer and side fluxes are −κ/ρ,
κ/R and zero. The same stream κθ attains both minima against **all** competitors
with that trace, at 2|κ|α log(R/ρ)/π. Reversal exchanges the inlet and outlet.
The quarter-sector formula specializes this to |κ| log(R/ρ).

## Binders and hypotheses

| Binder or hypothesis | Classification |
| --- | --- |
| `ρ : ℝ` inner radius | source |
| `R : ℝ` outer radius | source |
| `α : ℝ` angle | source |
| `κ : ℝ` signed flow parameter | source |
| `hρ : 0 < ρ` | source |
| `hρR : ρ < R` | source |
| `hα : 0 < α` | source |
| `hα' : α < 2 * π` | source |
| `hκ : κ ≠ 0` combining lines 2199 and 2285 | source |
| `sectorStream κ α ∈ classA` with itself as lift, a conclusion | source |
| `sectorStream κ α ∈ classB` with itself as lift, a conclusion | source |
| First `∀ χ` over stream functions | source |
| First `χ ∈ classA` with lift κθ | source |
| Second `∀ χ` over stream functions | source |
| Second `χ ∈ classB` with lift κθ | source |
| Ambient-plane representatives of the streams | typing |

The memberships use the following common predicates. Each row applies to the
candidate and to every competitor of the indicated class. No regularity bundle
or calibration is an input.

| Binder or hypothesis | Classification |
| --- | --- |
| A and B · `MemW11 Ω u` | source |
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
| A and B · `MemW110 Ω (u − κθ)` | ruled (owner’s decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| `MemW110` · integrability of the difference from the lift | standing |
| `MemW110` · limit of the x derivatives | ruled (owner’s decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| `MemW110` · limit of the y derivatives | ruled (owner’s decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| `MemW110` · x derivative limit integrable on Ω | standing |
| `MemW110` · y derivative limit integrable on Ω | standing |
| `MemW110` · approximating sequence of scalar functions | ruled (owner’s decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| `MemW110` · each index n in ℕ | typing |
| `MemW110` · each approximant is a test in Ω | ruled (owner’s decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| `MemW110` · convergence of functions and gradients in L¹ | ruled (owner’s decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
| B · `TD2Variation Ω u < ⊤` | source |
| `TD2Variation` · every point p of the plane | standing |
| `TD2Variation` · Φ₁(p)² + Φ₂(p)² ≤ 1 | standing |
| `energyA` · pair of density representatives satisfying `HasTD2Density` | standing |

Verdict: PASS

The two universal comparisons have the correct signed lifting and include
nonradial competitors. They are accompanied by membership and exact values
for both energies.

## Source against note

Proposition 6.1 at lines 2197–2217 is outward. The continuation at 2285–2292
supplies the inward case and explicitly uses invariance under negation.
The note joins precisely those ranges. The quarter-sector specialization
appears at 2294–2295, a little before the note's pointer to 2297. Substituting
α = π/2 gives the printed value. Zero flux would give a trivial zero minimizer,
but the claim concerns the two nonzero directions, as the note says. No
uniqueness among arbitrary competitors is asserted.

## Note against Lean

I compared the statements in
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:908–918` against
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/SectorSign.lean:121–131`.
The source files and the current export agree on the signatures. The challenge
definitions used here match those in
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean`.

`CrowdCollision.sectorStream_isMin_of_ne` has six conjuncts. The first two
establish admissibility, the next two compare the energy of the fixed stream
to every member of the corresponding class, and the last two give exactly
2|κ|α log(R/ρ)/π, in ℝ and in [0,∞] respectively. The candidate is prescribed
by κ and α, restricted to the domain determined by ρ, R and α. It cannot
depend on χ. There is no adjustable constant.

**Check of sign and size.** Differentiating κθ gives radial velocity κe(θ)/r.
On the inner and outer arcs the outward normals differ in sign, giving
−κ/ρ and κ/R. Integration along the arcs gives opposite signed fluxes of
magnitude |κ|α. For κ < 0, negate both the candidate and an arbitrary
competitor. The trace difference negates, a density g becomes −g, and Φ ↦ −Φ
preserves the variation test set. This bijects both classes with those for
−κ > 0 and preserves both energies. It transfers the full comparison at
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/SectorMin.lean:136`.
The pointwise length 2|κ|/r² integrated with area element r dr dθ gives the claimed logarithm and factor.

## Definitions and failure checks

* **Body and branch.** Challenge lines 245–254 take the image of the two open
  intervals and use α/2 plus the argument after rotation by −α/2. For every
  0 ≤ θ ≤ α the rotated angle lies strictly between −π and π. The origin and
  branch cut miss the closed sector, so the stream extends smoothly there
  even for α > π. See also `sectorStream_smooth` at lines 883–886.
* **Carrier.** Both classes have scalar W¹,¹ representatives. The distribution
  is evaluated against 2∂xyΦ₁ + (∂xx − ∂yy)Φ₂. The Euclidean length is written
  out in `energyA`, and the pointwise squared bound in `TD2Variation` is the
  Euclidean unit ball. The result uses no sup norm for collision mass.
* **Representatives.** Class membership and energy depend on a.e. values
  inside Ω. On this Lipschitz sector the closure of interior smooth tests in
  W¹,¹ fixes the same trace. `IsTestFn` includes topological support in Ω.
* **Characterization.** Lines 168–197 enforce an L¹ distributional density
  in A and finite distributional variation in B. Test symmetry and the
  Riesz equivalence at lines 689–692 recover the full vector measure class.
  No constraint forces competitors to be smooth or radial.
* **Choices and junk values.** Membership in A supplies a density, unique
  a.e. by testing each coordinate. Its Euclidean length is integrable by
  the component bounds, so `Classical.choose` cannot change the value and
  the zero fallback is unreachable. The stream and smooth compact test
  derivatives give integrable pairings. B requires finite variation.
  We have π > 0 and R/ρ > 1, so division, log and `ofReal` are faithful.
* **Nonvacuity and readability.** Take ρ = 1, R = 2, α = 3π/2 and κ = ±1.
  The sector crosses the ordinary argument cut. Both minima are 3 log 2,
  and adding any smooth compactly supported perturbation to the lift gives
  further admissible competitors. The quantifiers state ordinary global
  minimality. No L∞ dual identification or weak L¹ compactness is assumed.
* **Mechanical check.** `mfg.py coherence` gave no finding for this note.
  There is no proposition without arguments in the exported statement closure.
