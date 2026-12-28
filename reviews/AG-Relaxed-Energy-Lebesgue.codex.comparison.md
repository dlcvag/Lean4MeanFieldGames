# AG-Relaxed-Energy-Lebesgue

## Premises and quantifiers from the manuscript

I read `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex` first. Under
the conventions at 362–417, Ω is a bounded simply connected Lipschitz planar
domain. Vector measures are finite Radon measures on Ω with Euclidean variation,
and an integrable vector field denotes its measure against planar Lebesgue area.
Lines 698–710 and 1102–1122 define TD²ψ = (2ψ_xy, ψ_xx − ψ_yy)
distributionally, by moving both derivatives onto compactly supported smooth
tests with a plus sign. For **every** ψ in X_T, i.e. every W¹,¹ function for
which this distribution is such a measure μ, the energy is |μ|(Ω)/π.
No fixed trace is needed. The class B at 1124–1137 imposes one separately.

Lines 1139–1169 give an implication. Given the Lebesgue decomposition
μ = g ℒ² + σ, with g integrable and σ singular to area, the energy equals
(∫Ω ‖g‖ + |σ|(Ω))/π. The decomposition is determined by μ, with g unique
up to area-null sets. Both pure cases and the mixed case are included. The
following extension to the unrelaxed class takes σ = 0.

The revision at 1163–1182 makes the justification by mutual singularity
and the variation of a density explicit. The implication and all its data
are already in the archived version.

Verdict: PASS

The two summands in the note and in `CrowdCollision.energyB_lebesgue` are
exactly the two masses in the manuscript. The hypotheses fix the measure,
force the singular part to live in Ω and make the density integral finite.

## Source, note and Lean

The citekey in `bibliography/mfgv10_nn.bib:16356` agrees with
`paper_registry/AshrafyanGomes2026.toml:3–7`. The archived file matches its
SHA-256. The note's lines 1146–1155 are the conditional identity, including
the factor 1/π on **both** terms. Neither an existence theorem for Lebesgue
decomposition nor the later assertion about all subsets is being claimed.
The note drops unused domain geometry, as recorded in
`docs/SPEC_CHANGES.md:1640–1657`. The argument below works on every open set,
including unbounded ones, and gives the formula on the whole energy space.

In `examples/AshrafyanGomes2026/`, I compared
`Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:740–751` with
`lean/Papers/AshrafyanGomes2026/RelaxedLebesgue.lean:76–107`. The signature
matches verbatim through the conclusion. The current challenge export lists
it as passed. The definitions used below match `Spec/Definitions.lean`.
Line references below are to the challenge unless a file is named.

## Binders and predicates

All theorem inputs are universal. There is no project structure with extra
fields. The rows expand the predicates too. The weak first derivatives a,b
in this table are distinct from the second-order density g₁,g₂.

| Binder or hypothesis | Classification |
|---|---|
| Ω, a planar set, with unused geometry dropped | ruled (docs/SPEC_CHANGES.md:1640–1657) |
| hΩ, Ω open | standing |
| ψ, a real stream function on Ω represented on the plane | source |
| hψ, MemW11 Ω ψ | source |
| MemW11, ψ integrable on Ω | standing |
| MemW11, existence of first weak component a | standing |
| MemW11, existence of second weak component b | standing |
| a integrable on Ω | standing |
| b integrable on Ω | standing |
| HasWeakGrad, for every scalar test φ | standing |
| HasWeakGrad, x integration by parts with a | standing |
| HasWeakGrad, y integration by parts with b | standing |
| μ, the planar vector measure representing TD²ψ | source |
| μs, the singular vector measure | source |
| g₁, first real density component | source |
| g₂, second real density component | source |
| hμ, RepresentsTD2 Ω ψ μ | source |
| hμ, finite total variation of μ | source |
| hμ, zero variation of μ on Ωᶜ under extension by zero | standing |
| hμ, every first component Φ₁ with IsTestFn Ω Φ₁ | source |
| hμ, every second component Φ₂ with IsTestFn Ω Φ₂ | source |
| hμ, equality of distributional and measure pairings | source |
| IsTestFn, smooth on the plane by extension by zero | standing |
| IsTestFn, compact support | source |
| IsTestFn, topological support contained in Ω | source |
| hg₁, g₁ integrable on Ω | source |
| hg₂, g₂ integrable on Ω | source |
| hdec, equality of vector measures μ = g ℒ² restricted to Ω plus μs | source |
| hs, variation of μs mutually singular to area | source |
| TD2Variation, supremum over test component Φ₁ | standing |
| TD2Variation, supremum over test component Φ₂ | standing |
| TD2Variation, every point p satisfies Φ₁(p)² + Φ₂(p)² ≤ 1 | standing |
| p in the density and area integral, a bound planar variable | source |

## Definition checks and proof of the open-set formulation

- **Body — pass.** Lines 114–125, 164–165, 186–197 and 311–319 enforce both
  weak derivative identities and the two positive second-order test terms,
  with the minus sign on Φ₂,yy. The measure pairing takes coordinate 0 of
  the Φ₁ integral and coordinate 1 of the Φ₂ integral. The supremum over
  Euclidean unit tests is unchanged by taking positive parts because the
  class contains zero and is closed under negation.
- **Carrier — pass.** Lines 263–266 give `Plane = EuclideanSpace ℝ (Fin 2)`
  and the coordinate map `toPlane`. Thus the variation and the integrand
  both use the Euclidean norm. Product volume is planar area. Finite Borel
  measures on this plane are Radon. The extended nonnegative codomain
  allows infinity in general, but here the masses are finite.
- **Representatives — pass.** Compactly supported smooth tests and their
  derivatives are bounded, with support inside Ω. The pairings and energies
  see ψ only a.e. on Ω. Changing g on a null set or outside Ω changes neither
  its density measure nor the norm integral. For every measurable subset of
  Ωᶜ both μ and the density measure vanish, so their difference μs has zero
  variation there too. This excludes hidden boundary atoms and justifies
  `Set.univ` and singularity against full area.
- **Characterization — pass.** Smooth interior tests determine a finite
  representing measure by density in C₀ and extension by zero. The same
  approximation of the unit ball gives its variation mass as the test
  supremum. See `RelaxedEnergy.lean:34–43` for `representsTD2_iff`. On an
  area-null carrier S of the singular variation, μ agrees with μs on every
  measurable subset. Off S it agrees with the density measure. Variation
  therefore adds, and the density measure has variation ‖g‖ ℒ² on Ω.
  This proves the claimed generality without connectedness, a trace or a
  finite-area assumption. It also shows uniqueness of the splitting up to
  the usual null sets. The duality used here is that of C₀ and measures.
- **Choice and junk values — pass.** No chosen density or fallback from
  `energyA` enters `energyB`. The estimate ‖g‖ ≤ abs(g₁) + abs(g₂) gives
  integrability for both `withDensityᵥ` and the real integral. The latter is
  nonnegative, so `ofReal` discards nothing. The singular variation is
  finite by subtraction, π is positive, and only smooth tests are
  differentiated. There is no weak compactness inference from L¹ bounds.

## Witnesses, scope and mechanical checks

There is no existential choice in the conclusion or adjustable constant.
For ψ = xy + abs(x) on (−1,1)² the gradient is bounded, the density is (2,0)
and the singular measure is (0,2) times length on the interior segment x = 0.
The two masses are 8 and 4, giving 12/π. For ψ = 3xy/2 + 2x² the density
is (3,4), of norm 5. Zero and purely singular data are also allowed. These
checks distinguish the norm, the two terms and the scale. The statement
is readable as an equality for arbitrary decompositions of the specified
kind and covers the full conditional formula.

`mfg.py coherence` reported no warning for this declaration, including no
argument-free Prop in its closure. It flagged the generated book entry
`book/Papers/AshrafyanGomes2026/AG-Relaxed-Energy-Lebesgue.tex`, which
lacks the note's link to AG-Plane, and the stale ledger. The printed formula
agrees. These generated records were left untouched.
