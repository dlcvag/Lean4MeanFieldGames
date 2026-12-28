# AG-Disk-Saddle-Attained — fidelity comparison

## Premises and quantifiers from the source

`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`

Lines 362–404, 588–635, 726–755 and 1102–1156 use unit density and divergence-free
flow on a bounded simply connected Lipschitz planar domain. A and B have W¹,¹
streams with the fixed trace. Their distributional pair (2ψ_xy, ψ_xx − ψ_yy)
is respectively an L¹ field or a finite vector Radon measure, with norm or
variation divided by π. Lines 1356–1361 and 1692–1708 give relaxed attainment
and equality with the infimum in A under the flux and lifting assumptions.

At lines 2521–2565 and 2598–2620, for every R > 0 and κ > 0 take the open
origin-centered disk of radius R with lift κxy, hence signed flux κR cos(2θ).
There is a relaxed minimizer with energy equal to inf_A J and at most
53κR²/36. The trial t_c = 3κ/(4R²) at lines 2567–2587 supplies only the bound.
Neither the exact minimum nor attainment in A is claimed. For **each** t ≥ 0,
ψ_t = κxy + txy(R² − x² − y²) has zero moment against q₀ = (x² + y² − R²)/2
and hence P₀ψ_t = 0 by the disk projection at lines 948–960.

## Binders and hypotheses

The first conclusion **proves** `DenseAssumptions` for these data. None of
its six fields is an additional premise. Write D for `diskSaddle_min_attained` and P for `kernelProj_diskFamily`.

| Binder or hypothesis | Classification |
| --- | --- |
| D · `κ : ℝ` | source |
| D · `R : ℝ` | source |
| D · `hκ : 0 < κ` | source |
| D · `hR : 0 < R` | source |
| D · `p` in the fixed lift p ↦ κ p₁ p₂ | source |
| D · `DenseAssumptions` with data given through the lift | ruled (docs/SPEC_CHANGES.md, 10 December 2026, Section 5) |
| D · `DenseAssumptions.isOpen` | standing |
| D · `DenseAssumptions.bounded` | standing |
| D · `DenseAssumptions.connected` | standing |
| D · `DenseAssumptions.simplyConnected` | standing |
| D · `DenseAssumptions.lipschitz` | standing |
| D · `DenseAssumptions.lifting` giving b ∈ A for b = κxy | source |
| D · `∃ ψ` witnessing attainment | source |
| D · `ψ ∈ classB (disk R) b` | source |
| D · `∀ χ` ranging over streams | source |
| D · `χ ∈ classB (disk R) b` | source |
| D · ambient-plane representatives of the streams | typing |
| P · `κ : ℝ` of either sign or zero | ruled (plan.md section 14, concrete planar setting) |
| P · `t : ℝ` including negative parameters | ruled (plan.md section 14, concrete planar setting) |
| P · `R : ℝ` | source |
| P · `hR : 0 < R` | source |
| P · point p of the function equality over the plane | typing |

The following rows expand the chart predicate and the class memberships.
The Sobolev and trace rows apply to b in A and to ψ and χ in B.

| Binder or hypothesis | Classification |
| --- | --- |
| `HasLipschitzBoundary` · boundary point x | standing |
| `HasLipschitzBoundary` · x ∈ frontier Ω | standing |
| `HasLipschitzBoundary` · local rigid motion e of the Euclidean plane | standing |
| `HasLipschitzBoundary` · graphing function φ | standing |
| `HasLipschitzBoundary` · nonnegative Lipschitz bound L | standing |
| `HasLipschitzBoundary` · chart radius r | standing |
| `HasLipschitzBoundary` · LipschitzWith L φ | standing |
| `HasLipschitzBoundary` · 0 < r | standing |
| `HasLipschitzBoundary` · agreement with the open epigraph in the chart ball | standing |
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
| A and B · `MemW110 Ω (u − b)` | ruled (owner’s decision of 29 November 2026 in examples/AshrafyanGomes2026/CONVENTIONS.md) |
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
| `kernelProj` · candidate center and radius pair cR | typing |
| `kernelProj` · positive radius of that disk | source |
| `kernelProj` · equality of the domain with that Euclidean disk | source |
| `diskProj` · integration point in the disk | standing |

Verdict: PASS

The disk theorem proves the assumptions, produces an admissible
minimizer that works against all relaxed competitors, and bounds its energy. The second
theorem proves zero projection for the entire polynomial family.

## Source against note

Section 6.4 invokes Theorem 5.6 at lines 2598–2605. Theorem 5.4 gives
attainment, while the equality of infima is the separate general target
`iInf_energyB_eq_iInf_energyA` at challenge lines 781–784. Specializing it
to this open disk and lift recovers the full chain with the present result.
The note's numbered Statement claims the attainment and bound, without
claiming that the trial is optimal. The earlier `diskSaddle_not_minimizer`
bounds an infimum and would not by itself prove attainment.

Lines 2608–2618 give both the moment and the projection. The moment is a
separate target at challenge lines 1053–1054. The paper introduces κ > 0
and t ≥ 0. Item 3 explicitly quantifies both anew over ℝ, a genuine extension
only for the projection. The proof below checks this extension, which allows
the same normalization throughout the polynomial family.

## Note against Lean

I compared the statements in
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:1080–1090` against
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/DiskSaddleMin.lean:119–136`.
The source files and the current export agree on the signatures. The challenge
definitions used here match those in
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean`.

* **Geometry and boundary data.** Challenge lines 234–242 use the strict
  Euclidean disk inequality and the polynomial printed in Section 6.4.
  Lines 272–288 encode local Lipschitz graphs and the lifting version of
  A2–A3. The disk contains the origin and is bounded, open and convex, hence
  connected and contractible. Each circle point has a local Lipschitz graph
  after rotation. The chart witnesses may depend on the boundary point and R.
  The chart and bundle are proved in
  `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/DiskSaddleMin.lean:49–106`.
  The lift has weak gradient (κy,κx), constant density (2κ,0), and zero
  difference from itself. The bundle does not quantify a separate j. Here
  b(R cos θ,R sin θ) = κR² sin(2θ)/2 gives arclength derivative κR cos(2θ)
  and zero total flux, exactly the printed data.
* **Quantifier order.** After fixing κ and R, D produces ψ in B before χ is
  quantified. The same ψ is bounded by the fixed constant 53/36 times κR².
  It may depend on κ and R alone. Neither a normalized minimizer nor a
  minimizer in A is required. The comparison is against every member of B.
* **Size check.** The smooth perturbation vanishes on the boundary. For
  t_c = 3κ/(4R²), substitution of u = r²/R² gives the trial energy
  (κR²/2) ∫₀¹ |7 − 9u| du. Splitting at 7/9 gives 53κR²/36.
  At R = κ = 1 this is 53/36 < 2, the energy of the original saddle being 2.
  The trial lies in both classes and makes the comparison nonvacuous.
* **Projection for all real coefficients.** For any κ and t, reflection in
  x preserves the disk and q₀ and reverses ψ_t. Their product is integrable
  and odd, so the numerator vanishes. The denominator is
  (2π/4) ∫₀ᴿ (R² − r²)² r dr = πR⁶/12 > 0. The coefficient therefore vanishes,
  giving the zero function even outside the disk for the polynomial formula.
  No sign constraint entered. This verifies P with its own binders and
  explains why allowing negative t or κ does not change the result.

## Definitions and failure checks

* **Body and carrier.** The lift and competitors use real planar coordinates.
  Charts use Euclidean isometries. The B energy is the finite test variation
  divided by π in [0,∞]. The positive finite upper bound survives `ofReal`.
* **Representatives.** Weak pairings, W¹,¹ approximation and the projection
  coefficient are unchanged by null modifications. Smooth tests have compact
  support inside Ω, including the `tsupport` condition. Closure gives zero
  trace on this Lipschitz disk. The weak derivative and density tests are
  integrated against bounded smooth functions on compact supports.
* **Characterization.** The test pairing has coefficients 2∂xy and ∂xx − ∂yy.
  Test negation and the Euclidean unit bound give full variation. The Riesz
  equivalence at challenge lines 689–692 identifies B with the finite
  measure class. No regularity of an unknown minimizer is assumed beyond B.
* **Choice and junk values.** `kernelProj` at lines 293–296 selects a disk
  presentation. The origin and R supply one, so the off-disk branch is
  impossible. A positive-radius Euclidean disk has unique center and radius,
  as seen from its two coordinate projections. Choice cannot change the
  polynomial. All projection integrals are of bounded polynomials on a
  bounded disk and the denominator was checked above.
* **Readability and traps.** The outputs distinguish a geometric check,
  global attainment and orthogonality. Existence uses compactness after
  projection and lower semicontinuity in
  `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedExistence.lean:26`.
  No weak subsequence principle for arbitrary bounded L¹ sequences or
  identification of the dual of L∞ is smuggled into the assumptions.
* **Mechanical check.** `mfg.py coherence` gave no finding for this note.
  Neither exported statement closure has a fixed proposition without arguments.
