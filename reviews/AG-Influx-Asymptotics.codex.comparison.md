# AG-Influx-Asymptotics · Lemma 3.1

## Premises and quantifiers from the source

I used `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`
(the copy matching the registry SHA-256, beginning `c493b0e2`).

Lines 362–392 and 416–452 fix a bounded simply connected Lipschitz planar domain Ω,
arclength ds, e(θ) = (cos θ, sin θ), and t⁻ = max(−t,0). Under A1 take any
0 < α ≤ 1, any locally C¹,ᵅ velocity v with values in ℝ² and any nonnegative
locally Lipschitz density m. There is no incompressibility or boundary datum here.
For x ∈ Ω and 0 < r < dist(x,∂Ω), integrate m(y) times the positive part of
−(v(y)−v(x))·ν(y) over the circle, with y = x + re(θ), ν = e and ds = r dθ.

For every compact K ⊂ Ω one constant bounds the absolute difference between Fᵣ(x)
and r²m(x) times I(x) = ∫₀²π (eᵀDv(x)e)⁻ dθ by C r^(2+α), for **all** x ∈ K
and 0 < r < ρ = dist(K,∂Ω)/2. Lines 454–483 give dependence only on ρ and
the indicated norms of v and m on the closed ρ-neighbourhood of K. For every
interior x, Fᵣ(x)/(πr²) tends from positive radii to m(x)I(x)/π. This is the
influx limit before the additional factor m(x) in the intensity at lines 486–499.

## Binder check

| Binder or hypothesis | Classification |
|---|---|
| Ω, an arbitrary subset of the plane in place of the default domain | ruled (plan.md section 14) |
| m, real density (values outside Ω immaterial) | source |
| v, planar velocity (values outside Ω immaterial) | source |
| α, nonnegative real exponent | source |
| hΩ, openness | standing |
| hA1, LocalRegularity Ω m v α | source |
| LocalRegularity.alpha_pos, 0 < α | source |
| LocalRegularity.alpha_le_one, α ≤ 1 | source |
| LocalRegularity.contDiffOn, v is C¹ on Ω | source |
| LocalRegularity.holder, Hölder control of the full derivative | source |
| holder — every set K | source |
| holder — K ⊆ Ω | source |
| holder — K compact | source |
| holder — some nonnegative C bounding the α-Hölder seminorm on K | source |
| LocalRegularity.lipschitz, Lipschitz control of m | source |
| lipschitz — every set K | source |
| lipschitz — K ⊆ Ω | source |
| lipschitz — K compact | source |
| lipschitz — some nonnegative C bounding the Lipschitz seminorm on K | source |
| LocalRegularity.nonneg, nonnegativity of m | source |
| nonneg — every x | source |
| nonneg — x ∈ Ω | source |
| Estimate — every K | source |
| K ⊆ Ω | source |
| IsCompact K | source |
| Every real ρ in place of the prescribed half-distance | ruled (plan.md section 14) |
| 0 < ρ | source |
| Metric.cthickening ρ K ⊆ Ω | ruled (plan.md section 14) |
| Some real remainder constant C | source |
| Every centre x in the estimate | source |
| x ∈ K | source |
| Every radius r in the estimate | source |
| 0 < r | source |
| r < ρ for the chosen admissible ρ | ruled (plan.md section 14) |
| Limit — every x | source |
| x ∈ Ω | source |
| Limit variable r tending to zero through positive values | source |
| θ in both angular integrals over one turn | standing |

## Source, note and Lean

The note's two clauses give the expansion and its consequence together.
The cited `lem:Fr_asymptotics` ends at line 484. The proof-idea reference
through 494 also reaches the discussion of intensity. The revised TeX has
the same hypotheses and formula at 428–456. The Statement correctly uses
only one density factor in the leading term and in the limit.

I compared `CrowdCollision.influx_smallRadius` in
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:352–358`
with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean:38–46`.
The signatures agree, including the conjunction, real exponent 2+α, absolute error
and right-hand filter `𝓝[>] 0`. The two inputs to the proof are the estimate and
the limit in `Influx.lean:54,214` of that solution directory. No part has been
moved into an assumption.

**Scope and uniformity.** Openness suffices for the local argument. The full
plane and compact subsets of disconnected open sets are legitimate examples.
For a nonempty K in the paper put d = dist₂(K,∂Ω) > 0. A point within sup
distance d/2 of K is within Euclidean distance √2 d/2 < d, hence inside Ω.
Thus the entire printed interval is available. The empty compact set has
no centres. A singleton and a sufficiently small closed ball work at every
interior point. No distance to an empty boundary is required.

The two regularity constants can vary with the compact set. Local estimates
give the compact version by a finite cover with a Lebesgue number, using
boundedness for pairs farther apart. Small compact balls give the converse.
Equivalence of the two planar norms changes only constants. The final C is
chosen after Ω, m, v, α, K and ρ and **before** x and r. The formal conclusion
does not prescribe a function of the norms across different data sets. The
paper's more precise dependence in its proof is attainable as follows.

For any admissible ρ all segments from x to x+re lie in the compact Euclidean
ρ-neighbourhood of K, itself inside the sup thickening. On that Euclidean
neighbourhood let M and N bound |m| and ‖Dv‖, and L and H bound the Lipschitz
and Hölder seminorms respectively. Integrating the derivative along a segment
gives Taylor error at most H r^(1+α). Taking the positive part is 1-Lipschitz.
Replacing m(x+re) by m(x) in the linear term costs at most LN r² before the
arclength factor. Thus 2π(MH + LN max(1,ρ)) works since r^(1−α) ≤ max(1,ρ).
This proves the generalization even at α = 1. C can always be increased to a
positive number. Division by πr² leaves an error tending to zero since α > 0.

## Definitions and failure checks

- **Body and carrier.** Challenge lines 42–68 agree with the corresponding
  declarations of `Spec/Definitions.lean:31–57`. The six A1 fields have no
  global bound. The real pair has the sup metric, but `ePlane` and `dotPlane`
  give the Euclidean circle and scalar product. `influx` takes the inward
  relative part at y, weighted by m(y) and r. `influxDensity` takes the
  negative part of the quadratic form, with no second arclength factor.
- **Characterization and representatives.** The parametrization is exactly
  the paper's, with the endpoint of angular integration immaterial. Functions
  here are pointwise. Arbitrary extensions off Ω cannot change derivatives at
  interior points, the admissible circles or the germ of the limit.
- **Choice and junk values.** No choice of a derivative is needed. Openness
  and C¹ give differentiability at every evaluated centre. The two angular
  integrands are continuous on a compact interval at admissible radii. All
  sufficiently small positive radii are admissible, so neither division at zero
  nor an undefined integral for a distant circle affects the limit.
- **Nonvacuity and readability.** On the unit disk take v(z) = −z, m = 1,
  α = 1, K = {0} and ρ = 1/2. Then Fᵣ = 2πr² and the normalized limit is 2.
  With m = 2 the limit is 4 and the collision intensity is 8. This
  distinguishes the two quantities in the note's motivation.
  All fields and bounds have ordinary local analytic meanings. The target is
  finite dimensional. There is no test-space density, duality or subsequence
  argument. `mfg.py coherence` emitted no warning for this statement, including
  no argument-free proposition.

Verdict: PASS

The compact estimate covers the full source radius range with a single
constant, and the same target gives the normalized limit for every interior
point. The Euclidean calculation survives the change of ambient metric.
