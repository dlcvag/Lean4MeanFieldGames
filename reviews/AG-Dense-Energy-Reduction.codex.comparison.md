# AG-Dense-Energy-Reduction

## Premises and quantifiers from the manuscript

I read `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex` first. Lines
362–417 fix a bounded simply connected Lipschitz domain Ω in the plane, arclength,
the convention D⊥ψ = (ψ_y, −ψ_x), e(θ) = (cos θ, sin θ), a⁻ = max(−a,0),
and the Frobenius norm on symmetric matrices. In the general influx calculation
(424–452, 483–505), take any locally C¹,ᵅ velocity for some 0 < α ≤ 1 and any
nonnegative locally Lipschitz density m. For every x in Ω and
0 < r < dist(x,∂Ω), integrate m(y) times the inward positive part of the
relative normal velocity over y = x + r e(θ), with ds = r dθ. The limit of
Fᵣ(x)/(πr²) is m(x)/π times the angular integral of (eᵀDv(x)e)⁻. The
O(r^(2+α)) error in Fᵣ is uniform on each compact K inside Ω for radii below
half its boundary distance. Local ordered-pair intensity multiplies the limit
by m(x) once more. In general its integral may be infinite.

The dense calculation (579–580, 588–609, 638–718) takes m = 1 and **every**
ψ ∈ C²(Ω̄), v = D⊥ψ. No prescribed flux or lift is required for the identity.
At each interior point the symmetric part of Dv is traceless, with diagonal
±ψ_xy and off-diagonal (ψ_yy − ψ_xx)/2. Its angular integral is
‖(2ψ_xy, ψ_xx − ψ_yy)‖ = √2 ‖Ev‖. Integrating over Ω and dividing by π
gives J. This specialization needs the pointwise limit, with no Hölder rate
implied by C² alone.

The authors’ revised `main_lipschitz_final.tex` (21 December, SHA-256 `70a5d998a3a075ee0555b01636b68217e134234b85bba8393d90619044926156`)
adds at 645–648 that for each such ψ and m = 1 the **limit** still holds,
using differentiability uniformly in direction. Its lines 364–418, 440–456
and 649–725 retain the conventions, normalization and dense calculation.

Verdict: PASS

The note preserves the pointwise limit, both local identities and both
finite integrated formulas. The revised hypotheses exclude the divergent
energy example. The local extensions follow from differentiability alone
for the velocity and the C² hypothesis for the stream function.

## Source, note and Lean

The citekey agrees with `bibliography/mfgv10_nn.bib:16356`. The file in
`literature/` matches `paper_registry/AshrafyanGomes2026.toml:6–7`, the
29 November version. Its lines 486–503 introduce the total collision
functional, whose display finishes at 506. The symmetric-gradient formula
finishes at 717. The new sentence cited for item 0 is in the separate
21 December manuscript identified above, exactly at 645–648. In the archived
file those numbers fall in the Jacobian display. I checked the sentence
directly and checked the recorded change at `docs/SPEC_CHANGES.md:1674–1686`.
The argument below also derives it from the archived definitions.

In `examples/AshrafyanGomes2026/`, the four signatures in
`Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` match their
counterparts under `lean/Papers/AshrafyanGomes2026/` verbatim. Each is
listed as passed in the current challenge export. The generated excerpt in
the note displays only the second of the following four declarations.

| Note item | CrowdCollision declaration | Challenge lines | Proof file and line |
|---|---|---|---|
| 0 | tendsto_influx_div_perpGrad | 523–527 | InfluxPerpGrad.lean:99 |
| 1 and 2 | influxDensity_perpGrad | 484–491 | DenseReduction.lean:146 |
| 3 | totalCollision_perpGrad | 498–504 | DenseReduction.lean:161 |
| 4 | denseEnergy_eq_symGrad | 510–516 | DenseReduction.lean:184 |

## Binders and hypotheses

The numbers refer to the rows above. A shared row applies independently
to each indicated signature. The displayed velocity and Jacobians are
local definitions, with no free matrix or velocity to choose. No project
structure occurs in these statements. In particular neither
`LocalRegularity` nor `DenseAssumptions` is a hidden premise.

| Binder or hypothesis | Classification |
|---|---|
| All, Ω a planar set, dropping unnecessary boundary geometry | ruled (plan.md section 14) |
| All, hΩ, Ω open | standing |
| All, ψ a scalar stream function represented on the plane | source |
| 0–2, hψ, C² on Ω alone for the local assertions | ruled (plan.md section 14 and docs/SPEC_CHANGES.md:1640–1686) |
| 0 and 3, m the reference density represented on the plane | source |
| 0 and 3, hm, for every point y of Ω, m(y) = 1 | source |
| 0–2, x the point of evaluation | source |
| 0–2, hx, x belongs to Ω | source |
| 0, real r approaching zero from above | source |
| 0, θ in the parametrized circle integral | source |
| 0, 2 and 3, θ in the angular density integral | source |
| 0–4, p in the velocity or derivative expressions | source |
| 1, Dv the coordinate Jacobian at x | source |
| 3 and 4, hb, bounded Ω | standing |
| 3 and 4, hψ, C² up to the closure via an open neighbourhood | ruled (docs/SPEC_CHANGES.md:1659–1672) |
| 3 and 4, existence of a set U | ruled (docs/SPEC_CHANGES.md:1659–1672) |
| 3 and 4, U open | ruled (docs/SPEC_CHANGES.md:1659–1672) |
| 3 and 4, closure Ω contained in U | ruled (docs/SPEC_CHANGES.md:1659–1672) |
| 3 and 4, ContDiffOn ℝ 2 ψ U | ruled (docs/SPEC_CHANGES.md:1659–1672) |
| 3 and 4, x integrated over Ω with planar volume | source |
| 4, Dv the Jacobian as a function of x | source |
| 4, i the row index of the Frobenius sum | standing |
| 4, j the column index of the Frobenius sum | standing |

## Definition checks

The relevant challenge definitions at 55–70 and 86–109 agree with
`Spec/Definitions.lean`.

- **Body — pass.** `influx` takes the positive part of the negative relative
  dot product, samples m at the displaced point and multiplies by r for
  arclength. `influxDensity` takes the negative part of the directional
  quadratic form. The extra factor m(x) occurs in item 3, giving the
  ordered-pair normalization. `dx` and `dy` use the two coordinate vectors.
  `symVelGrad` has the correct opposite diagonals and the yy minus xx sign
  off the diagonal. `TD2` uses twice xy and xx minus yy.
- **Carrier — pass.** Although the product plane has the maximum norm,
  `ePlane`, `dotPlane` and `euclNorm` use the Euclidean circle, dot product
  and length. Product volume is area. The sum over both indices counts
  each off-diagonal entry, giving the Frobenius norm. Endpoints of the
  angle interval have zero length. Equivalent norms preserve the topology
  and differentiability used here.
- **Representatives — pass.** The limiting formula is pointwise. It really
  requires m = 1 at every interior point, since a circle can be area-null.
  Only sufficiently small circles matter. Smooth extensions agreeing on Ω
  have identical derivatives there, so choices outside Ω make no difference.
- **Characterization — pass.** The left side of item 3 uses the velocity
  derivative, independently of `denseEnergy`, which integrates `intensity`
  built from the Hessian. Item 0 connects that expression to actual influx.
  Item 4 computes the symmetric part of the velocity Jacobian itself. These
  are the full reductions, including the factor √2/π.
- **Choice and junk values — pass.** No chosen witness enters an energy.
  Openness makes C² regularity an ambient condition locally, including for
  derivatives of the first partials. For small positive radii the angular
  integrands are continuous and πr² is positive. The value at r = 0 and
  values at radii leaving Ω are immaterial. The integrated targets assert
  integrability of the collision integrand and of `intensity`, respectively.
  The other integrands are equal pointwise to these on Ω.

## Proof of generality and tests of scope

At an interior point, differentiability of v gives an o(r) remainder
uniform over the unit circle. The positive part is 1-Lipschitz. Multiplying
by r and integrating over a fixed angular interval gives
Fᵣ = r² I + o(r²), where I is the angular density. The right-hand filter
`𝓝[>] 0` yields I/π. A small radius may depend on Ω, ψ, x and the required
accuracy. The limit requires no uniform Hölder estimate on arbitrary compact
sets. The general estimate in Lemma 3.1 is a separate target.

Mixed derivatives commute, giving Jacobian rows (ψ_xy, ψ_yy) and
(−ψ_xx, −ψ_xy). The skew part contributes zero to a quadratic form. With
a = ψ_xy and b = (ψ_yy − ψ_xx)/2, that form is a cos(2θ) + b sin(2θ).
Its negative part integrates to 2√(a²+b²), including a = b = 0, and the
squared Frobenius norm is 2(a²+b²). These local calculations need no
boundary regularity or connectedness. For the two integral identities,
second derivatives are continuous on a neighbourhood of the compact
closure, hence bounded there. Bounded Ω has finite area. This proves
integrability and allows the constant in item 4 to move through the
integral. The neighbourhood may depend on Ω and ψ. No constant or
existential witness in the conclusions can be tuned to the data.

For ψ = xy on the unit square with m = 1, the influx is 2r² for all
sufficiently small r, the angular integral is 2 and J = 2/π. For
ψ = (x²+y²)/2 the velocity is a rigid rotation and all three quantities
vanish. For ψ = 1/x on that square the intensity is 2/(πx³). It diverges
on integration, but ψ admits no C² extension across x = 0. Thus the
local assertions still apply and the two finite integral targets exclude
this former counterexample. An empty open set gives genuinely zero
integrals. The readable local and global hypotheses serve distinct uses.
There is no density-of-tests, duality or L¹ subsequence argument here.

## Mechanical checks

`mfg.py coherence` reported no warning on any of the four declarations
and no argument-free Prop in their closures. It flagged
`book/Papers/AshrafyanGomes2026/AG-Dense-Energy-Reduction.tex`, which still
omits item 0 and gives the old integral hypotheses, and the stale ledger.
This comparison concerns the current note and challenge. No generated
record was changed.
