# Fidelity audit of FGU-Exact-Growth

## Premises from the source

Checked `ferreiraSolvingMeanFieldGames2025` in the bibliography against
`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`
(registry SHA-256 matched) and the companion PDF for numbering.
Problem 1.1 and §2.1 fix an arbitrary natural dimension d, periodic space
Tᵈ with Lebesgue dx, real scalar fields and Euclidean momenta. Derivatives
of Sobolev functions are weak derivatives. Measurable fields are considered up to spatial null sets.

(H1) requires a measurable real H on Tᵈ × ℝᵈ × (0,∞).
For almost every x, for every p and m > 0, the momentum derivative exists,
and H and DₚH are jointly continuous in (p,m) on this open domain.

Fix witnesses C > 0, α > 1, β > 0 in the growth assumption.
They must work for almost every x and then every p and m > 0.
Write r = ‖p‖ and b = β − β/α. In each case H(x,0,m) ≤ C − m^β/C.

Assumption 2.4 requires ‖DₚH‖ ≤ C(r^(α−1) + m^b + 1)
and H ≥ r^α/C − C(m^β + 1).

Assumption 2.5 additionally assumes (H3), a finite right flux limit for
a.e. x and all p with joint continuity through zero. For one τ ∈ [0,1],
put a = α(1 + τ/β). Require ‖DₚH‖ ≤ C(1/m + 1/m^τ)r^(a−1) +
C(m^b + 1/m) and H ≥ r^a/[C(m^τ + 1)] − C(m^β + 1).

Assumption 2.6 requires one continuous real f(p,m) on ℝᵈ × (0,∞),
independent of x, bounding ‖DₚH‖ from above, and
H ≥ r^α/C − C(m^β + 1).

These are separate existential conditions (lines 457–486). Monotonicity
is imposed alongside each in the main theorems.

## Files compared

In `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Exact.lean:123–162`
I checked the definitions in `StationaryMFGExact` against the note and
the matching block in
`examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean`.
The definition blocks agree.

## Binders and fields

Repeated parameters are listed once. Constructor arguments are the
listed fields, including inherited records where present.

| Binder or hypothesis | Classification |
| --- | --- |
| d, the common natural dimension | standing |
| i, coordinate of the half-open unit cell | standing |
| Spatial variable x on the unit cell, integrated or quantified a.e. where indicated | standing |
| H, scalar Hamiltonian | source |
| DpH, momentum gradient | source |
| Total function values outside the positive-density input domain | typing |
| p in the limiting flux | source |
| m in the flux formula | source |
| s tending to zero through positive values in flux | source |
| Extension of the flux to negative inputs | typing |
| CongestionGrowth.toFluxLimit, inherited (H3) | source |
| FluxLimit.exists_limit, a.e. x | source |
| p, every momentum at each such x | source |
| L, finite vector depending on x and p | source |
| m tending to zero through positive values | source |
| FluxLimit.continuous_flux, a.e. x jointly on m ≥ 0 | source |
| pm, pair for continuity on the closed half-space | typing |
| C, common bound constant | source |
| α, momentum exponent | source |
| β, density exponent | source |
| τ, congestion parameter | source |
| q, vector argument of euclNorm | standing |
| i, summation coordinate in euclNorm | standing |
| PowerGrowth.C_pos | source |
| PowerGrowth.one_lt_α | source |
| PowerGrowth.β_pos | source |
| PowerGrowth.upper, a.e. x at momentum zero | source |
| PowerGrowth.upper density m | source |
| PowerGrowth.upper requires m > 0 | source |
| PowerGrowth.gradient_upper, Euclidean derivative bound | source |
| PowerGrowth.gradient_upper momentum p | source |
| PowerGrowth.gradient_upper density m | source |
| PowerGrowth.gradient_upper requires m > 0 | source |
| PowerGrowth.lower, coercive estimate a.e. x | source |
| PowerGrowth.lower momentum p | source |
| PowerGrowth.lower density m | source |
| PowerGrowth.lower requires m > 0 | source |
| CongestionGrowth.C_pos | source |
| CongestionGrowth.one_lt_α | source |
| CongestionGrowth.β_pos | source |
| CongestionGrowth.τ_mem, closed interval [0,1] | source |
| CongestionGrowth.upper, a.e. x at momentum zero | source |
| CongestionGrowth.upper density m | source |
| CongestionGrowth.upper requires m > 0 | source |
| CongestionGrowth.gradient_upper, Euclidean derivative bound | source |
| CongestionGrowth.gradient_upper momentum p | source |
| CongestionGrowth.gradient_upper density m | source |
| CongestionGrowth.gradient_upper requires m > 0 | source |
| CongestionGrowth.lower, coercive estimate a.e. x | source |
| CongestionGrowth.lower momentum p | source |
| CongestionGrowth.lower density m | source |
| CongestionGrowth.lower requires m > 0 | source |
| WeakGrowth.C_pos | source |
| WeakGrowth.one_lt_α | source |
| WeakGrowth.β_pos | source |
| WeakGrowth.upper, a.e. x at momentum zero | source |
| WeakGrowth.upper density m | source |
| WeakGrowth.upper requires m > 0 | source |
| WeakGrowth.gradient_upper, Euclidean derivative bound | source |
| f, a single majorant independent of x | source |
| Continuity of f on positive densities | source |
| pm, argument pair for continuity of f | typing |
| WeakGrowth.gradient_upper momentum p | source |
| WeakGrowth.gradient_upper density m | source |
| WeakGrowth.gradient_upper requires m > 0 | source |
| WeakGrowth.lower, coercive estimate a.e. x | source |
| WeakGrowth.lower momentum p | source |
| WeakGrowth.lower density m | source |
| WeakGrowth.lower requires m > 0 | source |

## Comparison

Verdict: PASS

The note transcribes the bounds (2.2)–(2.10) and explains their
factorization. Each structure is the growth part at **given** constants.
Assumption 2.4, 2.5 or 2.6 is recovered by adding (H1) and existentially
quantifying the constants in their ranges. Each theorem supplies (H1)
through `hmon`. The docstrings correctly call the structures bounds.

- **Body — pass.** All three upper fields evaluate at p = 0 with
  coefficient −1/C. `PowerGrowth` uses α−1 and β−β/α in the derivative
  estimate. Its lower field and that of `WeakGrowth` use α and subtract
  C(m^β+1). `CongestionGrowth` inherits both flux fields. It uses
  a−1 on the gradient, the sum of reciprocals times that power, and
  the separate C(m^b+1/m). Its lower coefficient divides by m^τ+1,
  with exponent a on the momentum. Both τ = 0 and τ = 1 are included.
  `WeakGrowth` puts ∃f before a.e. x. The author confirmation in
  `FGU-UNIFORM-BOUND` agrees with line 1963, where bounded tests away
  from zero give an essential bound on DₚH. A different f for each x
  would not justify that step.
- **Carrier — pass.** All constants are real. The explicit square root
  of the sum of squares is used on both vectors. Total f restricted by
  `ContinuousOn` allows any continuous majorant on the open domain.
- **Representatives — pass.** Intersect the finitely many full-measure
  spatial sets. Every estimate then holds for all required parameters.
  Edits on a common spatial null set or outside the cell are harmless.
  Product-a.e. equality alone cannot replace pointwise fibre bounds.
  Under (H1), continuity upgrades a.e. fibre equality to equality.
- **Characterization — pass in the stated factorization.** Each constructor
  uses just the listed fields. The separate upper bound needs no p binder
  because it is independent of p and momentum space contains zero.
  Conversely the three displayed bounds give the corresponding fields,
  with (H3) additionally required for congestion. The bounds alone do
  not assert that DₚH is a derivative.
- **Choice — pass.** No f is selected as output. For congestion the
  right limit exists by the parent field and is unique. All denominators
  are positive. At p = 0 the momentum powers have positive exponents,
  and even at τ = 0 the base m is positive. No default derivative or
  integral is used.

For H = ‖p‖²/2 − m take DₚH = p, C = 2, α = 2, β = 1.
Then −m ≤ 2−m/2, the power lower bound is weaker than H, and
‖p‖ ≤ 2(‖p‖+√m+1). Take τ = 0 for congestion, where the lower
coefficient becomes 1/4, the derivative bound dominates ‖p‖ and
J = mp extends by zero. Take f(p,m) = ‖p‖ for weak growth.
These examples test all three readable hypotheses without assuming
any existence theorem.

## Mechanical checks and common traps

`mfg.py coherence` reported no argument-free Prop in this statement’s
closure. It printed no warning for this note. The
out-of-date ledger is a separate repository check.

There is no compact-support or density argument. All vectors are
finite-dimensional. No identification of the dual of L∞ with L¹ or
weak compactness from mere L¹ boundedness is used.
