# Fidelity audit of FGU-Exact-Extended-Hamiltonian-Limit

## Premises from the source

Checked `ferreiraSolvingMeanFieldGames2025` in the bibliography against
`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`
(registry SHA-256 matched) and the companion PDF for numbering.
Problem 1.1 and §2.1 fix an arbitrary natural dimension d, periodic space
Tᵈ with Lebesgue dx, real scalar fields and Euclidean momenta. Derivatives
of Sobolev functions are weak derivatives. Measurable fields are considered up to spatial null sets.

(H1) requires a measurable real H on Tᵈ × ℝᵈ × (0,∞).
For almost every x, for every p and m > 0, the momentum derivative exists,
and H and DₚH are jointly continuous in (p,m) on this open domain. Assumption 2.2
also requires, off one spatial null set, for every pair (p₁,m₁),(p₂,m₂)
with both densities positive,
(H₂ − H₁)(m₁ − m₂) + (m₁DₚH₁ − m₂DₚH₂)·(p₁ − p₂) ≥ 0,
where subscripts index the two evaluations.

Remark 2.3, lines 432–438, gives, for a.e. x and then every p,
lim as m ↓ 0 of H(x,p,m) = sup over positive m of H(x,p,m), possibly +∞.
There is no growth, potential, flux limit or finiteness assumption.

## Files compared

In `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Exact.lean:31–196`
I checked the definitions in `StationaryMFGExact` against the note and
the matching block in
`examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean`.
The definition blocks agree. The challenge configuration names this
target and `Papers.FerreiraGomesUcer2025.Exact.Main` as solution module.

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
| hmon, HypothesisMonotone H DpH | source |
| HypothesisMonotone.toRegularityH, inherited (H1) | source |
| RegularityH.aemeasurable_H, joint measurability on the stated product | source |
| RegularityH.continuous_H, a.e. x, jointly on positive densities | source |
| RegularityH.gradient_H, derivative at all positive-density inputs for a.e. x | source |
| RegularityH.continuous_DpH, joint continuity for a.e. x | source |
| xpm, uncurried input for the product measure | typing |
| pm, pair used by ContinuousOn and the domain restriction | typing |
| p, arbitrary momentum in gradient_H | source |
| m, arbitrary density in gradient_H | source |
| 0 < m in gradient_H | source |
| q, variable differentiated at p | source |
| i, coordinate of the derivative covector | standing |
| HypothesisMonotone.monotone, (2.1) for a.e. x | source |
| p₁ | source |
| m₁ | source |
| p₂ | source |
| m₂ | source |
| 0 < m₁ | source |
| 0 < m₂ | source |
| m approaching zero through positive reals in the conclusion | source |
| p at the extension, arbitrary after x | source |
| m, evaluation density, fixed at zero in the conclusion | source |
| s approaching 0 from above | source |
| L in ℝ ∪ {+∞}, candidate Hamiltonian limit | source |

## Comparison

Verdict: PASS

The note singles out the (H2) consequence of Remark 2.3 and explicitly
sets aside the separate convexity and semicontinuity assertions. It
does not claim the whole remark. `tendsto_extendedH` in
`examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Exact/ZeroDensity.lean:44` agrees with the challenge at line 208.
The spatial a.e. binder encloses every p. There is no positive-dimension
instance, no growth, no test solution and no assumed existence of a limit.

**Limit and dependency check.** At each good x fix p. Set both momenta
equal. For 0 < s < t the pairing gives (H(t)−H(s))(s−t) ≥ 0,
so H(s) ≥ H(t). Its nonempty range contains H(1). If bounded above,
every threshold below its real supremum is exceeded at some t and
thereafter for all smaller s. Otherwise this works for every finite
threshold, giving +∞. This proves convergence along `𝓝[>] 0` into
`WithTop ℝ`. The limit depends only on the positive H fibre at x,p,
with no free constant, growth witness or arbitrary choice of DₚH.

**Vacuity and choice.** The filter is nontrivial. The epsilon in
`extendedH` is total. Existence makes its value a limit, and
Hausdorff uniqueness forces that value. A default could not by itself
prove the asserted convergence. H = −m and H = 1/m on positive densities
with DₚH = 0 both satisfy the hypotheses, giving respectively zero and
+∞. A decreasing fibre cannot escape to −∞ at this end. No integral,
division at zero or default derivative enters. Spatial null edits uniform
in p,m do not affect the result. The explicit pairing, right filter
and target make this a readable assertion of the actual boundary limit.

## Mechanical checks and common traps

`mfg.py coherence` reported no argument-free Prop in this statement’s
closure. It warned that this theorem is proved while task
`FGU-LEBESGUE-COROLLARY` remains open. It also flagged that the task
points to `FGU-Exact-Theorem-Simple-Power-Growth` instead of this note.
These are task-record issues and supply no mathematical hypothesis. The
out-of-date ledger is a separate repository check.

There is no compact-support or density argument. All vectors are
finite-dimensional. No identification of the dual of L∞ with L¹ or
weak compactness from mere L¹ boundedness is used.
