# Fidelity audit of FGU-Exact-Monotone-Hamiltonian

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

See lines 379–381 and 417–430. Neither boundary regularity nor strict
monotonicity nor growth occurs in (2.1).

## Files compared

In `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Exact.lean:81–99`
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

## Comparison

Verdict: PASS

The note spells out the differentiability implicit in (H1). The author’s
Lebesgue reading is recorded in `paper_registry/FerreiraGomesUcer2025.toml`
under `FGU-BOREL`. The paper makes no separate measurability demand on DₚH
and no demand at m = 0 here.

- **Body — pass.** `aemeasurable_H` uses the product of restricted spatial
  volume and volume restricted to positive density in the parameter space.
  For real-valued functions this is agreement a.e. with a Borel map,
  equivalently measurability for the completion. Both `ContinuousOn` fields
  concern the full pair (p,m). In `gradient_H`, the linear map on h is
  ∑ᵢ DₚHᵢ hᵢ. `HasFDerivAt` proves differentiability at every required p.
  The inherited record and `monotone` reproduce the sign, the two distinct
  density factors and the order p₁ − p₂ of (2.1).
- **Carrier — pass.** Total real and finite-vector maps suffice. Arbitrary
  extensions outside the cell or to nonpositive density are invisible.
  Equivalent finite-dimensional norms give the same Fréchet derivative.
- **Representatives — pass.** There are only finitely many spatial
  exceptional sets to unite. Every parameter is quantified inside each
  a.e. clause. For two admissible H equal product-a.e., Fubini gives
  equality a.e. in the parameters at almost every x. Continuity and full
  support on the open domain give equality everywhere on those fibres,
  then equality of derivatives. Arbitrary product-null edits may destroy
  continuity and thus need not remain admissible.
- **Characterization — pass.** Conversely, the paper’s gradient gives
  precisely the displayed sum by evaluating on the coordinate basis.
  Separate a.e. fields therefore recover (H1) and the one common full
  measure set required in 2.2. The constructors add no other data.
- **Choice — pass.** Derivative uniqueness precludes an unrelated DₚH or
  a default zero at a singularity. There is no integral or division.

For H = ‖p‖²/2 − m and DₚH = p the pairing equals
(m₁−m₂)² + (m₁+m₂)‖p₁−p₂‖²/2. In contrast H = m fails with equal
momenta and unequal densities. The fields state the actual monotonicity
test in readable coordinates, with no strictness or growth strengthening.

## Mechanical checks and common traps

`mfg.py coherence` reported no argument-free Prop in this statement’s
closure. It printed no warning for this note. The
out-of-date ledger is a separate repository check.

There is no compact-support or density argument. All vectors are
finite-dimensional. No identification of the dual of L∞ with L¹ or
weak compactness from mere L¹ boundedness is used.
