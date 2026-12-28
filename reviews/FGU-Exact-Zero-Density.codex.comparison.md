# Fidelity audit of FGU-Exact-Zero-Density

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

§2.2, lines 374–414, leaves both maps undefined initially at zero.
For almost every x simultaneously for all p, (H2) takes the right limit of H
in ℝ ∪ {+∞}, and (H3) takes the finite vector right limit of mDₚH.
Each extension agrees with the original expression for m > 0. Only the
flux J must be jointly continuous in (p,m) up to and including m = 0.
Under Assumption 2.2, Remark 2.3 identifies the first limit with sup over m > 0.

The supremum description uses monotonicity in m. The literal (H2)
limit in isolation does not assert that identity.

## Files compared

In `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Exact.lean:104–120`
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
| p at the extension, arbitrary after x | source |
| m, evaluation density | source |
| s approaching 0 from above | source |
| L in ℝ ∪ {+∞}, candidate Hamiltonian limit | source |
| Nonpositive branch also supplies values for m < 0 | typing |
| Flux evaluation at p | source |
| Flux density m | source |
| s in the right limit of s DₚH | source |
| FluxLimit.exists_limit, a.e. x | source |
| p, every momentum at each such x | source |
| L, finite vector depending on x and p | source |
| m tending to zero through positive values | source |
| FluxLimit.continuous_flux, a.e. x jointly on m ≥ 0 | source |
| pm, pair for continuity on the closed half-space | typing |

## Comparison

Verdict: PASS

The note distinguishes the extensions from the assertion of existence.
The source only needs m ≥ 0. Extending the same boundary formula to
negative inputs is explicitly disclosed and has no mathematical effect
on the nonnegative domain.

- **Body — pass.** `extendedH` embeds the given value for positive m
  and uses `Classical.epsilon` on the right-limit predicate otherwise.
  `flux` takes the scalar multiple for positive m and `limUnder` of
  s DₚH for the same right filter otherwise. `FluxLimit` requires both a
  finite limit and joint continuity of this very flux on m ≥ 0. The two
  a.e. assertions intersect before p is chosen.
- **Carrier — pass.** `WithTop ℝ` admits +∞ only in addition to finite
  reals. The flux limit must belong to ℝᵈ. No derivative at zero is used.
- **Representatives — pass.** Agreement for all positive parameters off
  a single spatial null set preserves limits and the continuity assertion.
  A change on a sequence of densities approaching zero can alter a limit.
  This is why the input is a function, with continuous positive fibres
  under (H1), rather than an arbitrary product-a.e. class.
- **Characterization — pass.** On the source domain (H2) and (H3)
  determine exactly these functions. Conversely the two fields of
  `FluxLimit.mk` imply all of (H3), including continuity along paths
  varying p and m together. The limit theorem supplies (H2) under 2.2.
  Merely forming the term `extendedH` does not assert (H2).
- **Choice — pass on the specified domain.** The strict right filter is
  nontrivial and both targets are Hausdorff. Existence forces the selected
  value by uniqueness, also for +∞. See `Filter.Tendsto.limUnder_eq` in
  Mathlib. With no limit, the output is arbitrary as the note says.
  In particular one cannot infer (H3) from the mere presence of `flux`.

For H = ‖p‖²/(2m) at positive m, the limit is +∞ at nonzero p and
zero at p = 0. J = p extends continuously and need not vanish at zero
density. By contrast sDₚH = p/s has no finite limit for p ≠ 0 and fails
`exists_limit`. All divisions in these examples are on s or m positive.
The definitions clearly distinguish these cases without integrating a
default value or using a default derivative.

## Mechanical checks and common traps

`mfg.py coherence` reported no argument-free Prop in this statement’s
closure. It printed no warning for this note. The
out-of-date ledger is a separate repository check.

There is no compact-support or density argument. All vectors are
finite-dimensional. No identification of the dual of L∞ with L¹ or
weak compactness from mere L¹ boundedness is used.
