# Fidelity audit of FGU-Exact-Sobolev-Gradient

## Premises from the source

Checked `ferreiraSolvingMeanFieldGames2025` in the bibliography against
`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`
(registry SHA-256 matched) and the companion PDF for numbering.
Problem 1.1 and §2.1 fix an arbitrary natural dimension d, periodic space
Tᵈ with Lebesgue dx, real scalar fields and Euclidean momenta. Derivatives
of Sobolev functions are weak derivatives. Measurable fields are considered up to spatial null sets.

At lines 261–276, 286–303 and 367, u ∈ W¹,¹ and the bounded tests
v ∈ W¹,∞ have Sobolev derivatives. The paper uses the standard meaning
on the torus. For any integrable scalar u and integrable vector G this means
G = Du iff for each coordinate i and every smooth periodic scalar φ,
∫u ∂ᵢφ dx = −∫Gᵢφ dx. Tests range over all C∞ functions on Tᵈ,
without a support restriction in the interior of a cell.

## Files compared

In `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Exact.lean:57–74`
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
| SmoothPeriodic.toFun, real test field | standing |
| SmoothPeriodic.smooth, all finite orders | standing |
| SmoothPeriodic.periodic, pointwise integer invariance | standing |
| k, arbitrary integer translation | standing |
| x, every base point of translation | standing |
| i, translation coordinate | standing |
| φ, argument of SmoothPeriodic.gradient and toFun | standing |
| x, point of classical differentiation | standing |
| i, direction of differentiation | standing |
| p, Sobolev exponent in the stated range [1,∞] | standing |
| u, scalar field | standing |
| Du, proposed weak gradient | standing |
| HasSobolevGradient.function_memLp | standing |
| HasSobolevGradient.gradient_memLp | standing |
| i, every component in gradient_memLp | standing |
| HasSobolevGradient.integration_by_parts | standing |
| φ, each smooth periodic test in this identity | standing |
| i, each tested coordinate | standing |

## Comparison

Verdict: PASS

The paper names Sobolev spaces and derivatives. The note expands their
standard distributional meaning on the torus. It treats the full range
1 ≤ p ≤ ∞, including both the candidate and test exponents.

- **Body — pass.** `SmoothPeriodic.mk` takes a scalar function, smoothness
  of every finite order (the cast of the natural infinity into ℕ∞ω)
  and all integer periods. The projection `toFun` returns the function.
  `gradient` applies its derivative to the i-th basis vector.
  `HasSobolevGradient.mk` requires both function and component membership
  and exactly the negative sign in the note, for every test and index.
- **Carrier — pass on the stated range.** Componentwise membership and
  vector membership agree by the finite number of components, including
  at ∞. The Lean exponent type also accepts p < 1. The note explicitly
  excludes this from the characterization. At p = 1/2, for example,
  x ↦ 1/x on (0,1) belongs to Lᵖ but is not integrable. The structure
  alone is no safeguard below one. None of the four targets uses it there.
- **Representatives — pass.** Null changes preserve each membership and
  integral. Smooth lifts are pointwise functions, and continuous periodic
  lifts agreeing a.e. agree everywhere. A difference of gradients pairing
  to zero with every smooth test vanishes as a distribution, hence a.e.
- **Characterization — pass.** Smooth torus functions lift to precisely
  these tests and conversely descend by periodicity. The identities
  therefore give the torus distributional derivatives in both directions.
  On the circle the candidate u(x) = x on [0,1), Du = 1 fails with
  φ = 1. Testing only inside the open interval would miss the jump.
- **Choice — pass.** Smoothness guarantees genuine `fderiv` values.
  Test functions and first derivatives are bounded on the closed cell.
  Lᵖ embeds into L¹ on the unit cell for p ≥ 1, so both products are
  integrable even at the endpoints. No division or selection occurs.

The zero field with zero gradient works at every stated exponent. A
constant nonzero test is allowed. The formulas give the full weak
derivative criterion and expose its sign and test class directly.

## Mechanical checks and common traps

`mfg.py coherence` reported no argument-free Prop in this statement’s
closure. It printed no warning for this note. The
out-of-date ledger is a separate repository check.

Smooth periodic tests impose the torus condition directly. No support
claim is inferred from a restricted measure. All vectors are
finite-dimensional. No identification of the dual of L∞ with L¹ or
weak compactness from mere L¹ boundedness is used.
