# AG-Kernel-Lemma · Lemma 4.1

## Premises and quantifiers from the source

I used `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`
(the copy matching the registry SHA-256, beginning `c493b0e2`).

Lines 362–364 give the usual bounded simply connected Lipschitz planar setting.
The lemma itself (773–783) specifies connected Ω and **u ∈ W¹,¹(Ω)** in this
copy. On the open planar domain suppose TD²u = (2uₓᵧ, uₓₓ−uᵧᵧ) vanishes in
distributions (698–703), with no boundary condition, flux or lifting.
For each such Ω and u there are four real constants α, β, γ, δ, independent of
the point, with u(x,y) = α(x²+y²)/2 + βx + γy + δ almost everywhere on Ω.

The registry also reports a 21 December revision with u ∈ L¹_loc(Ω).
The archived statement above and that broader scope must be distinguished.
Indeed lines 784–833 use only distributions. Commuting derivatives kills all
third derivatives, so the common pure second derivative is constant on a
connected open set. Subtract α times the squared radius divided by two.
Each first derivative is now constant, and subtracting the linear part leaves
a constant distribution. Local integrability suffices to recover equality
almost everywhere, without global integrability or boundary regularity.

**Revision check.** I also located the authors' revised `main_lipschitz_final.tex`
in the AshrafyanGomes2026 Palomar source bundle, SHA-256
`70a5d998a3a075ee0555b01636b68217e134234b85bba8393d90619044926156`.
At 781–792, `lem:dense_distributional_kernel` explicitly quantifies over
open connected Ω ⊆ ℝ² and locally integrable u, with exactly the same equation
and four-constant conclusion. This is the version identified in
`docs/SPEC_CHANGES.md:1674–1686`. The table uses that text for the revised
hypotheses. The older lines in the registry belong to the archived copy.

## Binder check

| Binder or hypothesis | Classification |
|---|---|
| Ω, a planar set | source |
| hΩ, IsOpen Ω | source |
| hc, IsConnected Ω | source |
| u, a real-valued function represented on the plane | source |
| hu, LocallyIntegrableOn u Ω for planar volume | source |
| h, TD2VanishesOn Ω u | source |
| Every scalar test function φ in h | source |
| IsTestFn Ω φ | source |
| Test smoothness, ContDiff ℝ ∞ φ | standing |
| HasCompactSupport φ | standing |
| tsupport φ ⊆ Ω | standing |
| Vanishing pairing with ∂xy φ | source |
| Vanishing pairing with (∂xx − ∂yy)φ | source |
| Some real α, common pure second derivative | source |
| Some real β, x coefficient | source |
| Some real γ, y coefficient | source |
| Some real δ, constant term | source |
| p, almost every point for volume restricted to Ω | source |

## Source, note and Lean

The note distinguishes the two versions and states the revised one. Its
mollification argument differs from the distributional proof, with unchanged
premises. In
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:388–391`
and `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/KernelLemma.lean:172–176`,
`CrowdCollision.eq_kernelPoly_of_TD2VanishesOn_loc` has the same signature.
The W¹,¹ statement immediately above it in the solution is a separate
specialization. The target does not ask for a weak gradient or any global
bound. The four witnesses may depend on Ω and u alone, and precede the
a.e. equality. They cannot change with the test function, ball or point.
On a nonempty open set the polynomial is even unique, since agreement a.e.
of two continuous polynomials there forces agreement on a ball.

## Definitions and failure checks

- **Carrier.** `IsConnected` includes nonemptiness, the usual domain
  convention. It requires no simple connectivity. If the empty set is
  included by a different convention, the equality there holds with four
  zeros. In Mathlib, `LocallyIntegrableOn` checks neighbourhoods within Ω
  at points of Ω only. This avoids imposing integrability at boundary
  points or at infinity. The ambient function can be extended arbitrarily
  outside Ω. The product topology and measure give the usual planar ones.
- **Body.** Challenge lines 85–88, 104–105 and 128–134 match
  `Spec/Definitions.lean:79–82,101–102,125–131` in the solution.
  `kernelPoly` uses α/2 on both squares, β on the first coordinate and γ
  on the second. There is no cross term. In `TD2VanishesOn` the two
  distributional derivatives have positive test sign after two integrations
  by parts. The omitted factor 2 in a zero equation is invertible over ℝ.
- **Characterization.** Taking test fields (φ,0) and (0,φ) in the source
  pairing at 1111–1122 gives the two equations separately. Linearity gives
  the converse for arbitrary test pairs. The definition of `IsTestFn`
  requires both compact support and containment of the closed support in Ω.
  Conversely every smooth compactly supported test in Ω extends smoothly
  by zero. No test reaching the boundary is admitted.
- **Representatives, integrability and choice.** Only smooth tests are
  differentiated with `fderiv`. Their derivatives are bounded and supported
  inside the same compact set. A finite subcover gives integrability of u
  there, so neither integral can vanish by the nonintegrable fallback.
  Changing u on an Ω-null set preserves local integrability, both pairings
  and the conclusion. No pointwise value of a Sobolev representative or
  arbitrary choice of a polynomial is built into the definitions.
- **Nonvacuity.** On ℝ² the function u(x,y) = x²+y² is locally integrable
  and outside global L¹. Its pure second derivatives are both 2 and its
  mixed derivative is zero. It gives (2,0,0,0), even after changing u at
  the origin. `KernelDisk.lean:60` proves vanishing for kernel polynomials.
  By contrast xy fails the mixed test, and x² fails the pure-difference test,
  as seen with a bump of nonzero integral. On disjoint open disks, different
  constants would prevent one global polynomial, explaining connectedness.
- **Readability and warnings.** This is the global a.e. classification in
  ordinary distributional language. No general vector target, duality
  identification or extraction from an L¹ bound is involved.
  `mfg.py coherence` reported no warning for this theorem, including no
  argument-free proposition.

Verdict: PASS

The locally integrable statement matches the verified revision and includes
the archived Sobolev case. Both distributional constraints and a single
global polynomial are present.
