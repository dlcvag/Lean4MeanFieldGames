# AG-Dense-Energy-Density — fidelity comparison

## Premises and quantifiers from the source

`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`

At lines 362–391, 406–414, 510–526, 579–580 and 588–609 the setting is planar,
with e(θ) = (cos θ, sin θ), a⁻ = max(−a,0), unit density and divergence-free
velocity D⊥ψ = (ψ_y, −ψ_x). The ambient domain is bounded, simply connected
and Lipschitz. The symmetric matrix norm is Frobenius.

Lines 641–717 take every ψ ∈ C² on the closure and every interior point.
Write a = ψ_xx, b = ψ_xy and c = ψ_yy there. E(D⊥ψ) has diagonal b, −b
and both off-diagonals (c − a)/2. Its eigenvalues are ±λ for
λ = √(b² + (a − c)²/4), including the repeated zero. Integrating the negative
part of its directional quadratic form over a full turn gives
2λ = ‖(2b,a − c)‖₂. Equivalently its Frobenius norm is that length divided
by √2. These pointwise identities have no boundary or flux hypothesis on the
three numbers. Any real triple occurs for the quadratic (ax² + 2bxy + cy²)/2.

## Binders and hypotheses

Each theorem quantifies its own three real numbers. There are no assumptions
on sign, rank, distinct roots, or regularity of another object.

| Binder or hypothesis | Classification |
| --- | --- |
| `charpoly_symVelGrad` · `h₁₁ : ℝ` for a | source |
| `charpoly_symVelGrad` · `h₁₂ : ℝ` for b | source |
| `charpoly_symVelGrad` · `h₂₂ : ℝ` for c | source |
| `collisionIntegral_symVelGrad` · `h₁₁ : ℝ` for a | source |
| `collisionIntegral_symVelGrad` · `h₁₂ : ℝ` for b | source |
| `collisionIntegral_symVelGrad` · `h₂₂ : ℝ` for c | source |
| `sum_sq_symVelGrad` · `h₁₁ : ℝ` for a | source |
| `sum_sq_symVelGrad` · `h₁₂ : ℝ` for b | source |
| `sum_sq_symVelGrad` · `h₂₂ : ℝ` for c | source |
| `collisionIntegral` · θ over 0 to 2π | standing |
| `sum_sq_symVelGrad` · i in Fin 2 | typing |
| `sum_sq_symVelGrad` · j in Fin 2 | typing |

Verdict: PASS

The note isolates the three algebraic identities in the paper. All three are
present in the challenge and solution, with the same Hessian entries and no
extra hypotheses.

## Source against note

Lines 641–660 specify the matrix, 661–673 the roots and 674–685 the angular
integral. Lines 699–717 give the equivalent energy formulas. The sum of
squares is the pointwise calculation underlying the unnumbered Frobenius
display at 713–717 and the coefficient in the BD identity at 915–920.
The latter concerns measures and is context only. For citation precision,
(4.3)–(4.5) give the numbered energy and operator displays. The note's range
through (4.6) also includes the lifting assumption at line 729.

The quadratic in the premises is smooth even on the closure of a disk and
realizes every triple. Its rotated gradient is incompressible. Thus the
numeric quantifiers describe exactly the possible pointwise data. The note
expressly assigns differentiation of an actual stream and integration over
space to a separate result. There is no claim here of a finite spatial energy
for every smooth function on an open set.

## Note against Lean

I compared the statements in
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:464–478` against
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/CollisionIntegral.lean:253–277`.
The source files and the current export agree on the signatures. The challenge
definitions used here match those in
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean`.

* `charpoly_symVelGrad` factors the monic real characteristic polynomial.
  Trace zero and determinant −b² − (a − c)²/4 give X² − λ². The polynomial
  embedding `C` and the nonnegative square root specify both roots with
  multiplicity, including λ = 0.
* `collisionIntegral_symVelGrad` gives √(4b² + (a − c)²), exactly 2λ.
  A rotation reduces the form to λ cos(2θ), whose negative part integrates
  to 2λ on a full turn. This also covers the zero matrix.
* `sum_sq_symVelGrad` counts both equal off-diagonals. The sum is
  2b² + (a − c)²/2, exactly half the squared length of (2b,a − c).
  Nonnegativity makes the squared and unsquared formulations equivalent.

## Definitions and failure checks

* **Body.** Challenge lines 76–87 give (cos θ, sin θ), the negative part
  `max (−q) 0` of the matrix quadratic form, and the correct off-diagonal
  (c − a)/2. The sign matters even though the three invariants are even in it.
* **Carrier.** Real 2 by 2 matrices, real polynomials, and a real interval
  integral suffice. The explicit sum implements the Frobenius convention.
* **Representatives.** These are actual numbers and finite arrays. No
  quotient or extension of a derivative is used.
* **Characterization.** The factorization, exact angular integral and exact
  Frobenius identity give all three claims. No estimate replaces an equality.
* **Choice and junk values.** There is no chosen eigenbasis in the conclusion.
  The angular integrand is continuous on a compact interval, the radicands
  are nonnegative and all divisors are positive constants.
* **Nonvacuity and dependencies.** With (a,b,c) = (0,1,0) the outputs are
  X² − 1, 2 and 2. At (1,0,1) they are X², 0 and 0. No free constant or
  existential witness occurs. The formulas use only the displayed triple.
* **Readability and traps.** Each entry has a direct Hessian interpretation.
  There is no support condition, abstract vector target, duality argument
  or weak L¹ subsequence assumption. `mfg.py coherence` gave no finding for
  this note and no zero-argument proposition occurs in the three closures.
