# AG-Collision-Integral-Closed-Form · Proposition 3.2

## Premises and quantifiers from the source

I used `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`
(the copy matching the registry SHA-256, beginning `c493b0e2`).

Lines 382–392 and 508–527 quantify over **every** real symmetric 2 × 2
matrix A. Write λ₁ ≥ λ₂ for its two eigenvalues counted with multiplicity,
e(θ) = (cos θ, sin θ) and t⁻ = max(−t,0). The integral over one full turn
of (eᵀAe)⁻ depends only on that ordered pair. It equals zero for λ₂ ≥ 0,
−π(λ₁+λ₂) for λ₁ ≤ 0, and
2√(−λ₁λ₂) − (λ₁+λ₂) arccos((λ₁+λ₂)/(λ₁−λ₂)) for λ₁ > 0 > λ₂.
The first two prescriptions agree on the zero pair. No eigenbasis is given
as input. The surrounding flow assumptions supply an application, with no
restriction on A in the proposition. Tracelessness is a later special case
(lines 579–581). There is no adjustable constant.

## Binder check

| Binder or hypothesis | Classification |
|---|---|
| A, a real matrix indexed by Fin 2 in both directions | source |
| hA, A.IsSymm | source |
| B, every real 2 × 2 comparison matrix | source |
| B.IsSymm | source |
| A.charpoly = B.charpoly | source |
| l₁, the larger real root | source |
| l₂, the smaller real root | source |
| l₂ ≤ l₁, including equality | source |
| A.charpoly = (X − C l₁)(X − C l₂) | source |
| First implication, 0 ≤ l₂ | source |
| Second implication, l₁ ≤ 0 | source |
| Third implication, l₂ < 0 | source |
| Third implication, 0 < l₁ | source |
| θ, angular integration variable over one turn | standing |

## Source, note and Lean

The note cites `prop:collision_integral` at 510–577. I checked the definition,
three branches and the invariance argument there, also the unchanged statement
at 514–531 of the revision. Equality of characteristic polynomials expresses
dependence only on the unordered spectrum with multiplicities, or equivalently
the ordered real pair. Symmetry gives real roots. More explicitly, for entries
a, b, b, d the discriminant is (a−d)²+4b² ≥ 0. Every such matrix therefore
admits the ordered factorization, even for a repeated eigenvalue. Specifying
both factors prevents reusing a simple root twice.

`CrowdCollision.collisionIntegral_closedForm` in
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:371–378`
has the same signature in
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean:53–64`.
It concludes the equality for every symmetric B with the same characteristic
polynomial, then all three implications for every correctly factored pair.
In the joined target the order hypothesis scopes over **all three** cases.
The note's Fidelity remark about deriving order from mixed signs describes
why that premise is redundant there. The separate mixed-sign lemma at
`CollisionIntegral.lean:216` needs only the signs and factorization in
addition to symmetry. The Statement gives the common order correctly.
There is no existential choice of roots that could omit a branch, no free
normalization, and no constant depending on a diagonalizer.

One sentence outside the Statement needs care. The application at
`vault/Papers/AshrafyanGomes2026/AG-Collision-Integral-Closed-Form.md:22`
should refer to the **symmetric** velocity gradient, as in source lines
489–497. For example, the shear v(x,y) = (2y,0) and the zero field both
have two zero eigenvalues of Dv. The shear's symmetric part has eigenvalues
1 and −1, giving I = 2, whereas the zero field gives I = 0. The note's
Statement and both Lean signatures explicitly require symmetry.

## Definitions and failure checks

- **Body and carrier.** Challenge lines 74–80 match
  `Spec/Definitions.lean:63–69` in the solution. `unitVec` is the pair of
  trigonometric coordinates indexed by Fin 2. Matrix-vector multiplication
  followed by the real dot product and max with zero after negation is
  precisely the paper's negative part. Integration uses dθ, without a
  probability normalization or density factor.
- **Representatives and choice.** These are actual finite matrices and
  functions. The definition has no chosen eigenbasis, ordering convention
  beyond the displayed inequality, or quotient representative. The endpoints
  of the angular interval differ by a null set under either convention.
- **Characterization.** Orthogonal changes shift or reflect the angle, leaving
  the full-turn integral fixed. In diagonal coordinates the form is
  c+d cos(2θ), with c = (l₁+l₂)/2 and d = (l₁−l₂)/2. The semidefinite
  cases integrate to 0 and −2πc. In the mixed case the negative arc for
  t = 2θ starts at arccos(−c/d) and ends at 2π minus that angle in each
  period. Integration gives 2√(d²−c²) − 2c arccos(c/d), exactly the stated
  expression since d²−c² = −l₁l₂. This checks the sign and factor of two.
- **Junk and endpoints.** The integrand is continuous on a finite interval.
  In the only branch using division, l₁−l₂ > 0, the arccos argument is
  strictly between −1 and 1 and the radicand is positive. Both weak-sign
  implications at the zero matrix give zero. Rank-one boundary cases
  diag(1,0) and diag(0,−1) give 0 and π. The repeated pair of −Id gives
  2π. Both diag(1,−1) and the symmetric matrix with diagonal zero and
  off-diagonal entries 1 give 2, testing invariance with distinct matrices.
- **Scope and warnings.** The conditions are standard finite-dimensional
  spectral data. There is no hidden structure, test-function support,
  infinite-dimensional dual or compactness premise. `mfg.py coherence`
  gave no warning for this target and no argument-free proposition.

Verdict: PASS

The theorem evaluates every symmetric matrix, includes all boundary cases
and proves invariance in the same statement. Its root factorization is
equivalent to the source's eigenvalue convention.
