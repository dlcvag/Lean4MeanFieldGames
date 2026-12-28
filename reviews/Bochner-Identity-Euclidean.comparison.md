# Fidelity comparison: Bochner-Identity-Euclidean

Source premises reconstructed before reading the note body, Lean, or challenge (2026-11-24, codex).

The source GPV is Gomes, Pimentel and Voskanyan, Regularity Theory for Mean-Field Game Systems (2016), literature/books/GomesPimentelVoskanyan2016.pdf, section 3.3, printed pp. 25-26; I read and visually checked the computation (3.19) on p. 26. The computation starts with a C^3 real-valued u on the flat torus T^d and v = |Du|^2. The first equality in (3.19) is -Delta v = -2 sum_(i,j) u_ij^2 - 2 sum_i u_i Delta u_i. It is the product rule and commuting third derivatives; the stationary HJ equation and C^1 potential are used only for the second equality. Therefore the geometric identity applies to every C^3 function, independently of any PDE, and at every point. In positive-sign notation it is Delta |Du|^2 = 2 |D^2 u|_F^2 + 2 Du dot D(Delta u). The source's later integral estimates and p > 1 are irrelevant to this equality. Local Euclidean generality is not the literal periodic source domain and needs a proof sketch. There are no existential witnesses, estimated constants or division by variable quantities.

Verdict: PASS

The note and independent challenge state the full local Euclidean identity with the correct Hessian norm and factor 2. The first equality of GPV (3.19) is its source. The Fidelity paragraph's description of the source as C^infinity is inaccurate: the actual passage assumes C^3 u and C^1 V. The formal statement already uses the correct C^3 order, and no mathematical restriction is hidden by that provenance error.

## Binders and hypotheses

Every parameter is universally quantified. There is no project-defined structure or bundle in the statement.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | plan.md section 14: finite-dimensional Euclidean calculus, including d=0; independent proof below. |
| `u : EuclideanSpace ℝ (Fin d) → ℝ` | ruled | plan.md section 14: local Euclidean formulation of the flat-torus calculation, with the HJ assumption removed because it is not used in the first equality; proof below. |
| `x : EuclideanSpace ℝ (Fin d)` | source | Arbitrary evaluation point. |
| `hu : ContDiffAt ℝ 3 u x` | ruled | plan.md section 14: local C^3 hypothesis replacing globally C^3 on the periodic domain; locality established below. |
| `y` in `fun y => ‖gradient u y‖ ^ 2` | typing | Function argument for v=|Du|^2. |
| `i : Fin d` | standing | Standard coordinate index for the Hessian norm. |
| `j : Fin d` | standing | Second standard coordinate index. |

## Source against note and note against Lean

Checked `lean/PDEBase/HamiltonJacobi/BochnerIdentity.lean:231` and `Challenges/PDEBase/HamiltonJacobi/BochnerIdentity.lean:34`. The quantified types, smoothness order, summation ranges, coefficients and conclusion coincide. The challenge depends on Mathlib alone. The note states the pointwise identity, not Lemma 3.10's integral inequalities or Theorem 3.11's Sobolev bound. Its Fidelity section clearly identifies that narrower subject. The identity itself appears in the source, so this is not an auxiliary lemma passed off as a larger estimate or a source-free project lemma.

Independent proof sketch validating the section 14 generalization: let u_j = partial_j u. Finite-dimensional Parseval gives |Du|^2 = sum_j u_j^2. The product rule yields Delta(u_j^2) = 2 sum_i (partial_i u_j)^2 + 2 u_j sum_i partial_i partial_i u_j. Continuous third partial derivatives commute, so sum_i partial_i partial_i u_j = partial_j(Delta u). Sum in j. The second sum is exactly 2 Du dot D(Delta u), and the first is 2 times the squared Frobenius norm. Only a C^3 neighbourhood of x is used; neither the PDE, the potential V, periodicity, integrability nor an ambient compact domain is used. The explicit local Euclidean model is useful for HJ gradient estimates and periodic lifts. For d=0 all terms vanish, so the extension to all natural dimensions is valid.

There are no conclusion witnesses or estimated constants. The coefficient 2 is fixed independently of d, u and x. The Hessian is evaluated on the standard orthonormal basis; changing orthonormal basis leaves its Frobenius norm invariant. No unnoticed operator-norm/Hilbert-Schmidt-norm substitution occurs.

## Definitions and failure modes

Definition body: PASS. Mathlib gradient is the Riesz representative of the derivative, its Laplacian is the trace of second derivatives, and the displayed double sum is the Hessian Frobenius norm squared. Carrier/type: PASS, real Euclidean space with the inner-product norm. Representative independence: PASS, genuine functions, no quotient. Characterization: PASS, ordinary Euclidean differential operators. Arbitrary choice: PASS under hu, by uniqueness of the derivatives and the Riesz representative.

The finite-order `ContDiffAt` definition supplies a C^3 neighbourhood, not merely existence of three unrelated derivative values. Therefore Du is C^2, |Du|^2 is C^2 and Delta u is C^1 at x. All `fderiv`, gradient and Laplacian terms are genuine. There are no integrals or variable denominators. At u(y)=y^2 in dimension one the identity is 8=2*4+0. At u(y)=y^3 it is 108x^2=72x^2+36x^2, which also checks the third-derivative term. Constant functions give satisfiable hypotheses in every dimension. No hidden target-space assumption, compact-support convention, L-infinity dual identification or weak compactness inference occurs.

## Mechanical warnings and audit scope

The read-only `python3 tools/mfg.py coherence` emitted no warning for this theorem or a zero-argument Prop in its closure. It failed on stale generated book/status editions and printed unrelated GPSM task warnings plus the global upstream-coverage notice; those are not passing global gates. No build was performed for this source/signature audit. No other comparison was consulted before this file was written.
