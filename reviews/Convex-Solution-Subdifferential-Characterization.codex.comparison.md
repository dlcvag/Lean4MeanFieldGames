# Characterization of solutions by lower slopes

## Premises reconstructed from Tran

In Tran, *Hamilton–Jacobi Equations*, the static equation on all of real Euclidean space is λu(x) + H(x,Du(x)) = 0. Fix a dimension n, a real λ ≥ 0 and a real-valued Hamiltonian on pairs of position and momentum vectors. For each R > 0, H is bounded and uniformly continuous on the whole x-space times the open momentum ball of radius R. For each position, H is convex in momentum. Given any real height M, all momenta of sufficiently large norm have H(x,p) ≥ M simultaneously for all positions x. These are the conditions at lines 1065–1078 of `literature/books/Tran2021/chapter2-HJ.tex`. The convention at lines 306–311 of `literature/books/Tran2021/chapter1-HJ.tex` defines Lip as the space of Lipschitz functions and imposes no value bound.

For every globally Lipschitz real function u on this space, being a viscosity solution is equivalent to λu(x) + H(x,p) = 0 for every point x and every p in its Fréchet subdifferential. Chapter 1, lines 393–406, defines these slopes by the lower first-order remainder inequality and identifies them with gradients of lower C¹ tests. Empty lower differentials at individual points are permitted. The conclusion concerns this same u and equation. See chapter 2, lines 1220–1231.

## Binder check

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, real Euclidean dimension with coordinates indexed by Fin n | standing |
| `K : NNReal`, a nonnegative witness for a global Lipschitz constant | typing |
| `lam : ℝ`, including negative values | ruled (plan.md section 14, weakest hypotheses in the concrete Euclidean setting) |
| `H`, real Hamiltonian evaluated at x and p | source |
| `u`, any real function on this space | source |
| `hH_bdd`, for every R > 0 some real M bounds the absolute value for every x and every p with ‖p‖ < R | standing |
| `hH_uc`, for every R > 0 uniform continuity on the whole position space times the open R-ball | standing |
| `hH_conv`, for every x, every pair of momenta and all nonnegative weights summing to one, Jensen’s inequality | standing |
| `hu : LipschitzWith K u`, the distance bound for every pair of points | source |
| `fun x r p => lam * r + H x p`, for position, scalar value and momentum, evaluated at r = u(x) | source |
| `IsStaticViscositySolution`, conjunction of the upper and lower tests below | source |
| Viscosity subsolution, all x in the whole space and every p in the relative upper differential at x must give residual ≤ 0 | source |
| Viscosity supersolution, all x in the whole space and every p in the relative lower differential at x must give residual ≥ 0 | source |
| Differential membership, each ε > 0 and all sufficiently near y satisfy the upper or lower first-order estimate for the indicated slope | standing |
| Right side, every x and every p in the ambient Fréchet lower differential at x | source |
| Ambient lower differential, every ε > 0 and all sufficiently small h give u(x) + p·h − ε‖h‖ ≤ u(x+h) | standing |

## Quantifiers inside the predicates

| Binder or hypothesis | Classification |
|---|---|
| R in `hH_bdd`, any real strip radius | standing |
| 0 < R in the strip boundedness condition | standing |
| M in strip boundedness, some real bound depending on the radius | standing |
| x in strip boundedness, any position in the whole space | standing |
| p in strip boundedness, any momentum | standing |
| ‖p‖ < R in strip boundedness, the open-ball condition | standing |
| abs(H(x,p)) ≤ M, with the same bound for all eligible x and p | standing |
| R in `hH_uc`, any real strip radius | standing |
| 0 < R in strip uniform continuity | standing |
| ε in strip uniform continuity, any real accuracy | standing |
| 0 < ε in strip uniform continuity | standing |
| δ in strip uniform continuity, some real distance threshold depending on R and ε | standing |
| 0 < δ in strip uniform continuity | standing |
| z in strip uniform continuity, the first position–momentum pair | standing |
| z belongs to the whole position space times the open R-ball | standing |
| z′ in strip uniform continuity, the second position–momentum pair | standing |
| z′ belongs to the same strip | standing |
| dist(z,z′) < δ implies dist(H(z),H(z′)) < ε | standing |
| x in `hH_conv`, any fixed position | standing |
| p₁ in convexity, the first momentum | standing |
| p₁ ∈ univ in convexity | standing |
| p₂ in convexity, the second momentum | standing |
| p₂ ∈ univ in convexity | standing |
| a in convexity, the first real weight | standing |
| b in convexity, the second real weight | standing |
| 0 ≤ a in convexity | standing |
| 0 ≤ b in convexity | standing |
| a+b=1 in convexity | standing |
| The convexity domain is univ, which contains a p₁ + b p₂ for all such points and weights | standing |
| H(x,a p₁ + b p₂) ≤ a H(x,p₁) + b H(x,p₂) | standing |
| y in each Lipschitz estimate, the first point | source |
| z in each Lipschitz estimate, the second point | source |
| dist(u(y),u(z)) ≤ K dist(y,z) for the function and constant in that estimate | source |
| x in the equation function, its position argument | source |
| r in the equation function, its real value argument | source |
| p in the equation function, its momentum argument | source |
| x in each viscosity test, any point | source |
| x ∈ univ in each viscosity test | source |
| p in each viscosity test, any candidate test slope | source |
| p belongs to the relative upper differential in the subsolution test | source |
| λu(x)+H(x,p) ≤ 0 in the subsolution test | source |
| p belongs to the relative lower differential in the supersolution test | source |
| λu(x)+H(x,p) ≥ 0 in the supersolution test | source |
| ε in each relative slope test, a real first-order tolerance | standing |
| 0 < ε in each relative slope test | standing |
| y in each relative slope test, all sufficiently near points of the domain | standing |
| y ∈ univ, the domain restriction in the neighbourhood filter | standing |
| Upper-slope estimate at y, u(y) ≤ u(x) + p·(y−x) + ε‖y−x‖ | standing |
| Lower-slope estimate at y, u(x) + p·(y−x) − ε‖y−x‖ ≤ u(y) | standing |
| x on the right of the equivalence, any position | source |
| p on the right of the equivalence, any momentum | source |
| p ∈ frechetSubdiff u x, the membership hypothesis | source |
| λu(x) + H(x,p) = 0 for such a lower slope | source |
| ε in the ambient lower differential on the right, any real tolerance | standing |
| 0 < ε in the ambient lower differential | standing |
| h in the ambient lower differential, all sufficiently small increments | standing |
| u(x) + p·h − ε‖h‖ ≤ u(x+h), the lower first-order estimate | standing |

There are no project-defined structures in the target type. The project predicates are definitions, and their bodies specify exactly the signed differential tests tabulated here. The Euclidean norm, inner product and topology are the fixed instances for this carrier.

## Counterexample to the note’s proof sketch

One sentence in the note’s Proof idea needs correction. A lower slope need not be approximable by individual classical gradients, even for a solution under all of Tran’s assumptions. In one dimension take λ = 0, H(p) = max(0, |p| − 1) and u(x) = |x|. Away from zero the residual vanishes at the derivative. At zero the upper differential is empty, and the residual is zero on the entire lower differential [−1,1]. Yet no sequence of derivatives at nearby differentiability points tends to the lower slope p = 0, since each derivative is 1 or −1. Tran and the Lean implementation use the reflection argument detailed below. This error concerns the proof sketch. The Statement, Fidelity account of the hypotheses and target equivalence are accurate.

## Comparison

The Statement of the note gives the equality at every lower slope of the very same u, including at nondifferentiability points. Its Fidelity paragraph identifies the real parameter and the omission of coercivity. The challenge at line 34 of `Challenges/PDEBase/HamiltonJacobi/ConvexSolutions.lean` and the implementation at line 130 of `lean/PDEBase/HamiltonJacobi/ConvexSolutions.lean` have identical signature text. The companion JSON selects this equivalence.

The type `EuclideanSpace ℝ (Fin n)` supplies the ordinary inner product, norm and topology. On the whole space the relative neighbourhood in `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean` is the ordinary neighbourhood. Multiplication of Tran’s first-order remainder inequality by the positive distance gives exactly the ε-test in this specification. At the base point itself both sides agree. The definitions use pointwise real functions and do not choose representatives or a slope. The explicit lower slopes on the right are `AnalysisBase.Convex.frechetSubdiff` in `lean/AnalysisBase/Spec/Convex/FrechetDifferentials.lean`. Its defining predicate at line 43 uses an increment h approaching zero. Translation y = x + h gives exactly the lower differential used by the solution predicate. Lipschitz continuity supplies the continuity required by Tran.

For the strengthened theorem, start from a solution. The supersolution test gives the lower bound at lower slopes. The equation holds almost everywhere by differentiability. There, |λu| is bounded by the strip bound at radius K + 1, and continuity extends the bound everywhere. The reflected Hamiltonian G(x,q) = λu(x) + H(x,−q) is consequently bounded and uniformly continuous on strips and convex in q. The reflected function −u satisfies G(x,D(−u)) ≤ 0 almost everywhere. Theorem 2.32 in its stronger form gives this inequality on every upper slope of −u, hence the upper bound at all lower slopes of u. Conversely, the displayed equality gives the supersolution test directly and the subsolution inequality almost everywhere by Rademacher. A second use of the almost-everywhere characterization gives the viscosity subsolution. These arguments use neither a sign on λ nor coercivity. In dimension zero both assertions say that the residual at the unique point and zero momentum vanishes.

The example exercises a nonsmooth solution with many lower slopes. At an empty lower differential the pointwise universal quantifier is legitimate. It cannot remove all tests on a Lipschitz function, since differentiability gives a lower slope almost everywhere. The right side uses no gradient fallback or division and picks no witness. Its universal quantifiers and exact equality capture the full theorem.

The branch coherence check reported 1,129 notes and zero problems. It emitted no fixed-proposition warning for this statement.

Verdict: PASS
