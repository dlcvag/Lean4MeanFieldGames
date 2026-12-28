# Almost-everywhere characterization of subsolutions

## Premises reconstructed from Tran

In Tran, *Hamilton–Jacobi Equations*, the static equation on all of real Euclidean space is λu(x) + H(x,Du(x)) = 0. Fix a dimension n, a real λ ≥ 0 and a real-valued Hamiltonian on pairs of position and momentum vectors. For each R > 0, H is bounded and uniformly continuous on the whole x-space times the open momentum ball of radius R. For each position, H is convex in momentum. Given any real height M, all momenta of sufficiently large norm have H(x,p) ≥ M simultaneously for all positions x. These are the conditions at lines 1065–1078 of `literature/books/Tran2021/chapter2-HJ.tex`. The convention at lines 306–311 of `literature/books/Tran2021/chapter1-HJ.tex` defines Lip as the space of Lipschitz functions and imposes no value bound.

For every globally Lipschitz real function u on this space, being a viscosity subsolution is equivalent to λu(x) + H(x,Du(x)) ≤ 0 at Lebesgue-almost every point. Du exists almost everywhere. For viscosity subsolutions one tests all upper touching slopes at every point. The conclusion concerns this same u and the same equation. See chapter 2, lines 1158–1166.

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
| Viscosity subsolution, all x in the whole space and every p in the relative upper differential at x must give residual ≤ 0 | source |
| Upper differential membership, for each ε > 0 and all sufficiently near y, u(y) ≤ u(x) + p·(y−x) + ε‖y−x‖ | standing |
| Right side, for volume-almost every x the residual at ∇u(x) is ≤ 0 | source |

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
| ε in each relative slope test, a real first-order tolerance | standing |
| 0 < ε in each relative slope test | standing |
| y in each relative slope test, all sufficiently near points of the domain | standing |
| y ∈ univ, the domain restriction in the neighbourhood filter | standing |
| Upper-slope estimate at y, u(y) ≤ u(x) + p·(y−x) + ε‖y−x‖ | standing |
| x on the right of the equivalence, quantified almost everywhere with respect to Euclidean volume | source |
| λu(x) + H(x,∇u(x)) ≤ 0 at that point | source |

There are no project-defined structures in the target type. The project predicates are definitions, and their bodies specify exactly the signed differential tests tabulated here. The Euclidean norm, inner product and topology are the fixed instances for this carrier.

## Comparison

The note names both hypotheses removed from Theorem 2.32. Its Statement specifies the same whole-space viscosity predicate, the same Lipschitz function on both sides and the same direction of inequality as the challenge. In particular, the bound M can depend on R and H but is independent of x and p. The target declaration at line 140 of `lean/PDEBase/HamiltonJacobi/ConvexSubsolutions.lean` and its namesake at line 32 of `Challenges/PDEBase/HamiltonJacobi/ConvexSubsolutions.lean` have identical signature text. The corresponding challenge JSON names this target.

The type `EuclideanSpace ℝ (Fin n)` supplies the ordinary inner product, norm and topology. On the whole space the relative neighbourhood in `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean` is the ordinary neighbourhood. Multiplication of Tran’s first-order remainder inequality by the positive distance gives exactly the ε-test in this specification. At the base point itself both sides agree. The definitions use pointwise real functions and do not choose representatives or a slope.

The generalization follows directly from the mollification argument. At differentiability points the gradient is an upper slope, giving the forward implication by Rademacher. For the converse, smooth with a compactly supported probability kernel of radius δ. Each gradient being averaged has norm ≤ K almost everywhere. At fixed x, Jensen bounds H of the averaged gradient by the averaged H, and uniform continuity on the strip of radius K + 1 bounds the error from moving each position back to x. The term λu commutes with averaging for either sign. Lipschitz continuity gives uniform convergence and stability passes the subsolution inequality to u. Coercivity is unnecessary because K is given. This also explains why the convolution integrals in the proof are genuine, even if u grows at infinity. In dimension zero the space is a singleton, the only slope is zero and the equivalence is the same scalar inequality on both sides.

There is no output witness. The inequality concerns the given H, λ and u modulo a Lebesgue null set, which can depend on them. At nondifferentiability points Lean may use zero for the gradient, but Rademacher makes this set null. For example in dimension one take λ = 0, H(p) = p² − 1 and u(x) = −|x|. All classical slopes away from the origin have size one, and at the origin every upper slope belongs to [−1,1] and has nonpositive residual. Replacing u by 2x gives a positive residual everywhere, so the characterization distinguishes the two functions. Both directions of the printed result are present, and all hypotheses have standard Euclidean meanings.

The branch coherence check reported 1,129 notes and zero problems. It emitted no fixed-proposition warning for this statement.

Verdict: PASS
