# Minimum and infimum stability of solutions

## Premises reconstructed from Tran

In Tran, *Hamilton–Jacobi Equations*, the static equation on all of real Euclidean space is λu(x) + H(x,Du(x)) = 0. Fix a dimension n, a real λ ≥ 0 and a real-valued Hamiltonian on pairs of position and momentum vectors. For each R > 0, H is bounded and uniformly continuous on the whole x-space times the open momentum ball of radius R. For each position, H is convex in momentum. Given any real height M, all momenta of sufficiently large norm have H(x,p) ≥ M simultaneously for all positions x. These are the conditions at lines 1065–1078 of `literature/books/Tran2021/chapter2-HJ.tex`. The convention at lines 306–311 of `literature/books/Tran2021/chapter1-HJ.tex` defines Lip as the space of Lipschitz functions and imposes no value bound.

For any two globally Lipschitz viscosity solutions, their pointwise minimum is a viscosity solution of the same equation. For any indexed family of globally Lipschitz viscosity solutions of that equation, if its pointwise infimum is finite everywhere and continuous, that infimum is a viscosity solution. Each member has its own Lipschitz constant. Finiteness excludes the empty family and values unbounded below at any given point. There is no stated common Lipschitz bound or requirement that one member attains the infimum. See chapter 2, lines 1332–1340.

## Binder check for the minimum

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, real Euclidean dimension with coordinates indexed by Fin n | standing |
| K₁, an arbitrary nonnegative Lipschitz constant for u₁ | typing |
| K₂, an arbitrary nonnegative Lipschitz constant for u₂ | typing |
| `lam : ℝ`, including negative values | ruled (plan.md section 14, weakest hypotheses in the concrete Euclidean setting) |
| `H`, real Hamiltonian evaluated at x and p | source |
| u₁, first real-valued function | source |
| u₂, second real-valued function | source |
| `hH_bdd`, for every R > 0 some real M bounds the absolute value for every x and every p with ‖p‖ < R | standing |
| `hH_uc`, for every R > 0 uniform continuity on the whole position space times the open R-ball | standing |
| `hH_conv`, for every x, every pair of momenta and all nonnegative weights summing to one, Jensen’s inequality | standing |
| hu₁, u₁ satisfies the Lipschitz bound K₁ | source |
| hu₂, u₂ satisfies the Lipschitz bound K₂ | source |
| hsol₁, u₁ solves the equation | source |
| hsol₂, u₂ solves the same equation | source |
| Residual `fun x r p => lam * r + H x p` at each candidate’s own value r and test slope p | source |
| `IsStaticViscositySolution`, conjunction of the upper and lower tests below | source |
| Viscosity subsolution, all x in the whole space and every p in the relative upper differential at x must give residual ≤ 0 | source |
| Viscosity supersolution, all x in the whole space and every p in the relative lower differential at x must give residual ≥ 0 | source |
| Differential membership, each ε > 0 and all sufficiently near y satisfy the upper or lower first-order estimate for the indicated slope | standing |
| Conclusion, pointwise minimum evaluated at every x | source |

## Binder check for the indexed infimum

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, real Euclidean dimension with coordinates indexed by Fin n | standing |
| ι, an arbitrary index type | source |
| [Nonempty ι], implied by finiteness of the source infimum | source |
| lam, real parameter | source |
| hlam, 0 ≤ lam, including zero | source |
| `H`, real Hamiltonian evaluated at x and p | source |
| hH, the conjunction encoded by IsCoerciveStaticHamiltonian | standing |
| hH.bdd_ball, for every R > 0 the image of all positions and momenta of norm < R is bounded | standing |
| hH.uc_ball, for each R > 0 the joint Hamiltonian is uniformly continuous on this strip | standing |
| hH.coercive, infimum over all positions x of H(x,p) tends to +∞ as p escapes every bounded set | standing |
| `hH_conv`, for every x, every pair of momenta and all nonnegative weights summing to one, Jensen’s inequality | standing |
| f, arbitrary indexed family of real-valued functions | source |
| hf_lip, for each i there exists a nonnegative K with the global Lipschitz bound for f i | source |
| hf_sol, for every i the function f i solves the same equation | source |
| hbdd, for each x there exists a real lower bound for f i x valid for every i | source |
| Residual `fun x r p => lam * r + H x p` at each candidate’s own value r and test slope p | source |
| `IsStaticViscositySolution`, conjunction of the upper and lower tests below | source |
| Viscosity subsolution, all x in the whole space and every p in the relative upper differential at x must give residual ≤ 0 | source |
| Viscosity supersolution, all x in the whole space and every p in the relative lower differential at x must give residual ≥ 0 | source |
| Differential membership, each ε > 0 and all sufficiently near y satisfy the upper or lower first-order estimate for the indicated slope | standing |
| Conclusion, x arbitrary and the infimum taken over every i at that x | source |

## Quantifiers inside the predicates

Rows shared by the two declarations apply to both occurrences. The symbols u and K in the test rows denote the function and Lipschitz constant at that occurrence. For the minimum, ties satisfy both active-branch conditions, and the statement makes no choice between them.

| Binder or hypothesis | Classification |
|---|---|
| R in `hH_bdd` in the minimum and (in equivalent scalar-bound form) `hH.bdd_ball` in the indexed infimum, any real strip radius | standing |
| 0 < R in the strip boundedness condition | standing |
| M in strip boundedness, some real bound depending on the radius | standing |
| x in strip boundedness, any position in the whole space | standing |
| p in strip boundedness, any momentum | standing |
| ‖p‖ < R in strip boundedness, the open-ball condition | standing |
| abs(H(x,p)) ≤ M, with the same bound for all eligible x and p | standing |
| R in `hH_uc` in the minimum and `hH.uc_ball` in the indexed infimum, any real strip radius | standing |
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
| x in the minimum, the point of evaluation for both branches | source |
| i in hf_lip, any family index | source |
| K in hf_lip, a nonnegative real constant chosen for this i | source |
| LipschitzWith K (f i) in hf_lip, the bound for this member | source |
| i in hf_sol, any family index whose solution property is required | source |
| x in hbdd, any point at which the family is evaluated | source |
| m in hbdd, some real lower bound for this fiber | source |
| i in the range in hbdd, any index producing a value in this fiber | source |
| m ≤ f i x, the bound on every value of the fiber | source |
| x in the conclusion for the infimum, any fixed point | source |
| i in the conclusion for the infimum, every member of the index type | source |
| p in hH.coercive, the momentum argument of the limit function | standing |
| x in hH.coercive, the bound position variable under the real infimum for fixed p | standing |
| A in hH.coercive, any real height in the atTop condition | standing |
| R in hH.coercive, a radius chosen after A, uniformly in all positions and momenta | standing |
| ‖p‖ ≥ R in hH.coercive, the outside-ball condition in the cobounded filter | standing |
| A ≤ infₓ H(x,p) for all such momenta | standing |

The three fields of `IsCoerciveStaticHamiltonian` are exhausted by the bounded-image, strip-continuity and escape conditions. These are properties of a given pointwise real function, with no choice of representative. The other project predicates unfold to the signed differential tests.

## Comparison

The note includes both clauses of Corollary 2.36. The two implemented declarations at lines 229 and 349 of `lean/PDEBase/HamiltonJacobi/ConvexSolutions.lean` have the same signature text as the declarations at lines 53 and 74 of `Challenges/PDEBase/HamiltonJacobi/ConvexSolutions.lean`, respectively. The accompanying JSON names both. The generated display in the note shows the minimum alone, but the front matter, mathematical Statement and challenge contain both results.

The type `EuclideanSpace ℝ (Fin n)` supplies the ordinary inner product, norm and topology. On the whole space the relative neighbourhood in `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean` is the ordinary neighbourhood. Multiplication of Tran’s first-order remainder inequality by the positive distance gives exactly the ε-test in this specification. At the base point itself both sides agree. The definitions use pointwise real functions and do not choose representatives or a slope. The solution predicate tests the two signs and keeps continuity external. All input functions are continuous by their individual Lipschitz estimates. The minimum and infimum are also continuous by the arguments below.

For the minimum, the Lipschitz bound is max(K₁,K₂). At any x an active branch has the same value as the minimum and majorizes it everywhere. Thus every lower slope of the minimum at x is a lower slope of that branch. Theorem 2.34 transfers the equality there to the minimum and gives the solution. This works for every real λ without coercivity because Theorem 2.34 works in that form.

For the family, continuity of the pointwise infimum in the source follows from the remaining assumptions. When λ = 0, coercivity bounds all momenta with H ≤ 0 by a common constant. In particular this bounds all derivatives of the solutions almost everywhere, giving the common Lipschitz estimate. When λ > 0, each individual Lipschitz bound first bounds λfᵢ using the equation almost everywhere and boundedness of H on the corresponding momentum strip. Continuity extends that bound. Comparison for bounded solutions with the constant barriers ±supₓ|H(x,0)|/λ then bounds λfᵢ independently of i. Uniform coercivity again gives a common gradient bound, hence a common Lipschitz estimate. Taking the finite infimum preserves this estimate. The two differential inequalities follow by applying upper-envelope stability to the negatives of the family, once for each sign of the reflected equation at upper slopes. Theorem 2.34 gives the solution from the resulting equality at all lower slopes. This proves the stronger formulation without adding uniformity to the input.

Every real fiber has a genuine infimum by nonemptiness and its pointwise lower bound. In the coercivity field, for each fixed p, choose radius ‖p‖+1. Then strip boundedness bounds H(x,p) below uniformly in x, and Euclidean space contains zero, making that infimum genuine as well. Division by λ above occurs only in the positive branch of the proof. In dimension zero the solution property is the scalar equation λr + H(0,0) = 0. For λ > 0 it fixes r uniquely, and for λ = 0 every r is allowed whenever the family has a solution. Both operations preserve the equation.

For a nonattained example take dimension one, λ = 0, H(p) = |p|, and constant solutions fᵢ = 1/(i+1) for i a natural number. The infimum is the solution zero everywhere although no member attains it. A minimum of any two members is their smaller constant. Neither theorem selects a minimizing index as an output. Each result is the viscosity property of the specified envelope and the same input equation.

The branch coherence check reported 1,129 notes and zero problems. It emitted no fixed-proposition warning for this statement.

Verdict: PASS
