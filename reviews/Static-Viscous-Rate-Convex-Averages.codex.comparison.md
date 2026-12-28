# Fidelity comparison: Static-Viscous-Rate-Convex-Averages

Source reconstruction (written before opening the note, Lean or challenge).
Tran (2021), key `tranHamiltonJacobiEquationsTheory2021`,
`literature/books/Tran2021/chapter1-HJ.tex:2256-2271,2400-2505`.
Theorem 1.47 assumes smooth H, BUC on bounded momentum strips, uniform
superlinearity, |D_x H|<=C(1+|p|), uniform convexity D^2_pp H>=theta I,
and BUC second derivative blocks on strips. Fix any nonnegative smooth
compactly supported probability density r. For each epsilon in (0,1),
u^epsilon is the unique bounded smooth viscous solution, and u is the
unique bounded Lipschitz viscosity solution of the static equation.
There exists C>0, independent of epsilon and every translation y, such that
|integral (u^epsilon(x)-u(x))r(x+y) dx| <= C sqrt(1+||Dr||_1) epsilon.
The proof yields C depending on H and the dimension and its a priori bounds,
with the displayed dependence on r, not on y or epsilon. The estimate is
an average estimate with an absolute value outside the integral.

Verdict: PASS — The disclosed stronger-Hamiltonian and small-viscosity version has the correct averaged rate and uniform quantifiers.

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension. |
| H : Eucl n → Eucl n → ℝ | source | Given real Hamiltonian. |
| hn : 0 < n | standing | Positive dimension in the elliptic estimates. |
| hH_smooth : ContDiff ℝ infinity (hamF H) | source | Smoothness in position and momentum. |
| hH : IsBoundedHamiltonian 3 H | ruled (docs/TRAN2021_PLAN.md section 14, owner decided 30 November; plan.md section 7) | Disclosed bounded-third-derivative strengthening; both fields are expanded below. |
| hH.contDiff : ContDiff ℝ 3 (hamF H) | source | Follows from source smoothness. |
| hH.bounded : ∀ R, ∃ C, ∀ x,p with ‖p‖≤R, ∀ j≤3, ‖DʲH(x,p)‖≤C | ruled (docs/TRAN2021_PLAN.md section 14, owner decided 30 November; plan.md section 7) | Uniform derivative bounds through order 3, genuinely stronger than the printed second-derivative BUC assumptions. |
| hH_dx : ∃ C₁, ∀ x,p, ‖D_xH(x,p)‖≤C₁(1+‖p‖) | source | Single global spatial derivative-growth bound; a nonnegative witness can always be enlarged to a positive one. |
| hH_sup : ∀ k, ∃ R, ∀ x,p, R≤‖p‖ → k‖p‖≤H(x,p) | source | Uniform superlinearity in momentum. |
| θ : ℝ | source | Convexity modulus. |
| hθ : 0 < θ | source | Strict positive modulus. |
| hH_conv : ∀ x,p,ξ, θ‖ξ‖²≤D²_ppH(x,p)[ξ,ξ] | source | Uniform convexity, no missing square or factor. |
| Conclusion C : ℝ | source | Exists before r, ε and solutions; allowed dependence analyzed below. |
| 0 ≤ C | typing | A nonnegative constant is equivalent to a positive one after enlargement. |
| r : Eucl n → ℝ | source | Every averaging kernel. |
| ContDiff ℝ infinity r | source | Smooth kernel. |
| HasCompactSupport r | source | Compact support in the whole Euclidean space. |
| ∀ x, 0 ≤ r(x) | source | Nonnegative kernel. |
| integral r = 1 | source | Probability normalization; this is a genuine integral. |
| ε : ℝ | source | Viscosity parameter. |
| 0 < ε | source | Strict ellipticity. |
| ε * n ≤ 1 | ruled (plan.md section 7, disclosed restricted statements) | Explicit small-viscosity range; misprint row 30 records the static Bernstein bound. The n=1 endpoint is addressed below. |
| w : Eucl n → ℝ | source | Any bounded classical viscous solution. |
| ContDiff ℝ 2 w | ruled (plan.md section 14, proof sketch below) | C² suffices: smoothness for the source calculation follows locally by elliptic bootstrap. |
| ∃ B, ∀ x, abs(w(x))≤B | standing | Bounded solution class on the whole space. |
| ∃ G, ∀ x, ‖gradient w(x)‖≤G | standing | Source Bernstein solution has bounded gradient; this bound is not the conclusion constant. |
| ∀ x, w(x)+H(x,Dw(x))−ε sum_i D²w(x)[e_i,e_i]=0 | source | Classical viscous equation with exactly the source Laplacian. |
| y : Eucl n | source | Every spatial translation, chosen after C. |
| u : Eucl n → ℝ | source | Any bounded viscosity solution of the limiting static equation. |
| Continuous u | source | Source viscosity continuity, stated separately from the predicate. |
| ∃ B, ∀ x, abs(u(x))≤B | standing | Bounded solution class. |
| IsStaticViscositySolution univ (fun x s p => s+H(x,p)) u | source | Both viscosity inequalities; expanded below. |
| Static subsolution test x∈univ | source | Every spatial point. |
| Static subsolution test p∈D⁺u(x) | source | Every supergradient, giving u(x)+H(x,p)≤0. |
| Static supersolution test x∈univ | source | Every spatial point. |
| Static supersolution test p∈D⁻u(x) | source | Every subgradient, giving u(x)+H(x,p)≥0. |
| D⁺/D⁻ error η : ℝ | typing | Error tolerance. |
| η>0 | typing | Every positive tolerance. |
| Nearby spatial point z | typing | Eventual first-order upper/lower expansion; no derivative of u is presumed. |
| First conclusion witness u | ruled (docs/TRAN2021_PLAN.md section 14, owner decided 29 November) | Existence is concluded, not assumed; u may depend on H,n. |
| First conclusion Continuous u | source | Continuous limiting solution. |
| First conclusion boundedness witness B and bound on u | standing | Bounded solution on the whole space. |
| First conclusion viscosity solution condition | source | Both tests as expanded above. |
| Second conclusion parameter ε | source | Every allowed positive viscosity. |
| Second conclusion 0<ε and εn≤1 | ruled (plan.md section 7, disclosed restricted statements) | Same disclosed range as the estimate. |
| Second conclusion witness w | ruled (docs/TRAN2021_PLAN.md section 14, owner decided 29 November) | Existence of the viscous solution, allowed to depend on ε. |
| Second conclusion C² w | ruled (plan.md section 14, regularity sketch below) | Actual classical solution, and it bootstraps to smooth locally. |
| Second conclusion boundedness witness B for w | standing | Bounded whole-space solution. |
| Second conclusion gradient bound witness G | standing | Finite bound; no uniform G is explicitly asserted here. |
| Second conclusion viscous equation at every x | source | Same classical equation as in the estimate. |

Source versus note. The references to Theorem 1.47, Lemma 1.48 and the
convex adjoint equation are correct. The note openly strengthens the source
Hamiltonian assumptions to `IsBoundedHamiltonian 3` and uses 0<ε with εn≤1.
These are reviewed as a disclosed restricted result under plan.md section 7,
not as a theorem covering all the printed assumptions. The owner decision
in docs/TRAN2021_PLAN.md section 14 (30 November) records the common stronger
Hamiltonian assumption. Misprint row 30 in paper_registry/misprints/Tran2021.md
records the static Bernstein computation's range. That computation explains
the implementation's restriction; it is not a counterexample to the wider
range printed in the book. For n>1 this note covers less than all ε∈(0,1).
For n=1 it includes ε=1, which is sound: the static computation uses a
nonstrict ε/n≥ε² and the elliptic equation remains uniformly elliptic there.
There is no singular endpoint argument or division by 1−εn in the estimate.

Hidden-field check. `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:38,41,47`
contains Eucl (the Euclidean abbreviation), hamF (uncurrying), and the two
IsBoundedHamiltonian fields contDiff and bounded. All are in the table.
Other structures in that imported file (InitialDatum, IsHeatRegular and
solution bundles) are NOT used by these statements. The order-3 bound
really is an extra analytic assumption, not a typing convenience.
Smoothness plus the bound on first derivatives gives BUC of H on each
strip by the mean value inequality, and the bound on third derivatives
gives uniform continuity of the second derivative blocks; their boundedness
is included at order 2. Thus the source strip hypotheses follow.

Own check of the C²-solution generalization. For fixed ε>0, the equation
εΔw=w+H(x,Dw) and bounded w,Dw give interior elliptic regularity with
bounds uniform over translates of a fixed ball. First use the bounded
right side for W^{2,p} bounds, then C^{1,α}, then Schauder bootstrap through
C^{2,α}, C^{3,α} and C^{4,α}; higher smoothness is local from smooth H.
This justifies differentiating twice for the source calculation even though
the statement requires only C². Bounded solutions with bounded gradients
are unique by the whole-space discounted comparison principle, so they
coincide with the source solution. The source's a priori gradient bound
on εn≤1 depends on H and n, not on the arbitrary witness G supplied for w.
Consequently the final constant need not depend on w's presented bounds.
This is a Euclidean regularity generalization serving the actual solution
class used in the library, as permitted by plan.md section 14.

Derivative/integral checks. Smooth H makes all its fderiv and iterated
fderiv terms genuine. C² w gives the actual Hessian, the double basis sum
is its Frobenius norm squared, and the diagonal sum is its Laplacian.
The norm of fderiv r is the Euclidean norm of Dr by Riesz, so the L1 factor
is correctly encoded. A smooth compactly supported r and its derivative
are integrable; derivatives vanish outside its support. This is support
in all of ℝⁿ, not the erroneous use of HasCompactSupport relative to a
restricted domain. No L-infinity duality or weak L1 compactness claim is
used. There is no unexplained project proposition with no parameters.

Note against Lean. The full target is
`Challenges/PDEBase/HamiltonJacobi/StaticViscousAdjoint.lean:50`.
There is currently no production proof of this declaration. The note's three
items match the three conjunctions, including the two existence assertions.
The absolute value is outside the integral, the translated kernel is r(x+y),
and ε is to the first power. This is not a pointwise or absolute-error integral
estimate substituted for the source average. Both u and w are quantified
after C, not chosen to make the estimate hold.

Own estimate sketch. For each ε and kernel solve the adjoint equation with
right side r(·+y). Its mass is one. The Hessian estimate gives
integral ‖D²w‖_F² σ ≤ C_H(1+‖Dr‖_1). Differentiate the viscous solution in
ε and pair with σ: integral ∂_ε w r(·+y)=integral Δw σ. Cauchy--Schwarz and
(abs(Δw))²≤n‖D²w‖_F² bound the absolute value by
sqrt(n C_H) sqrt(1+‖Dr‖_1). Integrate from 0 to ε, using the viscosity limit
and uniqueness, to get the claimed O(ε) rate. Smooth parameter dependence
may be obtained first for positive ε by the linearized discounted resolvent;
the uniform derivative estimate makes the integral to 0 legitimate.
This verifies that moving C before r and y is mathematically justified,
rather than silently strengthening an arbitrary source constant.

Constants and witnesses. C may depend on n,H and its quantitative slab,
spatial-growth and convexity bounds, including θ. It may NOT depend on
r, ε, y, w or u. The proof sketch has exactly that dependence. Bounded
continuous limiting solutions are automatically Lipschitz by coercivity
(H(x,Du)=−u with bounded right side), and discounted comparison makes them
unique. There is no hidden dependence on an arbitrarily supplied norm bound
for u. Existence witnesses u,w may depend on H,n and, for w, ε; this agrees
with the source's solutions. Nonnegative C versus positive C is immaterial
by enlargement.

Vacuity and junk values. H(x,p)=‖p‖²/2, θ=1, u=w=0 satisfies all equation
and regularity conditions for every allowed ε; normalized nonnegative
smooth bumps supply r. The two existence conjuncts prevent a vacuous
estimate over nonexistent primal solutions. For arbitrary allowed solutions,
(w−u)r(·+y) is continuous with compact support and hence integrable; the
integral cannot be Lean's nonintegrable-zero fallback. The square-root input
1+integral ‖Dr‖ is at least 1. n>0 and ε>0 avoid dimensional/elliptic
singularities; no division by zero is present in the conclusion.

Readability/weak-target assessment. The statement remains a full averaged
convergence rate with genuine existence results in its disclosed restricted
range. It is neither a repackaged assumption of that estimate nor a
one-sided comparison lemma. It does not count as a proof of the unrestricted
printed hypotheses, or as a completed implementation merely because the
challenge has been stated.


Mechanical checks: `mfg.py coherence` completed with 1400 notes and 0 problems.
There was no argument-free `Prop` warning for this statement; the only notice
was the project-wide count of 346 upstream declarations without notes. This
is a fidelity audit of a stated challenge, not a claim of a compiled proof.
The comparison's final form is checked with `mfg.py audit-form`.
