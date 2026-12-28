# Fidelity audit: Discounted-Cell-Rate-Uniform

Auditor: codex.

## Source premises reconstructed before reading the Lean

Source: Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021),
bibliography key `tranHamiltonJacobiEquationsTheory2021`, checked against
`literature/books/Tran2021/chapter-periodic.tex` in the main checkout.
Chapter 4, lines 26–32 and 71–78, fixes a continuous real Hamiltonian
H(y,p) on Euclidean R^n × R^n, invariant under every integer translation
of y, and coercive as |p| tends to infinity uniformly in y. Dimension n
is fixed; momentum, position and integer shifts are universally quantified
unless explicitly fixed. Torus functions mean periodic lifts to R^n.
Viscosity inequalities test smooth touching functions, not derivatives of
the nonsmooth solution. No convexity is assumed.

For each fixed p in R^n and every lambda > 0, the discounted equation is
lambda v(y) + H(y,p+Dv(y)) = 0. The solution is unique and periodic.
Chapter 4, lines 266–299, constructs it on R^n and proves periodicity by
translation and uniqueness; lines 2429–2434 name it v^lambda(y,p).
There is no normalization freedom for positive lambda. Its dependence is
on H, n, lambda and p; y is its evaluation variable. Although Section 4.7
has a Lipschitz assumption in p, the earlier construction does not need it.

Lemma 4.38(ii), lines 2448–2487, retains the uniform momentum Lipschitz
assumption. For every R > 0 there exists C(R) > 0 such that for every
lambda > 0, every |p| < R and every y on the torus,
|lambda v^lambda(y,p)+Hbar(p)| <= C(R) lambda. The constant may depend on
H,n,R and its Lipschitz bound, but not on lambda,p,y. Hbar(p) is the unique
constant admitting a periodic Lipschitz cell corrector (lines 248–260).
The proof bounds a normalized corrector uniformly on a momentum ball.

## Binder and hypothesis table

Rows shared by declarations in this note apply to each occurrence. Nested
binders of the project predicates are expanded below; ordinary Mathlib
notions such as continuity and boundedness retain their standard meanings.

| Binder or hypothesis | Classification | Meaning and source |
|---|---|---|
| `n : ℕ` (in each declaration) | standing | Fixed finite Euclidean dimension; the harmless zero-dimensional case is checked below. |
| `H : ℝⁿ → ℝⁿ → ℝ` (in each declaration) | source | The real Hamiltonian of Chapter 4. |
| `hH` / `_hH : IsPeriodicCoerciveHamiltonian H` | standing | Exactly the following three fields; no existence theorem is a field. |
| `hH.continuous` | standing | Joint continuity of H, chapter-periodic.tex:32. |
| `hH.periodic` | standing | Integer periodicity, chapter-periodic.tex:73–75. |
| `k : Fin n → ℤ` inside `periodic` | standing | Every integer vector, not a chosen period. |
| `y : ℝⁿ` inside `periodic` | standing | Every position. |
| `p : ℝⁿ` inside `periodic` | standing | Every momentum. |
| `hH.coercive` | standing | Uniform coercivity, chapter-periodic.tex:76–78. |
| `M : ℝ` inside `coercive` | standing | Every target lower bound. |
| `R : ℝ` inside `coercive` | standing | An existential radius after M, before y and p. |
| `y : ℝⁿ` inside `coercive` | standing | Every position; the radius cannot depend on y. |
| `p : ℝⁿ` inside `coercive` | standing | Every momentum. |
| `R ≤ ‖p‖` inside `coercive` | standing | The tail condition for the lower bound. |
| `C : ℝ≥0` | source | The fixed uniform momentum Lipschitz constant; allowing zero is harmless. |
| `hLip` | source | Uniform Lipschitz assumption, chapter-periodic.tex:2420–2423. |
| `y : ℝⁿ` inside `hLip` | source | Every position with the same C. |
| `R : ℝ` | ruled (plan.md, section 14) | Closed momentum balls, including R=0 and empty negative-radius balls; proof sketch below. |
| Existential `K : ℝ` | source | One rate constant after H,C,R and before p,lambda,w,y. |
| `0 ≤ K` | source | Nonnegative bound; it can be enlarged to a positive bound. |
| Universal `p : ℝⁿ` in both conclusions | source | Every momentum in the ball. |
| `p ∈ Metric.closedBall 0 R` | ruled (plan.md, section 14) | Includes the endpoint; recovered from a larger source open ball. |
| Universal `lam : ℝ` in both conclusions | source | Every discount parameter. |
| `0 < lam` in both conclusions | source | Source discount range. |
| Universal `w : ℝⁿ → ℝ` in the generic conclusion | source | Every bounded continuous discounted solution. |
| `Continuous w` | source | Continuity of the candidate. |
| `Bornology.IsBounded (Set.range w)` | source | Boundedness of the candidate. |
| `IsStaticViscositySolution ... w` | source | The discounted PDE at that p and lambda. |
| Universal `y : ℝⁿ` in both conclusions | source | Uniformity over every spatial point. |
| Choice candidate `v : ℝⁿ → ℝ` | source | The solution being defined. |
| Choice predicate `Continuous v` | source | Continuity in the viscosity solution class. |
| Choice predicate `Bornology.IsBounded (Set.range v)` | source | Bounded continuous lift; periodic solutions have bounded range. |
| Choice predicate `IsStaticViscositySolution ... v` | source | The discounted equation, expanded in the table. |
| `effectiveHamiltonian`: selected `c : ℝ` | source | The unique cell constant, Definition 4.4. |
| `IsCellConstant`: witness `v : ℝⁿ → ℝ` | source | A cell corrector. |
| `IsCellConstant`: `Continuous v` | source | Continuous periodic correctors are Lipschitz by coercivity. |
| `IsCellConstant`: `IsPeriodic v` | source | Torus corrector, not an arbitrary whole-space corrector. |
| `IsCellConstant`: `IsCellSolution H p c v` | source | Both viscosity inequalities for H(y,p+Dv)-c=0. |
| `IsPeriodic`: `k : Fin n → ℤ` | standing | Every integer shift. |
| `IsPeriodic`: `x : ℝⁿ` | source | Equality at every spatial point. |
| Static predicate: `Ω = Set.univ` | source | The PDE holds at every spatial point. |
| Static operator binder `y` | typing | Position argument of F. |
| Static operator binder `r` | typing | Solution-value argument: lambda*r + H(y,p+q) for the discounted PDE, and unused in H(y,p+q)-c for the cell PDE. |
| Static operator binder `q` / `q'` | typing | Gradient argument, distinct from fixed momentum. |
| `IsStaticViscositySolution`: subsolution conjunct | source | Definition 1.9, chapter1-HJ.tex:475–480. |
| `IsStaticViscositySolution`: supersolution conjunct | source | Definition 1.9, chapter1-HJ.tex:481–486. |
| For each conjunct: `x : ℝⁿ` | source | Every spatial test point. |
| For each conjunct: `x ∈ Set.univ` | typing | No restriction on the test point. |
| For each conjunct: test momentum `q : ℝⁿ` | source | Every supergradient, respectively subgradient. |
| For each conjunct: membership in the relevant Fréchet differential | source | The touching condition, with the appropriate inequality sign. |
| In each differential: `ε : ℝ` | source | Every error tolerance in the first-order expansion. |
| In each differential: `0 < ε` | source | Positive error tolerance. |
| In each differential: nearby point `z` in `𝓝[Set.univ] x` | source | The expansion holds locally; including z=x adds the identity 0≤0. |

## Source against note; note against Lean

Verdict: PASS — the rate constant is genuinely uniform in momentum on a ball, discount and position, with the disclosed endpoint extension justified.

The generic statement at `lean/PDEBase/HamiltonJacobi/DiscountedCellEstimates.lean:355`
and the canonical statement at line 523 match their challenge targets.
Both quantify `∃ K, 0 ≤ K` before `∀ p`, `∀ lam` and `∀ y`; the generic
form additionally quantifies w after K. The plus sign in
|lambda*w(y)+Hbar(p)| and the factor lambda on the right agree with the
source. The note states the same ordering and explicitly identifies the
open-ball/closed-ball difference.

Independent proof of the permitted extension: if R≥0, apply the source
lemma to the open ball of radius R+1. It contains the closed ball of radius
R, and its constant still depends only on H,n,R and the fixed Lipschitz
bound. If R<0 the closed ball is empty, and K=0 suffices. This handles
R=0 without deleting its p=0 endpoint. General finite-dimensional Euclidean
and periodic settings are allowed by plan.md section 14. A nonnegative
constant recovers the source's strictly positive constant by adding 1.

To check the quantitative dependence independently, continuity/Lipschitzness
of Hbar bounds it above on the momentum ball. Uniform coercivity bounds
the slopes of every corrector on that ball; normalization by v(0) and a
bounded fundamental cell bound its oscillation by a common M. The barriers
v-Hbar(p)/lambda±M then give the rate with K=2M. Neither normalization nor
the chosen corrector introduces a p-dependent final constant.

`effectiveHamiltonian` is epsilon choice of `IsCellConstant`, whose predicate
requires a continuous periodic actual cell solution, not an arbitrary real.
`lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485` proves unique
existence, lines 493–504 prove membership and identification, and coercivity
upgrades continuous correctors to Lipschitz ones. Hence neither that choice
nor `discountedCellSolution` can supply junk values under hH and lambda>0.
For H(y,q)=‖q‖, Hbar(p)=‖p‖ and w=-‖p‖/lambda, the left-hand side is zero
for all momenta, so K=0 witnesses a nonvacuous example. Empty negative-radius
balls are an explicitly declared edge case, not the only case of the theorem.

## Definitions, vacuity and mechanical checks

`IsPeriodicCoerciveHamiltonian` is inspected at
`lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43`: its only fields are
continuity, periodicity and uniform coercivity. In particular, it does not
assume the result being proved. Coercivity cannot be satisfied by choosing
a radius separately for each position. On `Set.univ`, the relative Fréchet
differentials in `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:53`
are the usual ones. Their two inequalities at lines 86–118 have the right
signs. Continuity is supplied separately everywhere it is needed. Empty
superdifferentials at individual points are permitted by viscosity theory;
the continuous subsolution class and coercivity still give the Lipschitz
bound, so this does not turn the PDE into an arbitrary predicate.

No integral, supremum, infimum or derivative of a possibly nonsmooth solution
occurs in these target statements. The differential definition uses local
inequalities instead of a possibly undefined quotient. The compact-support,
L-infinity duality and L-one weak-compactness traps do not occur. The target
space is explicitly finite-dimensional real Euclidean space, with the
Euclidean norm. The n=0 case is sound: space has one point, the cell constant
is H(0,0), and the discounted equation is the scalar identity
lambda*v+H(0,0)=0. Thus the dimension binder does not introduce a false endpoint.

`mfg.py coherence` printed no statement-specific or argument-free-Prop warning.
It exited 1 for an out-of-date `docs/ledger.csv` and also reported the project-wide
backlog of 475 upstream declarations without notes. Neither is a passing
coherence run; neither supplies a mathematical counterexample to this note.
The ledger was not changed. The relevant project definitions were also
inspected directly for hidden hypotheses and fixed propositions. No other
auditor's comparison was read. This is a source/statement audit, not a new
build or kernel replay. The comparison's form is checked with `mfg.py audit-form`.
