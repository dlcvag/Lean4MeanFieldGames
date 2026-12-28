# Fidelity audit: Discounted-Cell-Unique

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

The source names a unique torus solution and constructs a Lipschitz lift. Uniqueness among all bounded continuous whole-space solutions is a stronger formulation to justify separately by coercivity and comparison; it is not an additional printed premise.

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
| `lam : ℝ` | source | Discount parameter. |
| `hlam : 0 < lam` | source | Strict positivity required by the source. |
| `p : ℝⁿ` | source | Arbitrary fixed momentum. |
| Existential unique `v : ℝⁿ → ℝ` | source | The discounted solution. |
| `Continuous v` | source | The viscosity solution class. |
| `Bornology.IsBounded (Set.range v)` | source | Bounded lift; this is not boundedness of the domain. |
| `IsStaticViscositySolution ... v` | source | The exact discounted PDE. |
| Uniqueness competitor `w : ℝⁿ → ℝ` in `∃!` | source | Every candidate satisfying the same three conditions. |
| Competitor continuity in `∃!` | source | Continuous competitor. |
| Competitor bounded range in `∃!` | source | Bounded competitor. |
| Competitor PDE in `∃!` | source | Same H, p and lambda. |
| Static predicate: `Ω = Set.univ` | source | The PDE holds at every spatial point. |
| Static operator binder `y` | typing | Position argument of F. |
| Static operator binder `r` | typing | Solution-value argument; F = lambda*r + H(y,p+q). |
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

Verdict: PASS — existence and uniqueness are both asserted for the correct discounted equation and class.

`lean/PDEBase/HamiltonJacobi/DiscountedCellEstimates.lean:416` uses `∃!`,
not merely at-most-one. The note states exactly its predicate. The signature
matches the target in `Challenges/PDEBase/HamiltonJacobi/DiscountedCellEstimates.lean`
after whitespace normalization. Source lines 266–283 already construct the
solution on R^n and deduce periodicity, so using a whole-space candidate
class is justified rather than a weaker replacement for the torus result.

To verify the broadened class independently: boundedness and the subsolution
inequality bound H(y,p+q) above for every supergradient q; uniform coercivity
then bounds q. The standard cone test yields a global Lipschitz bound.
Divide the equation by positive lambda and apply comparison twice, using
uniform continuity of H on bounded momentum sets (periodicity and continuity
supply it). Existence comes from the periodic Perron solution. Thus every
bounded continuous solution is the torus lift. Boundedness is essential:
for n=1, H(y,q)=q², p=0 and lambda=1, both 0 and -y²/4 solve the classical
PDE, but the latter is unbounded and properly excluded.

The witness v may depend on n,H,p,lambda only, and no uniform bound on v
across lambda is claimed. For H(y,q)=‖q‖ and any lambda>0 the constant
v=-‖p‖/lambda is a concrete admissible solution; at p=0 it is zero. This
checks consistency of all assumptions, including nontrivial positive dimensions.
The target is the full uniqueness assertion used to define the named solution.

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
