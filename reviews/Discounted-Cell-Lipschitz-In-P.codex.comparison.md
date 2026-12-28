# Fidelity audit: Discounted-Cell-Lipschitz-In-P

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

Lemma 4.38(i), lines 2436–2466, adds a fixed uniform bound
|H(y,p)-H(y,q)| <= C|p-q| for every y,p,q (lines 2420–2423).
For every lambda > 0 and all p,q,y, lambda |v^lambda(y,p)-v^lambda(y,q)|
<= C|p-q|. The same Hamiltonian Lipschitz constant works; it is independent
of lambda,p,q,y. Taking lambda to zero gives the effective-Hamiltonian bound.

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
| `C : ℝ≥0` | source | The fixed uniform momentum Lipschitz constant; allowing zero is harmless. |
| `hLip` | source | Uniform Lipschitz assumption, chapter-periodic.tex:2420–2423. |
| `y : ℝⁿ` inside `hLip` | source | Every position with the same C. |
| `q : ℝⁿ` | source | Second arbitrary momentum. |
| `wp : ℝⁿ → ℝ` | source | Solution at p. |
| `wq : ℝⁿ → ℝ` | source | Solution at q. |
| `hwp_cont` | source | Continuity of wp. |
| `hwp_bdd` | source | Boundedness of wp. |
| `hwp` | source | Discounted PDE at p. |
| `hwq_cont` | source | Continuity of wq. |
| `hwq_bdd` | source | Boundedness of wq. |
| `hwq` | source | Discounted PDE at q. |
| Conclusion `y : ℝⁿ` in both declarations | source | Uniform pointwise estimate at all positions. |
| Choice candidate `v : ℝⁿ → ℝ` | source | The solution being defined. |
| Choice predicate `Continuous v` | source | Continuity in the viscosity solution class. |
| Choice predicate `Bornology.IsBounded (Set.range v)` | source | Bounded continuous lift; periodic solutions have bounded range. |
| Choice predicate `IsStaticViscositySolution ... v` | source | The discounted equation, expanded in the table. |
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

Verdict: PASS — the exact uniform momentum estimate of Lemma 4.38(i) is present, including its specialization to the canonical solution.

The signatures at `lean/PDEBase/HamiltonJacobi/DiscountedCellEstimates.lean:296`
and line 507 match their challenge targets. They place the same positive
lambda on both equations and bound lambda times the absolute difference,
with C times the Euclidean norm of p-q. The note transcribes both statements.
The generic solutions are not an extra assumption needed to obtain the
source result: the second theorem supplies the named solutions, whose
existence is proved separately. Whole-space uniqueness identifies them
with the periodic lifts. The effective-Hamiltonian corollary is explicitly
assigned to a different note, so this note does not claim to restate that
additional conclusion here.

C is the input Lipschitz constant of H, independent of lambda,p,q,y and of
the candidate solutions. The source proof at lines 2459–2466 gives exactly
this constant: translating the q-solution vertically by
±C‖p-q‖/lambda yields barriers for the p-equation. Comparison, followed by
multiplication by positive lambda, gives the Lean bound. Thus allowing
C=0 and using a specified nonnegative constant does not lose the source's
existential positive bound (one can enlarge any bound). For positive
spatial dimension C=0 is incompatible with coercivity, but C=1 and
H(y,q)=‖q‖ give a nonempty hypothesis class and the reverse triangle
inequality proves the asserted estimate directly. At p=q the estimate
correctly forces equality. No division is hidden in the conclusion; the
barrier proof divides only by lambda>0. The canonical choice has the
proved existence/uniqueness characterization at lines 416–480.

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
