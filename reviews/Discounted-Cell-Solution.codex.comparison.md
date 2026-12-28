# Fidelity audit: Discounted-Cell-Solution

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

The object to define is this unique solution, not an arbitrary periodic function. The source defines it only for positive lambda and the standing Hamiltonians.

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
| `lam : ℝ`, including nonpositive values | ruled (docs/SPEC_CHANGES.md, 12 December 2026) | Recorded totalization; the source domain is lambda>0. |
| `p : ℝⁿ` | source | Arbitrary fixed momentum. |
| `0 < lam` branch condition | source | Selects precisely the source domain. |
| Output evaluation point `y : ℝⁿ` | source | All positions in the periodic lift. |
| Choice candidate `v : ℝⁿ → ℝ` | source | The solution being defined. |
| Choice predicate `Continuous v` | source | Continuity in the viscosity solution class. |
| Choice predicate `Bornology.IsBounded (Set.range v)` | source | Bounded continuous lift; periodic solutions have bounded range. |
| Choice predicate `IsStaticViscositySolution ... v` | source | The discounted equation, expanded in the table. |
| `IsPeriodic`: `k : Fin n → ℤ` | standing | Every integer shift. |
| `IsPeriodic`: `x : ℝⁿ` | source | Equality at every spatial point. |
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

Verdict: PASS — the body denotes the unique discounted solution on the source domain, and the nonpositive-discount convention is explicit.

The note accurately describes `lean/PDEBase/Spec/HamiltonJacobi/DiscountedCell.lean:34`.
It does not pretend that the zero branch solves the equation. The hH argument
is unused in the computational body, but remains a required argument of the
definition. The source's periodic solution exists under exactly these
assumptions; uniqueness among bounded continuous lifts identifies it with
the epsilon choice. The stronger whole-space characterization is justified
by coercivity and comparison, not by silently assuming periodicity.

Separate definition verdicts:

- **Body: PASS.** For lambda>0, `Classical.epsilon` selects a continuous,
  bounded solution of the exact equation lambda*v+H(y,p+Dv)=0.
- **Carrier/type: PASS.** The real-valued function on R^n is the periodic
  lift of the torus function. Its arguments retain hH, lambda and p.
- **Representatives: PASS.** It is a pointwise function, not an almost-everywhere
  class. Integer translates solve the same equation and uniqueness makes
  them equal, so descent to the torus is independent of representatives.
- **Characterization: PASS.** `DiscountedCellEstimates.lean:416` proves
  existence and uniqueness, and lines 432–480 use that existence to obtain
  the epsilon predicate and identify every other solution. This is more
  than mere consistency with the PDE.
- **Arbitrary choice: PASS on the source domain.** Uniqueness removes all
  dependence on the chosen candidate, and proof irrelevance removes any
  dependence on the proof hH. The value 0 for lambda≤0 is an arbitrary but
  declared totalization, recorded in `docs/SPEC_CHANGES.md:970`. No audited
  theorem uses that branch to claim a solution or an estimate.

For an independent check of the characterization, existence follows by
Perron with constant barriers ±sup_y|H(y,p)|/lambda. Coercivity bounds
supergradients of any bounded continuous solution, making it Lipschitz.
Discounted comparison then gives equality in both directions; integer
translation gives periodicity. This proves why the larger candidate set
selects exactly the source's solution. With H(y,q)=‖q‖, the selected function
is the nonzero constant -‖p‖/lambda when p≠0. Thus the definition does not
quietly collapse to zero. No challenge was requested for this definition.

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
