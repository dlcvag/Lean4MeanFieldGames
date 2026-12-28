# Fidelity audit: Projected-Aubry-Set-Norm-Minus-Potential

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-weakkam.tex`, lines 17–29 and
1463–1766; bibliography key `tranHamiltonJacobiEquationsTheory2021` was
checked against `bibliography/mfgv10_nn.bib`. The source was read from the
main checkout's literature directory because this worktree has no literature directory.
The chapter assumes a finite-dimensional flat unit torus T^n, a C² Hamiltonian
H(x,p), and a single θ > 0 with θ I ≤ D²_pp H(x,p) ≤ θ⁻¹ I for every x,p.
The equation in this section is H(x,Du) = H̄(0), with fixed momentum P = 0.
Functions and test gradients are real-valued and Euclidean, respectively;
subsolution and supersolution mean viscosity subsolution and supersolution.
The critical level is determined by H, not an arbitrary energy. S(x,y) is
the supremum of v(x)−v(y) over all Lipschitz critical subsolutions on the torus;
the second argument is the vertex. A consists of vertices y for which
S(·,y) solves the equation on the entire torus.

At lines 1619–1637, H(x,p)=‖p‖−V(x), where V is any continuous torus
function with attained minimum zero. This example explicitly drops the
chapter C²/uniform-convexity assumptions. Its critical value is zero and
A is exactly {y : V(y)=0}. Nonnegativity and a zero point together encode
the minimum-zero assumption; no differentiability of V is required.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| n : ℕ | ruled (plan.md section 14, explicit Euclidean and periodic settings) | Finite Euclidean dimension; the harmless n = 0 extension is checked below. |
| V : E → ℝ | source | Arbitrary real potential on the torus, expressed by a periodic lift. |
| hV_cont : Continuous V | source | The source assumes only continuity. |
| hV_per : IsPeriodic V | standing | All integer translates have equal potential. |
| hV_nonneg : ∀ x, 0 ≤ V x | source | One half of min V = 0. |
| hV_zero : ∃ x, V x = 0 | source | The other half: a zero is actually attained. |
| x : E in hV_nonneg | source | Universal evaluation point. |
| x : E existential in hV_zero | source | A minimizing point, not prescribed in advance. |
| x,p : E in H(x,p)=‖p‖−V(x) | source | The exact Hamiltonian in Example 7.36. |
| v : E → ℝ existential in the IsCellConstant conclusion | source | A periodic cell solution at level zero exists. |
| Continuous v in the IsCellConstant conclusion | source | Source Lipschitz regularity implies this; coercivity gives the converse. |
| IsPeriodic v in the IsCellConstant conclusion | standing | The solution descends to the torus. |
| IsCellSolution H 0 0 v in the IsCellConstant conclusion | source | Both viscosity tests at the stated momentum and level. |
| y : E in {y : V y = 0} | source | Every point is characterized; equality of sets is two implications. |
| v : E → ℝ in periodicLipschitzSubsolutions | source | An arbitrary member of the source admissible class. |
| K : NNReal existential for each admissible v | source | A finite nonnegative Lipschitz constant; not a fixed constant required of the input class. |
| LipschitzWith K v | source | The source requirement v ∈ Lip(T^n), in periodic coordinates. |
| IsPeriodic v: ∀ k x, v (x+k)=v x | standing | All integer lattice vectors k and all x; equivalent to being a function on the torus. |
| IsStaticViscositySubsolution Set.univ (H−c) v | source | Global critical subsolution, not merely a punctured subsolution. |
| x ∈ Ω in each static viscosity predicate | source | Universally quantified test point. Ω is the displayed open set or all of E. |
| p ∈ frechetSuperdiffWithin Ω f x in each subsolution test | source | Every upper differential must satisfy H(x,p) ≤ the stated level. |
| p ∈ frechetSubdiffWithin Ω f x in each supersolution test | source | Every lower differential must satisfy H(x,p) ≥ the stated level. |
| ε : ℝ and 0 < ε in each Fréchet differential | source | For every positive ε the first-order error inequality holds near x. |
| z tending to x within Ω in each Fréchet differential | source | The eventual inequality is the ε-neighborhood form of Definition 1.7. |
| Euclidean inner product/norm instances; Fin n coordinates; NNReal carrier | typing | Standard finite-dimensional Euclidean structure and the nonnegative constant type, not mathematical restrictions. |
| Unused value argument in fun x _ p => H x p − c | typing | Fits the static PDE interface; the Hamiltonian does not depend on the value of f. |
| k : Fin n → ℤ in each IsPeriodic predicate | standing | Universal integer lattice vector. |
| x : E in each IsPeriodic predicate | standing | Universal evaluation point. |
| Membership x ∈ Ω in each viscosity test | source | Tests are imposed at every point of the displayed domain. |
| Membership p ∈ D⁺ or D⁻ in each applicable test | source | Only actual first-order upper or lower differentials are tested. |
| 0 < ε inside each applicable Fréchet differential | source | Every positive error tolerance; no fixed numerical tolerance. |
| Subsolution component of each IsCellSolution or IsStaticViscositySolution | source | H(x,p) minus the stated level is nonpositive for every upper differential. |
| Supersolution component of each IsCellSolution or IsStaticViscositySolution | source | H(x,p) minus the stated level is nonnegative for every lower differential. |

## Source against note and note against Lean

The note matches Example 7.36 and both conjuncts at
`Challenges/PDEBase/HamiltonJacobi/AubrySet.lean:91`. The hypotheses
nonnegativity plus an attained zero mean exactly min V=0, not merely an
infimum of zero on a noncompact space. The zero is not fixed at the origin.
No C², strict convexity, nonzero dimension, or prescribed cell solution is
assumed. The first conjunct states the critical value as IsCellConstant
at momentum zero; the second states equality of A with the zero set.
This is the full example, including its asserted critical value.
The exported theorem is an open challenge target, not a production proof.

Independent proof sketch: continuity and periodicity bound V, so H is
continuous, periodic, convex and uniformly coercive. The zero function
is a critical-level candidate subsolution. Cell existence gives a level c;
the subsolution comparison bounds it above by zero. At a zero of V,
continuity and the a.e. bound |Du|≤c+V exclude c<0, so c=0. If V(y)>0,
w=0 and q=0 are a strict lower-test witness, hence y∉A. If V(y)=0,
H(y,q)=‖q‖≥0 for every lower differential, so the vertex supersolution
test cannot fail; the metric properties supply all the other tests.
Thus y∈A iff V(y)=0. This is a periodic proof, not an unexamined invocation
of the nonperiodic Proposition 2.43. The note correctly flags that
limitation in the printed citation.

Witnesses and nonvacuity: the cell solution may depend on n,V, but the
critical value is exactly zero and the set equality has no choices.
V=0 satisfies the assumptions in every dimension. For n=1,
V(x)=1−cos(2πx) is a nontrivial instance with zero set ℤ in the lift.
For n=0, the attained zero forces V=0 on the singleton; the constant
solution and whole singleton Aubry set prove the conclusion directly.
This justifies that dimension endpoint under plan.md section 14.

## Definitions, conventions, and mechanical checks

Read the bodies in `lean/PDEBase/Spec/HamiltonJacobi/AubrySet.lean:43`,
`:55`, and `:65`, and their dependencies in
`lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43` and
`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:50`.
`IsPeriodic` means invariance under every integer lattice translation
(`lean/AnalysisBase/Spec/Domains/Torus.lean:27`). The only substantive
project structure used by the general-H theorem statements is
`IsPeriodicCoerciveHamiltonian`; its three fields are listed separately above.
The solution and admissibility predicates are explicit conjunctions, not
bundles hiding comparison, existence of an Aubry point, or the desired result.

I checked the source definitions of D⁺, D⁻ and viscosity solutions in
`literature/books/Tran2021/chapter1-HJ.tex:392` and `:475`.
The ε-neighborhood definitions have the correct signs. At z=x their
inequality is an equality, so using an unpunctured filter changes nothing.
All PDE domains used here are open (including the complement of the
translated integer lattice), so relative differentials are the ambient
ones. Lipschitz functions are continuous; a continuous periodic cell
solution is Lipschitz by coercivity. Thus omitting continuity from the bare
viscosity predicate does not lose it in the critical setting.

The real supremum defining S needs a separate check: a critical cell
solution supplies a member, and coercivity bounds every admissible slope
by a common constant L(H,c). Consequently
v(x)−v(y) ≤ L‖x−y‖ for every admissible v, so the set of increments is
nonempty and bounded above. Its supremum is a real mathematical supremum,
not Lean's zero fallback. At the critical level S is Lipschitz and periodic.
S(x,y+k)=S(x,y) and S(x+k,y)=S(x,y) follow term by term from periodicity;
there is no representative choice. No integral, division, `fderiv`, or
`Classical.choose` occurs in these target statements or their relevant
definitions. In particular they do not reach the epsilon-choice definition
of `effectiveHamiltonian`.

`mfg.py coherence` printed no mechanical warning for this statement or any
other statement in this batch. It reported only an out-of-date
`docs/ledger.csv` and the global informational count of 346 upstream
constants without notes. I did not rewrite the ledger. I also inspected
the exported local declaration closures: there is no argument-free
Prop-valued definition assumed as a theorem. This is a fidelity audit;
it neither records approval nor supplies a proof of an open target.

The named known traps about compact support on restricted measures,
L∞ duality, vector-valued duality, and weak compactness in L¹ do not occur:
there are no such spaces or hypotheses here. The relevant analogous traps
are an empty supremum, missing continuity, the order of S's arguments,
and confusing a torus set with its generally unbounded lift; these were
checked explicitly. The predicates and hypotheses translate directly into
standard finite-dimensional periodic viscosity PDE terminology.

Verdict: PASS

The example is transcribed in full, with the correct normalization,
regularity, quantifiers, critical value, and zero-set characterization.

Validation: `mfg.py audit-form` accepted this comparison. No audit or approval record was written.
