# Fidelity audit: Periodic-Metric-Subsolution-Properties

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

At lines 1487–1505, for every vertex y, S(·,y) is Lipschitz, is the maximal
solution off y with value zero at y, and S(y,y)=0. For all x,y,z,
S(x,z) ≤ S(x,y)+S(y,z). The Lipschitz bound may depend on H, and the
maximality comparison ranges over all solutions of that punctured problem.

## Source against note and permitted setting

The note identifies the correct printed result and expressly discloses the
weaker regularity assumptions. Remark 7.34 itself states the extension for
nonemptiness; it is not a blanket statement of all later theorems. The
extension of 7.31–7.40 is separately recorded in
`docs/proposals/TRAN-CH7-STATEMENTS.md:879`, owner decision 9, with the lift
and critical-value conventions in decisions 1 and 2. I read this record
in the main checkout, where that proposal is available. It is evidence
of a ruling, not an instruction to accept the mathematics. The proof
sketch below checks the extension independently.

The n = 0 case is also sound: E and its torus have one point; hc forces
c=H(0,0), all admissible functions are constant, S=0, and A is the whole
one-point space. Comparison and minimum formulas reduce to the displayed
pointwise statements, punctured domains are empty, and no open set off A
is nonempty. This justifies the endpoint under plan.md section 14.

## Binder and hypothesis table

E denotes EuclideanSpace ℝ (Fin n). Nested fields and logical components are expanded.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| n : ℕ | ruled (plan.md section 14, explicit Euclidean and periodic settings) | Finite Euclidean dimension; the harmless n = 0 extension is checked below. |
| H : E → E → ℝ, E = EuclideanSpace ℝ (Fin n) | standing | The real Hamiltonian on the periodic lift. |
| hH : IsPeriodicCoerciveHamiltonian H | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions 1, 2 and 9, 13 December 2026) | The complete bundle is expanded in the following three field rows. |
| hH.continuous : Continuous (Function.uncurry H) | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions 1, 2 and 9, 13 December 2026) | Joint continuity replaces the chapter C² assumption. |
| hH.periodic : ∀ k y p, H (y+k) p = H y p | standing | k ranges over Fin n → ℤ; y and p range independently over E. |
| hH.coercive : ∀ M, ∃ R, ∀ y p, R ≤ ‖p‖ → M ≤ H y p | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions 1, 2 and 9, 13 December 2026) | M,R are real; R depends on H,M but not on y,p. Uniform coercivity, not pointwise coercivity. |
| hconv : ∀ x, ConvexOn ℝ Set.univ (H x) | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions 1, 2 and 9, 13 December 2026) | Convexity in all momenta at every x; no strict convexity is smuggled in. |
| c : ℝ | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions 1, 2 and 9, 13 December 2026) | Critical energy represented as a parameter, constrained by hc or the given solution. |
| hc : IsCellConstant H 0 c | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions 1, 2 and 9, 13 December 2026) | Critical cell value, not an arbitrary supercritical energy. |
| v : E → ℝ existential inside hc | source | Cell solution witnessing the definition of the critical value, Chapter 4, Theorem 4.3/Definition 4.4. |
| Continuous v inside hc | source | Lipschitz in the source; continuity suffices because coercivity gives Lipschitz regularity. |
| IsPeriodic v inside hc | standing | The witness descends to the torus. |
| IsCellSolution H 0 c v inside hc | source | Both viscosity inequalities everywhere, with momentum exactly zero. |
| y : E in the first conjunct | source | Every vertex, quantified before the Lipschitz witness. |
| K : NNReal for S(·,y), LipschitzWith K S(·,y) | source | The bound may depend on H,c,y; the source asks only that each section be Lipschitz. |
| IsPeriodic S(·,y) | standing | Makes the section a function on the torus. |
| k : Fin n → ℤ in Ω_y; x ≠ y+k for every k | standing | Exactly the preimage of the punctured torus, not just E minus one point. |
| w : E → ℝ in maximality | source | Arbitrary punctured-domain competitor. |
| K_w : NNReal, LipschitzWith K_w w | source | The source Lipschitz class. |
| IsPeriodic w | standing | Torus competitor. |
| IsStaticViscositySubsolution Ω_y (H−c) w | source | Strengthens maximality among solutions using Remark 2.40 and Corollary 2.41, as the note discloses. |
| w y = 0 | source | The prescribed vertex value. |
| x : E in the maximality conclusion | source | Pointwise domination everywhere. |
| x : E in the triangle inequality | source | Arbitrary first endpoint. |
| y : E in the triangle inequality | source | Arbitrary intermediate endpoint. |
| z : E in the triangle inequality | source | Arbitrary last vertex. |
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
| k : Fin n → ℤ inside hH.periodic | standing | Every lattice translation. |
| y : E inside hH.periodic | standing | Every spatial point. |
| p : E inside hH.periodic | standing | Every momentum. |
| M : ℝ inside hH.coercive | source | Every energy threshold in uniform coercivity. |
| R : ℝ inside hH.coercive | source | A threshold radius, depending only on H,M. |
| y : E inside hH.coercive | source | Every spatial point, after R is fixed. |
| p : E inside hH.coercive | source | Every momentum, after R is fixed. |
| R ≤ ‖p‖ inside hH.coercive | source | The large-momentum condition for the energy bound. |
| x : E inside hconv | source | Convexity at every spatial point. |
| k : Fin n → ℤ in each IsPeriodic predicate | standing | Universal integer lattice vector. |
| x : E in each IsPeriodic predicate | standing | Universal evaluation point. |
| Membership x ∈ Ω in each viscosity test | source | Tests are imposed at every point of the displayed domain. |
| Membership p ∈ D⁺ or D⁻ in each applicable test | source | Only actual first-order upper or lower differentials are tested. |
| 0 < ε inside each applicable Fréchet differential | source | Every positive error tolerance; no fixed numerical tolerance. |
| Subsolution component of each IsCellSolution or IsStaticViscositySolution | source | H(x,p) minus the stated level is nonpositive for every upper differential. |
| Supersolution component of each IsCellSolution or IsStaticViscositySolution | source | H(x,p) minus the stated level is nonnegative for every lower differential. |

## Note against Lean, strength, and independent check

Target: `Challenges/PDEBase/HamiltonJacobi/AubrySet.lean:43`.
The export places this declaration in the challenge, not in production;
its proof is an open `sorry` target. The verdict concerns the contract.

All five clauses of the note occur in the challenge. In particular it
requires the equation off every translate of y, normalization S(y,y)=0,
maximality against every Lipschitz periodic punctured subsolution, and the
correct directed triangle inequality. It assumes none of these clauses.
Maximality among subsolutions is stronger than the printed maximality
among solutions, and the note explicitly explains the strengthening via
Remark 2.40 and Corollary 2.41 of Chapter 2; I checked that passage at
`literature/books/Tran2021/chapter2-HJ.tex:1525`.

Independent proof sketch: take the supremum of the normalized critical
subsolutions. The common coercive Lipschitz bound makes it finite,
Lipschitz and a global subsolution by stability. A failure of the
supersolution test away from the vertex permits a local Perron bump,
repeated at integer translates, contradicting maximality while preserving
the value at y. A Lipschitz punctured subsolution extends across the
isolated lattice points: it satisfies the PDE a.e. off this null set,
and convexity and continuity promote the a.e. inequality to the viscosity
inequality everywhere. Thus it is in the defining family after its zero
normalization. Finally, each increment v(x)−v(z) splits as
(v(x)−v(y))+(v(y)−v(z)), yielding the triangle inequality. These arguments
need only the ruled weak assumptions. Dimension zero is handled directly,
not by the null-set argument.

The Lipschitz constant may depend on H,c,y; in fact coercivity gives one
independent of y, although neither the printed theorem nor this statement
requires that stronger ordering. No constants depend on the competitor w
in the maximality conclusion. H=‖p‖²,c=0 gives S=0, and the potential
example gives nonconstant S. Row 16 of
`paper_registry/misprints/Tran2021.md` records duplicate equation labels;
the formal target writes the equations explicitly and is unaffected.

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

The source, disclosed rulings, note and Lean contract agree; the target
has the source strength and no excess hypothesis or operative junk value.

Validation: `mfg.py audit-form` accepted this comparison. No audit or approval record was written.
