# Fidelity audit: Periodic-Metric-Subsolution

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

At lines 1475–1483, for every x,y ∈ T^n, define S(x,y) as the supremum
of v(x)−v(y) over all Lipschitz critical subsolutions. The family is
nonempty by the critical cell problem and has bounded increments by
coercivity. Neither zero truncation nor symmetry is in the definition.

## Binder and hypothesis table

The table expands the definition body, not just its parameter list.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| n : ℕ | ruled (plan.md section 14, explicit Euclidean and periodic settings) | Finite Euclidean dimension; the harmless n = 0 extension is checked below. |
| H : E → E → ℝ | standing | Hamiltonian variable; the definition is a total extension, with source interpretation under the section assumptions. |
| c : ℝ | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions 1, 2 and 9, 13 December 2026) | The parameter replaces H̄(0); fidelity to the source is at the critical value. |
| x : E | source | Evaluation point of the directed potential. |
| y : E | source | Fixed vertex; the argument order is not reversed. |
| v in the image defining sSup | source | Ranges over every admissible function, with increment v(x)−v(y). |
| v : E → ℝ in periodicLipschitzSubsolutions | source | An arbitrary member of the source admissible class. |
| K : NNReal existential for each admissible v | source | A finite nonnegative Lipschitz constant; not a fixed constant required of the input class. |
| LipschitzWith K v | source | The source requirement v ∈ Lip(T^n), in periodic coordinates. |
| IsPeriodic v: ∀ k x, v (x+k)=v x | standing | All integer lattice vectors k and all x; equivalent to being a function on the torus. |
| IsStaticViscositySubsolution Set.univ (H−c) v | source | Global critical subsolution, not merely a punctured subsolution. |
| x ∈ Ω in each static viscosity predicate | source | Universally quantified test point. Ω is the displayed open set or all of E. |
| p ∈ frechetSuperdiffWithin Ω f x in each subsolution test | source | Every upper differential must satisfy H(x,p) ≤ the stated level. |
| ε : ℝ and 0 < ε in each Fréchet differential | source | For every positive ε the first-order error inequality holds near x. |
| z tending to x within Ω in each Fréchet differential | source | The eventual inequality is the ε-neighborhood form of Definition 1.7. |
| Euclidean inner product/norm instances; Fin n coordinates; NNReal carrier | typing | Standard finite-dimensional Euclidean structure and the nonnegative constant type, not mathematical restrictions. |
| Unused value argument in fun x _ p => H x p − c | typing | Fits the static PDE interface; the Hamiltonian does not depend on the value of f. |
| k : Fin n → ℤ in each IsPeriodic predicate | standing | Universal integer lattice vector. |
| x : E in each IsPeriodic predicate | standing | Universal evaluation point. |
| Membership x ∈ Ω in each viscosity test | source | Tests are imposed at every point of the displayed domain. |
| Membership p ∈ D⁺ or D⁻ in each applicable test | source | Only actual first-order upper or lower differentials are tested. |
| 0 < ε inside each applicable Fréchet differential | source | Every positive error tolerance; no fixed numerical tolerance. |

## Source against note and note against Lean

The production definition is at `lean/PDEBase/Spec/HamiltonJacobi/AubrySet.lean:55`.
There is no separate challenge for this definition. The note states the
actual body and explains the periodic lift and parameterized level.
Owner decisions 1 and 2 at `docs/proposals/TRAN-CH7-STATEMENTS.md:879`
were checked in the main checkout. No source hypothesis is hidden as a
field in this definition.

Body verdict: PASS. The image-set supremum is exactly the printed
supremum of v(x)−v(y), with the second slot the vertex. There is no
absolute value, positive-part operation, symmetry requirement, restriction
to selected subsolutions, or omission of periodicity.

Carrier/type verdict: PASS. The value is a real number. The source's
critical setting ensures a nonempty, bounded-above set of increments,
so a real supremum is the correct carrier. The note explicitly says
that the total Lean extension returns zero for an empty or unbounded
set. It does not present that convention as an extended-real supremum.

Representative-independence verdict: PASS. Periodicity of each v makes
every increment unchanged when x or y is separately shifted by an integer
vector, so S descends in both arguments. No section choice is used.

Characterization verdict: PASS on the stated source domain. A critical
cell solution supplies an admissible function; uniform coercivity bounds
all admissible gradients and hence all increments. The supremum therefore
has its ordinary least-upper-bound characterization and is the source S,
not merely one possible subsolution. The generalized H,c definition is
transparent about its out-of-domain behavior.

Arbitrary-choice verdict: PASS with the disclosed totalization. Real sSup
has a fixed zero fallback outside its mathematical domain, but the
critical hypotheses in every general-H target exclude that case. A
concrete check is H=‖p‖²,c=−1: the class is empty and the defined S=0;
this does not claim a metric solution at that energy. H=‖p‖²,c=0 gives
S=0 for a different reason: its set of increments is {0}. At n=0 the
increment set is {0} when admissible and empty otherwise, so the
critical specialization is correct. No Classical.choose is involved.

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

The definition characterizes the source object at the declared critical
setting, with a faithful carrier and explicit conventions outside it.

Validation: `mfg.py audit-form` accepted this comparison. No audit or approval record was written.
