# Fidelity comparison: Almost-Periodic-Coercive-Hamiltonian

## Source premises and quantifiers (recorded before Lean)

Source read first: `literature/books/Tran2021/chapter-almostperiodic.tex`, chapter 5, basic assumptions (5.3)-(5.4). Throughout, n is a finite spatial dimension, H: R^n × R^n → R is continuous, its translates in y are relatively compact in BUC(R^n × closedBall(0,R)) for every R>0, and H(y,q) tends to +infinity as |q|→infinity uniformly in y. No convexity is assumed unless explicitly added. Equations and inequalities are in the viscosity sense. BUC means bounded uniformly continuous real functions on the whole Euclidean space.

Definition of almost periodic H and the two basic assumptions: for every positive R, the whole translation orbit is relatively compact in the uniform norm on the momentum strip; uniform coercivity means for every real level A there is a radius beyond which H(y,q)≥A for every y. These are properties of H, not assumed cell solvability.

## Binder and hypothesis inventory

Rows expand the project predicates used by the statement; repeated occurrences use the same classification.

| Binder or hypothesis | Classification | Meaning and source correspondence |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension; Fin n supplies coordinates, including the harmless singleton case n=0. |
| H : ℝⁿ → ℝⁿ → ℝ | source | Hamiltonian, with space argument first. |
| hH.almostPeriodic | standing | IsAlmostPeriodicInSpace H, Definition 5.3. |
| R : ℝ in almostPeriodic | source | Universally quantified strip radius. |
| 0 < R | source | Positive radii exhaust momentum space. |
| h : bounded continuous strip function | typing | Witness packaging the restriction of H in the uniform-norm function space. |
| y in the restriction identity | source | Every spatial point. |
| p in closedBall 0 R | source | Every momentum in the closed strip. |
| h (y,p) = H y p | typing | The witness is the restriction, not an independently chosen Hamiltonian. |
| UniformContinuous h | source | The U in BUC. |
| z in translateInSpace h | source | Every spatial translation; momentum stays fixed. |
| IsCompact (closure (range (translateInSpace h))) | source | Relative compactness of the full translation orbit. |
| hH.coercive | standing | Uniform momentum coercivity, not any solvability axiom. |
| M : ℝ in coercive | source | Every energy threshold. |
| R : ℝ in coercive | source | Existential radius depending on H,M only. |
| y in coercive | source | Every spatial point, after the radius is chosen. |
| p in coercive | source | Every momentum, after the radius is chosen. |
| R ≤ norm p | source | Outside the radius. |
| M ≤ H y p | source | Uniform lower bound. |
| constructor argument almostPeriodic | source | First field of mk, not an additional assumption. |
| constructor argument coercive | source | Second field of mk, not an additional assumption. |

## Source against note; note against Lean

Definition 5.3 and the assumptions at `chapter-almostperiodic.tex:105` match the note. `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicCell.lean:38` has precisely the two listed fields; its generated constructor `mk` introduces exactly them. The AP predicate at `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean:50` includes BUC on every positive closed strip. Hence continuity is not accidentally missing: each point has a neighborhood inside a positive-radius strip. Compact closure in bounded continuous functions is equivalent to compact closure in BUC here, since uniform limits of uniformly continuous functions are uniformly continuous and the norms agree.

## Definition checks

Body: PASS, both intended assumptions are present. Carrier/type: PASS, concrete Euclidean space, no hidden theorem field. Representative independence: PASS, restrictions and translates are actual functions; the restriction witness is unique extensionally. Characterization: PASS, equivalent to the source's relatively compact BUC orbit and uniform coercivity. Arbitrary choice: PASS, this is a proposition; existential restriction witnesses have no effect on its truth.

Allowing a real radius without demanding positivity is equivalent: replace R by max R 1. Strict versus non-strict radius/level formulations are equivalent by enlarging the radius or energy threshold. H(y,q)=norm(q)^2 supplies a nonvacuous example in every positive dimension; H=0 fails coercivity there. No derivative, division or integral appears. The two field names make the contract readable.

## Shared semantic and mechanical checks

The citation key `tranHamiltonJacobiEquationsTheory2021` was checked in `bibliography/mfgv10_nn.bib`; the chapter TeX sources were read directly from `literature/books/Tran2021/`. No other auditor's comparison was read. `mfg.py coherence` printed no statement-specific or nullary-Prop warning. It exited 1 because the generated `docs/ledger.csv` is out of date, and separately reported 349 upstream declarations without notes. Those repository-wide findings were not repaired. This is a textual fidelity audit, not a fresh compilation or kernel replay; absence of a warning is not a completeness guarantee for the export.

The relevant project predicates were expanded rather than trusted by name. No field assumes the theorem being audited. EuclideanSpace is finite-dimensional real Euclidean space; no unsupported vector-valued or infinite-dimensional extension is used. For n=0 the space is a singleton: cell values are H(0,0), oscillation is zero, convexity/continuity are automatic, and coercivity is the vacuous large-radius tail on a bounded space. This harmless endpoint does not hide a failure in positive dimension. The compact-support, L-infinity-duality, and weak-L1-compactness traps do not arise in these statements.

Form validation: `mfg.py audit-form` accepts this comparison. No audit record or source file was changed.

Verdict: PASS
The cited mathematical statement and the note agree with the Lean contract, with the representation details justified above.
