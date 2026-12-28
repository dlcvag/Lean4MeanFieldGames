# Fidelity audit: Effective-Hamiltonian-Characterization

Auditor: codex. Only the requested comparison is edited.

## Source premises (recorded before opening Lean or challenges)

Source: Tran (2021), `literature/books/Tran2021/chapter-periodic.tex`, 255–259, except where another chapter is explicitly named. The source files were read from the main checkout’s literature directory, which is absent in this worktree.

Standing conventions: Euclidean finite dimension, real scalar Hamiltonians, continuous viscosity solutions tested with C¹ functions, and torus functions represented by ℤⁿ-periodic lifts. Chapter 4 basic assumptions at lines 71–79 are periodicity and coercivity uniform in the spatial variable; continuity is stated at line 32.

Under continuous periodic uniformly coercive H, for each p the effective Hamiltonian is the unique real c admitting a periodic Lipschitz viscosity corrector. This is a characterization, not an arbitrary selection of one possible value.

## Source against note; note against Lean

The two theorems unpack Definition 4.4 into membership and uniqueness. They do not merely assert equality conditional on an unproved choice property. The first proof uses epsilon_spec with the established existsUnique_isCellConstant theorem; the second invokes uniqueness. The two production signatures match the challenge (their proof terms use := directly rather than := by).

Checked note: `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Characterization.md`. Challenge: `Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean`. Production declarations:

- `PDEBase.HamiltonJacobi.isCellConstant_effectiveHamiltonian` — `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:493`.
- `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_of_isCellConstant` — `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:500`.

The challenge imports specification modules rather than its solution. Signatures were compared as text (ignoring whitespace) and the direct-term/structure proof forms were inspected separately; there is no target weakening between the production declaration and challenge. This is a fidelity audit, not a fresh build or kernel replay.

## Binder and hypothesis table

Rows with a repeated role apply to each declaration of this note in which that role occurs. Existential/output binders and expanded project predicates are included as well as input hypotheses.

| Binder or hypothesis | Classification | Meaning and quantification |
|---|---|---|
| n : ℕ | standing | Arbitrary finite Euclidean dimension; Fin n indexes coordinates. |
| H | standing | Arbitrary real Hamiltonian on ℝⁿ × ℝⁿ. |
| hH | standing | The Chapter 4 basic assumptions, expanded below. |
| hH.continuous | standing | Joint continuity of (y,q) ↦ H(y,q). |
| hH.periodic | standing | For every integer vector k and all y,q, H(y+k,q)=H(y,q). |
| hH.coercive | standing | For every real M there exists real R, independent of y,q, such that ‖q‖≥R implies H(y,q)≥M. |
| k in hH.periodic | standing | Every vector in ℤⁿ. |
| y in hH.periodic/coercive | standing | Every spatial point. |
| q in hH.periodic/coercive | standing | Every momentum. |
| M in hH.coercive | standing | Every real level. |
| R in hH.coercive | standing | An existential radius depending on H,M,n. |
| R ≤ ‖q‖ | standing | The large-momentum antecedent. |
| p | source | Every fixed momentum, before selecting correctors or constants. |
| c (second theorem) | source | Any competing real cell constant. |
| hc | source | Existence of a continuous periodic viscosity corrector at c. |
| IsCellConstant: v | standing | An existential corrector, depending on H,p,c. |
| IsCellConstant: Continuous v | standing | Continuous representative, as in the source. |
| IsCellConstant: IsPeriodic v | standing | Integer-periodic lift of a torus function. |
| IsCellConstant: IsCellSolution H p c v | standing | Both viscosity inequalities for H(y,p+Dv)−c=0. |
| IsPeriodic: k | standing | Every integer lattice vector. |
| IsPeriodic: x | standing | Every spatial point; the body is f(x+k)=f(x). |
| Ω in the static predicates | standing | All ℝⁿ here unless the theorem explicitly supplies an open Ω. |
| F in the static predicates | standing | The displayed real equation, with the level moved to the left. |
| r in the equation operator | typing | Real value argument for the static PDE signature; used as λr or by F where stated, otherwise ignored because the cell equation is independent of the solution value. |
| u in the static predicates | standing | The function being tested; continuity is supplied separately. |
| x in the static predicates | standing | Every point of Ω. |
| x ∈ Ω | standing | Only points of the equation domain are tested. |
| q in the static predicates | standing | Every Fréchet supergradient for a subsolution, subgradient for a supersolution. |
| q ∈ D⁺Ωu(x) or q ∈ D⁻Ωu(x) | standing | Touching inequality, not a differentiability assumption on u. |
| δ in the relative differential | standing | Every positive error tolerance. |
| 0 < δ | standing | The small-error condition. |
| z in the relative differential | standing | All sufficiently close points of Ω, via the neighbourhood filter. |

## Constants and witnesses

The selected real depends only on H,p. Choice of corrector, proof of hH, and implementation of epsilon cannot change its value under the unique-existence theorem.

## Definitions

The targets are theorems. Their project-defined predicates were nevertheless unfolded for this audit. Static solution **body: PASS**: conjunction of the ≤0 superdifferential and ≥0 subdifferential tests (`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:73`, `:86`, `:98`). **Carrier/type: PASS**: real functions on finite Euclidean space. **Representative independence: PASS**: all domains used here are open (often all space), where relative and ambient differentials agree; periodicity is the literal integer-translation equation (`lean/AnalysisBase/Spec/Domains/Torus.lean:27`). **Characterization: PASS**: continuous functions and the source’s C¹ touching tests agree with these differentials by Tran’s Theorem 1.8; continuity is supplied or proved in these statements rather than hidden in the PDE predicate. **Arbitrary choice: PASS** for these predicates: none uses choice or a numerical fallback. Empty individual differential sets are legitimate, and do not make the full continuous solution notion vacuous. The Hamiltonian structure at `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43` has exactly the three fields listed in the table, with no solvability field. IsCellSolution at line 53 has the required shift p+q and sign −c. IsCellConstant at line 63 supplies continuity and periodicity. The epsilon definition at line 74 is used only under hH; existence and uniqueness in `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485` and characterization at lines 493 and 500 prevent an arbitrary or default cell level.

## Vacuity, junk values, endpoints and proof check

Definition body: PASS, epsilon selects from IsCellConstant. Carrier: PASS, the output is a real for each Euclidean momentum. Representative independence: PASS, periodic lifts give the same cell equation and real level. Characterization: PASS, membership plus uniqueness is exactly the source definition. Arbitrary choice/junk: PASS under hH; existence prevents fallback and uniqueness removes arbitrariness. docs/SPEC_CHANGES.md, 11 December 2026, records the move from choose to epsilon. H(y,q)=‖q‖² gives H̄(p)=‖p‖², not a fixed zero.

The hypotheses and conclusions are readable as the elementary PDE statements above. The known compact-support/density trap, L∞ duality trap, and L¹ weak-compactness trap are not used by these targets. All vector calculus here is real and finite-dimensional, so no missing infinite-dimensional target assumption is concealed. Any empty-set or zero-dimensional case mentioned above is separate from the substantive nonempty witnesses.

## Mechanical findings

`mfg.py coherence` was run read-only after verifying that the existing export is current. It reported no argument-free Prop warnings for any requested statement. It exited 1 for a stale `docs/ledger.csv` and eight missing Smooth-Periodic-Function note links; no records were regenerated. It reported no note-specific coherence problem for this note.

## Verdict

Verdict: PASS

The source, mathematical Statement, and formal targets agree in the stated scope.

Validation: `mfg.py audit-form` accepted this comparison’s verdict line and binder table. Only the requested comparison files were created; no audit or approval was recorded.
