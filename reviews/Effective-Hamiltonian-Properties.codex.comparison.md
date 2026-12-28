# Fidelity audit: Effective-Hamiltonian-Properties

Auditor: codex. Only the requested comparison is edited.

## Source premises (recorded before opening Lean or challenges)

Source: Tran (2021), `literature/books/Tran2021/chapter-periodic.tex`, 656–738, except where another chapter is explicitly named. The source files were read from the main checkout’s literature directory, which is absent in this worktree.

Standing conventions: Euclidean finite dimension, real scalar Hamiltonians, continuous viscosity solutions tested with C¹ functions, and torus functions represented by ℤⁿ-periodic lifts. Chapter 4 basic assumptions at lines 71–79 are periodicity and coercivity uniform in the spatial variable; continuity is stated at line 32.

For every continuous periodic uniformly coercive H, H̄ is continuous and coercive, and for every p its value lies between min_y H(y,p) and max_y H(y,p). If H(y,·) is globally C-Lipschitz uniformly in y, H̄ is C-Lipschitz. If H is locally Lipschitz in momentum uniformly in y, H̄ is locally Lipschitz. Local constants can depend on the momentum ball and H.

## Source against note; note against Lean

The note includes all five source claims. The global constant is preserved exactly, as in the source proof. Closed balls centered at zero of every radius are equivalent to local Lipschitz regularity uniformly in y, by finite subcovers on compact momentum balls. Negative-radius balls are empty and impose nothing beyond the positive-radius statements. The rough bounds use real infimum/supremum over periodic lifts.

Checked note: `vault/PDEBase/HamiltonJacobi/Effective-Hamiltonian-Properties.md`. Challenge: `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean`. Production declarations:

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_rough_bounds` — `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:313`.
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_coercive` — `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:345`.
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.continuous_effectiveHamiltonian` — `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:699`.
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.lipschitzWith_effectiveHamiltonian` — `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:420`.
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.lipschitzOnWith_effectiveHamiltonian` — `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonian.lean:442`.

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
| y in rough bounds | source | All spatial points in each indexed extremum. |
| M in output coercivity | source | Every real requested level. |
| R in output coercivity | source | Radius depending on H,M,n. |
| p in output coercivity | source | Every momentum. |
| R ≤ ‖p‖ in output coercivity | source | Large-momentum condition. |
| C : ℝ≥0 (global Lipschitz) | source | Specified uniform constant. |
| hLip (global) | source | For every y, H(y,·) is C-Lipschitz. |
| y in global hLip | source | Every spatial point, with the same C. |
| hLip (local) | source | Lipschitz on every closed momentum ball uniformly in y. |
| R in local hLip | source | Every real radius. |
| L in local hLip | source | Existential nonnegative constant for this R, before y. |
| y in local hLip | source | Every spatial point. |
| ρ in conclusion | source | Every real output radius. |
| L in conclusion | source | Existential nonnegative constant depending on H,ρ,n. |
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

R may depend on M,H,n, never p. The global conclusion uses the input C. Local output L may depend on ρ and H, including the coercivity radius needed to control corrector gradients; the statement correctly does not claim the same local input constant on the same ball.

## Definitions

The targets are theorems. Their project-defined predicates were nevertheless unfolded for this audit. Static solution **body: PASS**: conjunction of the ≤0 superdifferential and ≥0 subdifferential tests (`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:73`, `:86`, `:98`). **Carrier/type: PASS**: real functions on finite Euclidean space. **Representative independence: PASS**: all domains used here are open (often all space), where relative and ambient differentials agree; periodicity is the literal integer-translation equation (`lean/AnalysisBase/Spec/Domains/Torus.lean:27`). **Characterization: PASS**: continuous functions and the source’s C¹ touching tests agree with these differentials by Tran’s Theorem 1.8; continuity is supplied or proved in these statements rather than hidden in the PDE predicate. **Arbitrary choice: PASS** for these predicates: none uses choice or a numerical fallback. Empty individual differential sets are legitimate, and do not make the full continuous solution notion vacuous. The Hamiltonian structure at `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43` has exactly the three fields listed in the table, with no solvability field. IsCellSolution at line 53 has the required shift p+q and sign −c. IsCellConstant at line 63 supplies continuity and periodicity. The epsilon definition at line 74 is used only under hH; existence and uniqueness in `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485` and characterization at lines 493 and 500 prevent an arbitrary or default cell level.

## Vacuity, junk values, endpoints and proof check

The range of H(·,p) is nonempty compact by periodicity and continuity; both real extrema are genuine and attained. Constant test functions at maxima/minima of the periodic corrector give the rough bounds. Compactness of normalized correctors gives continuity; discounted comparison gives the Lipschitz bounds. H=‖q‖² witnesses the basic and local claims, H=‖q‖ witnesses the global claim. H̄ is justified by characterization, not an arbitrary choice.

The hypotheses and conclusions are readable as the elementary PDE statements above. The known compact-support/density trap, L∞ duality trap, and L¹ weak-compactness trap are not used by these targets. All vector calculus here is real and finite-dimensional, so no missing infinite-dimensional target assumption is concealed. Any empty-set or zero-dimensional case mentioned above is separate from the substantive nonempty witnesses.

## Mechanical findings

`mfg.py coherence` was run read-only after verifying that the existing export is current. It reported no argument-free Prop warnings for any requested statement. It exited 1 for a stale `docs/ledger.csv` and eight missing Smooth-Periodic-Function note links; no records were regenerated. It reported no note-specific coherence problem for this note.

## Verdict

Verdict: PASS

The source, mathematical Statement, and formal targets agree in the stated scope.

Validation: `mfg.py audit-form` accepted this comparison’s verdict line and binder table. Only the requested comparison files were created; no audit or approval was recorded.
