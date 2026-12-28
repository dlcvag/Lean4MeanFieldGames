# Fidelity audit: Periodic-Homogenization-Cauchy

Auditor: codex. Only the requested comparison is edited.

## Source premises (recorded before opening Lean or challenges)

Source: Tran (2021), `literature/books/Tran2021/chapter-periodic.tex`, 430–447, 561–646, except where another chapter is explicitly named. The source files were read from the main checkout’s literature directory, which is absent in this worktree.

Standing conventions: Euclidean finite dimension, real scalar Hamiltonians, continuous viscosity solutions tested with C¹ functions, and torus functions represented by ℤⁿ-periodic lifts. Chapter 4 basic assumptions at lines 71–79 are periodicity and coercivity uniform in the spatial variable; continuity is stated at line 32.

For every continuous periodic uniformly coercive H and bounded uniformly continuous Lipschitz initial datum u₀, let uε be the unique viscosity solution of uε_t+H(x/ε,Duε)=0, ε>0. As ε↓0 the whole family converges locally uniformly on ℝⁿ×[0,∞) to the solution of u_t+H̄(Du)=0 with initial datum u₀. A locally uniform subsequential limit solves the effective equation by perturbed test functions; uniqueness then identifies all limits. The source does not impose global Lipschitz continuity of H in p.

## Source against note; note against Lean

This passes as the explicitly disclosed restricted statement allowed by plan.md section 7, not as complete coverage of Theorem 4.7. The Statement itself names the global momentum Lipschitz bound and the pre-existing solution family with uniform strip estimates; Fidelity explicitly says what is missing. For example H(y,q)=‖q‖² satisfies Tran’s assumptions but has no global momentum Lipschitz constant, so the last two targets do not cover it. The limit theorem retains the unrestricted Hamiltonian assumptions and only asks for an already convergent sequence. Source and note both distinguish the interior PDE from initial conditions.

Checked note: `vault/PDEBase/HamiltonJacobi/Periodic-Homogenization-Cauchy.md`. Challenge: `Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenization.lean`. Production declarations:

- `PDEBase.HamiltonJacobi.isViscositySolution_homogenization_limit` — `lean/PDEBase/HamiltonJacobi/PeriodicHomogenization.lean:512`.
- `PDEBase.HamiltonJacobi.effective_solution_unique` — `lean/PDEBase/HamiltonJacobi/PeriodicHomogenization.lean:668`.
- `PDEBase.HamiltonJacobi.homogenization_cauchy` — `lean/PDEBase/HamiltonJacobi/PeriodicHomogenization.lean:792`.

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
| I (limit theorem) | ruled (plan.md section 14, explicit Euclidean/periodic setting) | Arbitrary open time set. |
| hI | ruled (plan.md section 14, explicit Euclidean/periodic setting) | Openness of I. |
| ε : ℕ → ℝ | ruled (plan.md section 14, explicit Euclidean/periodic setting) | Sequence of microscopic scales. |
| hε | ruled (plan.md section 14, explicit Euclidean/periodic setting) | εk>0 for every k. |
| k in sequence hypotheses | ruled (plan.md section 14, explicit Euclidean/periodic setting) | Every natural index. |
| hε0 | ruled (plan.md section 14, explicit Euclidean/periodic setting) | εk→0. |
| u : ℕ → time × space → ℝ | ruled (plan.md section 14, explicit Euclidean/periodic setting) | Sequence of solutions. |
| ū (limit theorem) | ruled (plan.md section 14, explicit Euclidean/periodic setting) | Given locally uniform limit. |
| hu_cont | ruled (plan.md section 14, explicit Euclidean/periodic setting) | Continuity of each uk on I × ℝⁿ. |
| hu | ruled (plan.md section 14, explicit Euclidean/periodic setting) | Locally uniform convergence on I × ℝⁿ. |
| hsol (limit theorem) | ruled (plan.md section 14, explicit Euclidean/periodic setting) | Each uk solves the microscopic equation. |
| C : ℝ≥0 (last two theorems) | ruled (plan.md section 7, restricted statements and project lemmas) | Specified common momentum Lipschitz constant. |
| hLip | ruled (plan.md section 7, restricted statements and project lemmas) | Global momentum Lipschitz bound, uniform in y. |
| y in hLip | ruled (plan.md section 7, restricted statements and project lemmas) | Every spatial point. |
| w₁ | ruled (plan.md section 7, restricted statements and project lemmas) | First effective solution. |
| w₂ | ruled (plan.md section 7, restricted statements and project lemmas) | Second effective solution. |
| hb₁ | ruled (plan.md section 7, restricted statements and project lemmas) | First solution bounded and Lipschitz on every finite strip. |
| hb₂ | ruled (plan.md section 7, restricted statements and project lemmas) | Second solution bounded and Lipschitz on every finite strip. |
| u₀ | source | Common initial function. |
| hs₁ | source | First function solves the effective PDE. |
| hs₂ | source | Second function solves the effective PDE. |
| hi₁ | source | First function equals u₀ at t=0. |
| hi₂ | source | Second function equals u₀ at t=0. |
| _hu₀b | source | Existential bound M for u₀. |
| M in _hu₀b | source | A real bound independent of x. |
| x in _hu₀b | source | Every initial spatial point. |
| _hu₀L | source | Existential Lipschitz bound for u₀. |
| L in _hu₀L | source | A real constant independent of x,y. |
| x in _hu₀L | source | Every first spatial point. |
| y in _hu₀L | source | Every second spatial point. |
| uE | source | Given family indexed by real ε. |
| hsol (family theorem) | source | For every ε>0, uE ε solves the microscopic PDE. |
| hinit | source | For every ε>0 and x, uE ε(0,x)=u₀(x). |
| ε in hsol/hinit/hbd | source | Every real scale. |
| 0 < ε | source | Positive scales only. |
| x in initial equalities | source | Every spatial point. |
| hbd | ruled (plan.md section 7, restricted statements and project lemmas) | Family uniformly bounded and equi-Lipschitz on each finite strip. |
| T in hb₁/hb₂/hbd/output bound | ruled (plan.md section 7, restricted statements and project lemmas) | Every real terminal time. |
| M in strip bounds | ruled (plan.md section 7, restricted statements and project lemmas) | Existential bound after T and before points or ε. |
| L in strip bounds | ruled (plan.md section 7, restricted statements and project lemmas) | Existential Lipschitz constant after T and before points or ε. |
| P in strip bounds | ruled (plan.md section 7, restricted statements and project lemmas) | Every point of [0,T] × ℝⁿ. |
| P belongs to the strip | ruled (plan.md section 7, restricted statements and project lemmas) | Domain restriction for both estimates. |
| Q in strip bounds | ruled (plan.md section 7, restricted statements and project lemmas) | Every second point of the same strip. |
| Q belongs to the strip | ruled (plan.md section 7, restricted statements and project lemmas) | Domain restriction for the Lipschitz estimate. |
| P in uniqueness conclusion | source | Every point at nonnegative time. |
| P belongs to [0,∞) × ℝⁿ | source | No claim at negative time. |
| ū in family conclusion | source | Existential effective solution. |
| K in convergence conclusion | source | Every compact subset of nonnegative time × space. |
| IsCompact K | source | Compact test set for local uniform convergence. |
| K ⊆ [0,∞) × ℝⁿ | source | Includes the initial-time boundary. |
| ε→0⁺ filter | source | Right neighbourhoods of zero, not all real scales. |
| Viscosity predicate: φ | standing | Every real C¹ test function on time × ℝⁿ. |
| Viscosity predicate: ContDiff ℝ 1 φ | standing | Ensures the time and spatial test derivatives exist. |
| Viscosity predicate: t₀ | standing | Every time in I. |
| Viscosity predicate: t₀ ∈ I | standing | Interior equation time set, open in these uses. |
| Viscosity predicate: x₀ | standing | Every spatial point. |
| Viscosity predicate: local extremum | standing | Local maximum/minimum of u−φ relative to I × ℝⁿ. |
| Riesz map and canonical Euclidean instances | typing | Real finite-dimensional inner-product identification of spatial functionals with vectors; no additional assumption. |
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

The hbd constants are selected for each T before ε,P,Q, so compactness is genuinely uniform in ε. The limit ū is chosen before the compact set K. The family limit is along all ε↓0, not merely a selected subsequence. Initial-data bounds are redundant with the T=0 family bound, but are source assumptions rather than excess hypotheses.

## Definitions

The targets are theorems. Their project-defined predicates were nevertheless unfolded for this audit. Static solution **body: PASS**: conjunction of the ≤0 superdifferential and ≥0 subdifferential tests (`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:73`, `:86`, `:98`). **Carrier/type: PASS**: real functions on finite Euclidean space. **Representative independence: PASS**: all domains used here are open (often all space), where relative and ambient differentials agree; periodicity is the literal integer-translation equation (`lean/AnalysisBase/Spec/Domains/Torus.lean:27`). **Characterization: PASS**: continuous functions and the source’s C¹ touching tests agree with these differentials by Tran’s Theorem 1.8; continuity is supplied or proved in these statements rather than hidden in the PDE predicate. **Arbitrary choice: PASS** for these predicates: none uses choice or a numerical fallback. Empty individual differential sets are legitimate, and do not make the full continuous solution notion vacuous. The Hamiltonian structure at `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43` has exactly the three fields listed in the table, with no solvability field. IsCellSolution at line 53 has the required shift p+q and sign −c. IsCellConstant at line 63 supplies continuity and periodicity. The epsilon definition at line 74 is used only under hH; existence and uniqueness in `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485` and characterization at lines 493 and 500 prevent an arbitrary or default cell level. The evolutionary predicates in `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean` test globally C¹ functions at local extrema relative to the open time cylinder; all fderiv applications are to these smooth tests. A local test can be extended with a cutoff, so global test functions do not weaken the local PDE. The time component is evaluated at (1,0), the spatial component is composed with the spatial injection, and Riesz conversion is an isometric identification, not an extra assumption.

## Vacuity, junk values, endpoints and proof check

Proof sketch for the open-time-set generalization: any test point has a small compact cylinder inside I × ℝⁿ; Evans’s perturbed test function argument uses only this cylinder and a bounded periodic corrector. Thus disconnected I causes no problem. Uniform strip bounds give Arzelà–Ascoli compactness on a countable exhaustion; stability identifies every subsequential limit and Lipschitz comparison makes it unique, yielding whole-family convergence. H=‖q‖, u₀=0,uE=0 realizes every hypothesis. ε⁻¹ is used only with ε>0; negative/zero values of the indexed family do not affect the right-hand limit. C¹ test functions and the Riesz isometry avoid derivative fallback and wrong gradient types. No L¹ boundedness-to-weak-compactness inference is used.

The hypotheses and conclusions are readable as the elementary PDE statements above. The known compact-support/density trap, L∞ duality trap, and L¹ weak-compactness trap are not used by these targets. All vector calculus here is real and finite-dimensional, so no missing infinite-dimensional target assumption is concealed. Any empty-set or zero-dimensional case mentioned above is separate from the substantive nonempty witnesses.

## Mechanical findings

`mfg.py coherence` was run read-only after verifying that the existing export is current. It reported no argument-free Prop warnings for any requested statement. It exited 1 for a stale `docs/ledger.csv` and eight missing Smooth-Periodic-Function note links; no records were regenerated. It reported no note-specific coherence problem for this note.

## Verdict

Verdict: PASS

The source, mathematical Statement, and formal targets agree in the stated scope.

Validation: `mfg.py audit-form` accepted this comparison’s verdict line and binder table. Only the requested comparison files were created; no audit or approval was recorded.
