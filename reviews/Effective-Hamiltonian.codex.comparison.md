# Fidelity comparison: Effective-Hamiltonian

## Source premises (recorded before reading the note or Lean)

For every continuous, integer-periodic, uniformly momentum-coercive H and every p in R^n, the unique c admitting a periodic Lipschitz viscosity corrector is denoted Hbar(p). The value depends on H,p, not the corrector or an existence proof. The source defines this only on the admissible Hamiltonians. Source: literature/books/Tran2021/chapter-periodic.tex:249–260; continuity at line 31, periodicity/coercivity at lines 71–78.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ (implicit finite dimension) | standing |
| H : ℝⁿ → ℝⁿ → ℝ | source |
| _hH : IsPeriodicCoerciveHamiltonian H | standing |
| p : ℝⁿ, argument of the effective Hamiltonian | source |
| continuous : Continuous (Function.uncurry H) | standing |
| periodic : H(y+k,p)=H(y,p) | source |
| k : Fin n → ℤ, universally quantified lattice shift | source |
| y : ℝⁿ, every spatial point in periodicity | source |
| p : ℝⁿ, every momentum in periodicity | source |
| coercive : ∀ M, ∃ R, ∀ y p, R ≤ ‖p‖ → M ≤ H y p | source |
| M : ℝ, every target level | source |
| R : ℝ, existential radius depending on H and M only | source |
| y : ℝⁿ, every spatial point in coercivity | source |
| p : ℝⁿ, every momentum in coercivity | source |
| R ≤ ‖p‖, coercivity premise | source |
| c : ℝ, bound variable of the epsilon predicate | source |
| v : ℝⁿ → ℝ, candidate function | source |
| y : ℝⁿ, every test point | source |
| y ∈ Set.univ | typing |
| q : ℝⁿ, every test slope | source |
| q ∈ D⁺v(y), for the subsolution inequality | source |
| q ∈ D⁻v(y), for the supersolution inequality | source |
| ε : ℝ in the differential definition | source |
| 0 < ε | source |
| z near y, universally in the neighborhood filter | source |
| z ∈ Set.univ in the relative differential | typing |
| ignored real value slot r of F(y,r,q) | typing |
| v is existential in IsCellConstant | source |
| Continuous v | source |
| IsPeriodic v, every integer shift k and point x | source |


Verdict: PASS

Source against note: the note confines the effective Hamiltonian to continuous periodic coercive H, matching Definition 4.4. Continuous periodic correctors yield the same constants as Lipschitz torus correctors: coercivity bounds their supergradients and hence their Lipschitz constant. No normalization of the corrector is imposed.

Note against Lean: `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:74` requires the proof `_hH` even though the body does not inspect it. Its body is `Classical.epsilon (IsCellConstant H p)`. The three fields of that proof, and the full existential predicate's differential tests, are included in the table. The move from choice on a theorem to epsilon is logged in `docs/SPEC_CHANGES.md:897` and changes neither the admitted inputs nor their value.

Separate definition verdicts: **body PASS**, **carrier PASS**, **representatives PASS** (the scalar constant is independent of which periodic lift represents a corrector), **characterization PASS**, **arbitrary-choice independence PASS**. In detail, `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485` proves existence and uniqueness with precisely hH and p; :493 applies `Classical.epsilon_spec`, and :500 identifies the value with any cell constant. The source independently supplies existence via discounted solutions, coercive Lipschitz bounds and compactness, and uniqueness via comparison and additive shifts. Thus the epsilon set is nonempty and a singleton at every admitted input. This is not a zero fallback or a choice over an empty set. Proof irrelevance also prevents dependence on the proof of hH.

The value depends only on H,p (and its dimension), not on a corrector, normalization, existence proof or radius of coercivity. For H(y,q)=‖q‖² the constant corrector yields Hbar(p)=‖p‖²; at n=0 the same characterization gives H(0,0). All fields are satisfiable, and there is no derivative, integral or division in the definition. This audit concerns the definition and its characterization, not a fresh verification of the entire existence proof.


## Mechanical checks and scope

The read-only `coherence.disguised_theorems` routine used by `mfg.py coherence` was run on these notes and their existing production-export closures: all requested declarations were present and no warning was returned. This avoids the full command's automatic export rebuild and file writes. The relevant source definitions were also inspected directly; no argument-free project proposition is assumed. No fresh compilation or kernel replay is claimed. No other auditor's comparison was read.

These are definitions, not substitutes for the chapter's existence, homogenization or nonuniqueness theorems; there is no challenge. The compact-support, L-infinity duality, vector-valued duality and L1 weak-compactness traps do not arise. The carriers are explicit finite-dimensional real Euclidean spaces (or the real line). The misprint list in `paper_registry/misprints/Tran2021.md` was checked; none changes these definitions. Form validation: `mfg.py audit-form`.
