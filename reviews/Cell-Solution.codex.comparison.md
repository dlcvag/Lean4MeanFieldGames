# Fidelity comparison: Cell-Solution

## Source premises (recorded before reading the note or Lean)

The cell equation at fixed p in R^n and c in R is H(y,p+Dv(y))=c on R^n/Z^n. Solutions are periodic Lipschitz functions, with the equation interpreted in the viscosity sense (all smooth touching tests, above and below, at every point). H is continuous, integer-periodic in y and uniformly coercive in momentum in the chapter. No additive normalization or uniqueness of v is assumed. Source: literature/books/Tran2021/chapter-periodic.tex:218–258 and 349–360.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ (implicit finite dimension) | standing |
| H : ℝⁿ → ℝⁿ → ℝ | source |
| p : ℝⁿ, fixed momentum | source |
| c : ℝ, proposed constant | source |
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


Verdict: PASS

Source against note: the note explicitly defines the equation predicate on all of Euclidean space and explicitly keeps continuity and periodicity outside it. It therefore does not assert that every function satisfying this predicate is a torus corrector. With those conditions restored in `IsCellConstant`, it is precisely the source's cell problem. The chapter's regularity and coercivity assumptions are needed for the cell theorem, not to write the differential inequalities.

Note against Lean: `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:53` instantiates the static equation with `H y (p + q) - c`. In `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:73` and :86 the inequalities have the correct directions and are both required at :98. On `Set.univ` the relative neighborhood filter is the ambient one. The epsilon definition at :50 and :61 is equivalent to the limsup/liminf definitions in `literature/books/Tran2021/chapter1-HJ.tex:392`; that source also states the continuous-function touching equivalence at :403 and the differential formulation at :475. There is no differentiation of a potentially nondifferentiable v.

Separate definition verdicts: **body PASS** (both tests and the momentum shift); **carrier PASS** (the explicitly stated unbundled equation predicate); **representatives PASS** (ordinary functions, with lattice invariance when periodicity is supplied); **characterization PASS** for the note's equation predicate and for continuous periodic correctors after restoring their advertised conditions; **choice PASS** (none).

Vacuity and boundaries: individual differential sets may be empty, as viscosity theory permits; continuity is not inferred from this predicate alone. At a differentiability point both sets consist of the gradient. For H(y,q)=‖q‖², p=0, v=0, the predicate holds at c=0 and fails at c=1, so it is not universally true. Adding a constant to v leaves the differentials unchanged. In dimension zero the test space is a singleton and the inequalities give H(0,0)=c. All statements are readable differential tests; there are no integrals, division or derivative fallbacks.


## Mechanical checks and scope

The read-only `coherence.disguised_theorems` routine used by `mfg.py coherence` was run on these notes and their existing production-export closures: all requested declarations were present and no warning was returned. This avoids the full command's automatic export rebuild and file writes. The relevant source definitions were also inspected directly; no argument-free project proposition is assumed. No fresh compilation or kernel replay is claimed. No other auditor's comparison was read.

These are definitions, not substitutes for the chapter's existence, homogenization or nonuniqueness theorems; there is no challenge. The compact-support, L-infinity duality, vector-valued duality and L1 weak-compactness traps do not arise. The carriers are explicit finite-dimensional real Euclidean spaces (or the real line). The misprint list in `paper_registry/misprints/Tran2021.md` was checked; none changes these definitions. Form validation: `mfg.py audit-form`.
