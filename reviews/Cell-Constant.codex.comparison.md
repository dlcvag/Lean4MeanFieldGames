# Fidelity comparison: Cell-Constant

## Source premises (recorded before reading the note or Lean)

For each fixed finite Euclidean dimension n, continuous H(y,q), integer-periodic in y and coercive in q uniformly in y, and each p in R^n, the cell theorem asserts a unique real c for which there exists a periodic Lipschitz viscosity solution v of H(y,p+Dv)=c. The existential v may depend on H,p,c; no normalization is required. Source: literature/books/Tran2021/chapter-periodic.tex:218–258, with standing continuity at line 31 and assumptions at lines 71–78.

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
| v is existential rather than an input | source |
| Continuous v | source |
| IsPeriodic v | source |
| k : Fin n → ℤ, every shift in IsPeriodic | source |
| x : ℝⁿ, every point in IsPeriodic | source |


Verdict: PASS

Source against note: the note accurately discloses that it uses continuous periodic correctors instead of Lipschitz torus correctors, and defines the predicate for arbitrary H. For the chapter's Hamiltonians these give exactly the same constants, not merely a sufficient condition. Indeed uniform coercivity at level c+1 bounds every supergradient q by R+‖p‖: H(y,p+q)≤c forces ‖p+q‖<R. The continuous-function supergradient criterion then makes v Lipschitz. This is the proof at `lean/PDEBase/HamiltonJacobi/CellProblem.lean:275`, and the source itself explains the automatic Lipschitz regularity at `literature/books/Tran2021/chapter-periodic.tex:332`. Conversely Lipschitz functions are continuous. This is an equivalent definition on the source domain, not a restriction of the theorem.

Note against Lean: `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:63` existentially quantifies v and conjoins exactly continuity, integer periodicity and the two cell-equation inequalities. Periodicity expands at `lean/AnalysisBase/Spec/Domains/Torus.lean:27` to every integer vector and every point. The static solution closure is the differential test definition at `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:50`–98, with all its binders listed above. No project structure with further fields is assumed here.

Separate definition verdicts: **body PASS**; **carrier PASS** (a predicate on H,p,c, with the extension beyond admissible H explicitly disclosed); **representatives PASS** (periodic continuous lifts descend to the torus and lift back); **characterization PASS** by the regularity argument above; **choice PASS** (existential assertion, no selected witness or default value).

The witness v may depend on H,p,c and is not normalized; this matches the source's nonuniqueness up to additive constants. H(y,q)=‖q‖², p=0, c=0, v=0 is a nonvacuous example. For the same H,p no nonzero c is admitted: at a periodic maximum and minimum, the constant test gives respectively 0≤c and 0≥c. There is no junk derivative or integral. At n=0 the predicate reduces to H(0,0)=c. The registered normalization misprint in the proof of Theorem 4.3 imposes no condition on this definition.


## Mechanical checks and scope

The read-only `coherence.disguised_theorems` routine used by `mfg.py coherence` was run on these notes and their existing production-export closures: all requested declarations were present and no warning was returned. This avoids the full command's automatic export rebuild and file writes. The relevant source definitions were also inspected directly; no argument-free project proposition is assumed. No fresh compilation or kernel replay is claimed. No other auditor's comparison was read.

These are definitions, not substitutes for the chapter's existence, homogenization or nonuniqueness theorems; there is no challenge. The compact-support, L-infinity duality, vector-valued duality and L1 weak-compactness traps do not arise. The carriers are explicit finite-dimensional real Euclidean spaces (or the real line). The misprint list in `paper_registry/misprints/Tran2021.md` was checked; none changes these definitions. Form validation: `mfg.py audit-form`.
