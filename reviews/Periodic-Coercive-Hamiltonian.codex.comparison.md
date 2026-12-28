# Fidelity comparison: Periodic-Coercive-Hamiltonian

## Source premises (recorded before reading the note or Lean)

H is a continuous function R^n x R^n to R. For every y,p and integer vector k, H(y+k,p)=H(y,p). For every real level M there exists a radius R, independent of y, such that |p|>=R implies H(y,p)>=M for every y,p. No convexity or differentiability is required. Source: literature/books/Tran2021/chapter-periodic.tex:31,71–78.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ (implicit finite dimension) | standing |
| H : ℝⁿ → ℝⁿ → ℝ | source |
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


Verdict: PASS

Source against note and note against Lean: `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43` has exactly three fields: joint continuity, integer periodicity and uniform coercivity. The constructor `.mk` takes n,H and these same three proofs, with no extra field or hidden theorem. Joint continuity is the source's standing assumption at `literature/books/Tran2021/chapter-periodic.tex:31`; the other two are its displayed basic assumptions. The order ∀M ∃R ∀y ∀p matters: R cannot depend on y or p. No convexity, smoothness or Lipschitz modulus is smuggled in.

Separate definition verdicts: **body PASS**; **carrier/type PASS**, a proposition about a finite-dimensional Hamiltonian; **representatives PASS**, since integer translations are exactly those of the quotient and the momentum is not quotiented; **characterization PASS**, since this is the quantified uniform limit to positive infinity; **choice PASS**, because the structure stores propositions, not an arbitrarily selected radius. The constructor introduces no stronger assumption than its fields.

The source's strict-radius formulation and the Lean non-strict one are equivalent by increasing a radius by one; an unrestricted real radius can be replaced by max(R,0). Thus no endpoint or positivity issue arises. H(y,p)=‖p‖² is a witness. In positive dimension H(y,p)=-‖p‖ fails coercivity by taking arbitrarily large p. The zero-dimensional case is expressly explained by the note: the escape-to-infinity condition is vacuous on a singleton (R=1), consistent with the limit formulation; continuity and periodicity hold. This does not make the positive-dimensional class vacuous. No junk operations occur. All fields have standard mathematical meanings.


## Mechanical checks and scope

The read-only `coherence.disguised_theorems` routine used by `mfg.py coherence` was run on these notes and their existing production-export closures: all requested declarations were present and no warning was returned. This avoids the full command's automatic export rebuild and file writes. The relevant source definitions were also inspected directly; no argument-free project proposition is assumed. No fresh compilation or kernel replay is claimed. No other auditor's comparison was read.

These are definitions, not substitutes for the chapter's existence, homogenization or nonuniqueness theorems; there is no challenge. The compact-support, L-infinity duality, vector-valued duality and L1 weak-compactness traps do not arise. The carriers are explicit finite-dimensional real Euclidean spaces (or the real line). The misprint list in `paper_registry/misprints/Tran2021.md` was checked; none changes these definitions. Form validation: `mfg.py audit-form`.
