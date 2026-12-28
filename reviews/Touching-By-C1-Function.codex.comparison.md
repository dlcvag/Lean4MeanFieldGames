# Fidelity comparison: Touching-By-C1-Function

## Source premises (recorded before reading Lean)

Source: `literature/books/foundations/Evans2010.pdf, printed pp. 584–586`. The source files were read from the shared literature collection; this worktree has no literature directory.

For every continuous real-valued u on R^n and every x0 at which u is differentiable, there exists a globally C1 real-valued v, equal to u at x0, such that u-v has a strict local maximum there. Equality of derivatives follows from differentiability and the extremum. Applying this to -u gives the minimum version. The witness may depend on the entire function and contact point; there is no uniform constant or uniqueness claim.

## Comparison and independent mathematical check

Both signatures at `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean:984` and `:1029` agree with `Challenges/PDEBase/HamiltonJacobi/ViscosityBasics.lean` and the note's two numbered assertions. Equality of values, global C¹ regularity and strict punctured-neighbourhood inequalities are all retained. The downward version is Evans's application to −u. There is no restriction to smooth u or a weak nonstrict conclusion.

Independent proof: subtract the affine tangent at x₀ and translate to zero. For the resulting f with f(0)=Df(0)=0, extend |f(x)|/‖x‖ continuously by zero at the origin. Its maximum over a closed radius-r ball is a continuous nondecreasing modulus ρ₂(r) vanishing at zero. Then v(x)=∫ from ‖x‖ to 2‖x‖ of ρ₂(s) ds + ‖x‖² is C¹, has zero jet at zero, and strictly exceeds f away from zero. Restore the affine part. The production proof uses this construction (in particular `ρ₂` at `ViscosityBasics.lean:745`), so the supremum is nonempty and bounded by compactness and the integral is of a continuous function.

There is a nonblocking error in the note's **Proof idea**, not its Statement: it defines ρ(r)=sup over ‖x‖≤r of |f(x)|/r and calls this nondecreasing. Counterexample to that auxiliary claim: f(x)=min(x²,1) on ℝ is continuous and differentiable at zero with zero derivative, but this ρ equals r for 0<r≤1 and 1/r for r≥1. Thus ρ(1)=1>ρ(2)=1/2. Evans instead takes the supremum of the pointwise quotient |f(x)|/|x|, extended by zero at zero. The note's displayed integral also differs from Evans's construction. This should be corrected in a later authorized edit; it does not invalidate either audited theorem or its source correspondence.

The witness v may depend on u, x₀ and dimension. No norm bound, support condition, uniqueness or simultaneous universal choice is asserted.

## Binder inventory

Rows apply to each occurrence of that binder in the targets covered here; variant-specific assumptions are marked. All outer parameters are universal unless explicitly listed as existential. Predicate expansions below include their quantifiers; no project-defined structure bundle is assumed.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | standing |
| u : EuclideanSpace ℝ (Fin n) → ℝ | source |
| hu : Continuous u | source |
| x₀ : point of Euclidean space | source |
| hdu : DifferentiableAt ℝ u x₀ | source |
| v : existential real-valued touching function | source |
| ContDiff ℝ 1 v in the witness | source |
| u x₀ = v x₀ in the witness | source |
| x : point in the punctured-neighbourhood strict inequality | source |

## Vacuity, junk values, readability and mechanical checks

Example: u=0, v=‖x−x₀‖² for above and v=−‖x−x₀‖² for below. At n=0 the punctured neighbourhood is empty, so strictness is vacuous in exactly the usual singleton-space sense; the C¹ witness and equality remain meaningful. No project-defined bundle or predicate, derivative value, integral or quotient occurs in the target signatures. Definition body/carrier/representative/choice checks are not applicable to new definitions here; standard Euclidean function types are used. Existential witness selection does not define a noncanonical object in the statement.

The known compact-support/density, L∞ duality, vector-target and L¹ weak-compactness traps do not occur in these statements. Targets are concrete finite-dimensional real assertions. Where cutoffs enter the proof, their support is chosen inside an open neighbourhood; no restricted-measure support is substituted for this. No uniformity in an unstated parameter is claimed.

`mfg.py coherence` completed: 1097 notes, 0 problems. Its only message was the project-wide count of 426 upstream declarations without notes, not a warning about any of these statements. In particular it reported no argument-free Prop definition in these closures. Challenge and production signatures were compared as text after removing whitespace and agree for every target in this comparison; this is a statement audit, not a new kernel replay. No other system’s comparison was read.

Verdict: PASS — the target statements match the note’s mathematical Statement and the cited source content, with the explicitly justified scope differences above.

Form validation: `mfg.py audit-form` passed for this comparison using the requested shared tool, from the audited worktree. Only the eight requested comparison files were changed in the repository.
