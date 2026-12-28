# Fidelity comparison: Strict-Extrema-Stability-Space-Time

## Source premises (recorded before reading Lean)

Source: `literature/books/Tran2021/chapter1-HJ.tex:624–654`. The source files were read from the shared literature collection; this worktree has no literature directory.

Continuous u and approximants u_epsilon on Euclidean space converge locally uniformly as epsilon tends to zero positively. A C1 test phi touches u at x0 and u-phi has a strict maximum (or minimum). For all sufficiently small epsilon there are nearby local extrema; a subsequence of their points converges to x0. The proof uses compact closed balls, a strict boundary gap, and continuity, not derivatives of phi.

## Comparison and independent mathematical check

The target at `lean/PDEBase/HamiltonJacobi/ViscosityStability.lean:65` and its challenge have identical signatures. The note accurately states the maxima-only subsequence conclusion, including every z_m lying inside the cylinder and genuine ambient local maxima. It does not assert existence at every original sequence index. The source's minimum case follows by negation, and the note explicitly says it only formalizes maxima here.

Independent proof of the disclosed generalization (plan.md section 14): the locally uniform limit v is continuous on the open cylinder. Choose successively smaller closed balls centred at the strict contact, contained in that cylinder. On each sphere the continuous difference has a positive gap below its central value. For all sufficiently large indices uniform convergence on the compact ball preserves the boundary gap, so a maximum of uk−φ occurs in the interior. Recursively select increasing indices and radii tending to zero. The selected maximizers converge to the centre. Thus only continuity of φ is needed, contact-height normalization is immaterial, and no global continuity of uk or v is used. The global continuity assumption on φ is weaker than the source's global C¹ hypothesis, not an extra source restriction.

Both σ and z may depend on the full approximating sequence, v, φ, domain and contact point. There is no quantitative radius/rate or canonical choice claim.

## Binder inventory

Rows apply to each occurrence of that binder in the targets covered here; variant-specific assumptions are marked. All outer parameters are universal unless explicitly listed as existential. Predicate expansions below include their quantifiers; no project-defined structure bundle is assumed.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| I : Set ℝ | ruled (plan.md section 14; local Euclidean generalization justified below) |
| hI : IsOpen I | ruled (plan.md section 14; local Euclidean generalization justified below) |
| u : sequence of space-time functions | ruled (plan.md section 14; local Euclidean generalization justified below) |
| v : limit function | source |
| φ : test function | source |
| t₀ : contact time | source |
| ht₀ : t₀ ∈ I | source |
| x₀ : contact position | source |
| hu_cont : each u k continuous on the cylinder | ruled (plan.md section 14; local Euclidean generalization justified below) |
| k : natural index in hu_cont | source |
| hφ_cont : Continuous φ | ruled (plan.md section 14; local Euclidean generalization justified below) |
| htend : local uniform convergence on the cylinder | ruled (plan.md section 14; local Euclidean generalization justified below) |
| hstrict : punctured-neighbourhood strict upper inequality | source |
| z : dummy point in the strictness hypothesis | typing |
| σ : existential strictly increasing map ℕ→ℕ | source |
| z : existential sequence of contact points | source |
| m : index in the domain and maximum conclusions | source |
| y : dummy variable in the local-maximum function | typing |

## Vacuity, junk values, readability and mechanical checks

Example: take I=(0,∞), t₀=1, x₀=0, φ=0 and u_k=v=−(t−1)²−‖x‖². Choose σ=id and z constantly (1,0). There are no project-defined predicates, bundles, derivatives, divisions or integrals in the signature. Definition-body/carrier/representative/choice checks are therefore not applicable beyond standard Mathlib notions. Strictness is essential: a flat limiting function with monotone perturbations can have no nearby local maxima. The theorem does not assume continuity of v redundantly. No Tran misprint affects Lemma 1.12.

The known compact-support/density, L∞ duality, vector-target and L¹ weak-compactness traps do not occur in these statements. Targets are concrete finite-dimensional real assertions. Where cutoffs enter the proof, their support is chosen inside an open neighbourhood; no restricted-measure support is substituted for this. No uniformity in an unstated parameter is claimed.

`mfg.py coherence` completed: 1097 notes, 0 problems. Its only message was the project-wide count of 426 upstream declarations without notes, not a warning about any of these statements. In particular it reported no argument-free Prop definition in these closures. Challenge and production signatures were compared as text after removing whitespace and agree for every target in this comparison; this is a statement audit, not a new kernel replay. No other system’s comparison was read.

Verdict: PASS — the target statements match the note’s mathematical Statement and the cited source content, with the explicitly justified scope differences above.

Form validation: `mfg.py audit-form` passed for this comparison using the requested shared tool, from the audited worktree. Only the eight requested comparison files were changed in the repository.
