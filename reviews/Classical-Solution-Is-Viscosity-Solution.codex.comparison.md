# Fidelity comparison: Classical-Solution-Is-Viscosity-Solution

## Source premises (recorded before reading Lean)

Source: `literature/books/foundations/Evans2010.pdf, printed pp. 583–584`. The source files were read from the shared literature collection; this worktree has no literature directory.

For a C1 classical solution of the Cauchy problem with bounded uniformly continuous values on finite strips, every smooth test at an interior local maximum or minimum has the same first derivatives as the solution. Hence the corresponding viscosity inequality holds. All interior points and tests are universal. The proof is local and uses only pointwise differentiability; it does not take a limit in the Hamiltonian.

## Comparison and independent mathematical check

The three targets at `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean:146`, `:173`, `:202` agree with `Challenges/PDEBase/HamiltonJacobi/ViscosityClassical.lean`. Their pointwise PDE hypotheses have respectively ≤0, ≥0 and =0, and their conclusions have the matching viscosity predicate. The note's Statement specifies joint differentiability at every cylinder point; this is not a silent assumption of only separate differentiability.

The local proof justifies the generalization from Evans's C¹ classical Cauchy solutions under plan.md section 14. At a relative test extremum, openness makes it ambient. Fermat applied to the differentiable difference gives Du=Dφ. Composing the derivative with the time and spatial inclusions identifies both partial derivatives, so the classical inequality immediately becomes the test inequality. Neither derivative continuity, Hamiltonian continuity, bounded uniform continuity nor an initial datum enters this substitution. Pointwise differentiability also supplies continuity locally. The note expressly discloses these changes and the interior domain. The 3 December 2026 entry of docs/SPEC_CHANGES.md confirms why hI became necessary after the switch to relative extrema.

All data and PDE evaluation points are universal; the conclusion has no witness, numerical constant or rate. This is the complete classical-to-viscosity implication for the library's interior notion.

## Binder inventory

Rows apply to each occurrence of that binder in the targets covered here; variant-specific assumptions are marked. All outer parameters are universal unless explicitly listed as existential. Predicate expansions below include their quantifiers; no project-defined structure bundle is assumed.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ (n for static/touching statements) | standing |
| I : Set ℝ, arbitrary time domain | ruled (plan.md section 14; local Euclidean generalization justified below) |
| hI : IsOpen I | ruled (plan.md section 14; local Euclidean generalization justified below) |
| H : time, position and spatial covector ↦ real Hamiltonian | ruled (plan.md section 14; local Euclidean generalization justified below) |
| u : real-valued function on space-time | source |
| hdu : joint differentiability at every (t,x) with t∈I | ruled (plan.md section 14; local Euclidean generalization justified below) |
| hpde : pointwise ≤0 / ≥0 / =0 for the three targets | source |
| t : time quantified in hdu and hpde | source |
| t ∈ I in hdu and hpde | source |
| x : spatial point quantified in hdu and hpde | source |
| Definition test φ : space-time → ℝ, universally quantified | source |
| Definition hypothesis ContDiff ℝ 1 φ | ruled (docs/SPEC_CHANGES.md, 3 December 2026; C¹ convention and open-set bridge) |
| Definition contact time t₀ : ℝ | source |
| Definition membership t₀ ∈ I | source |
| Definition contact position x₀ : ℝᵈ | source |
| Definition local maximum hypothesis for subsolutions | source |
| Definition local minimum hypothesis for supersolutions | source |
| IsViscositySolution first conjunct: subsolution inequality for every test | source |
| IsViscositySolution second conjunct: supersolution inequality for every test | source |
| Dummy p in extrema, q in uncurried continuity, s/y in partial derivatives | typing |

## Definition checks

Body: PASS. `IsViscositySubsolution` and `IsViscositySupersolution` in `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean:56` and `:75` test the correct sign of Dφ(1,0)+H(t,x,Dφ∘inr); `IsViscositySolution` at line 92 is their conjunction. Carrier: PASS, real finite-dimensional space-time and real continuous linear spatial covectors, identified isometrically with gradients. Representative independence: PASS, relative extrema depend only on values on the cylinder, and all contact points are interior here. Characterization: PASS for the interior PDE predicate with regularity supplied separately; initial data are not part of this predicate. Smooth and C¹ tests are equivalent under the continuity assumptions where that equivalence is invoked. Arbitrary choice: PASS, no chosen witness or fallback enters these predicate bodies. No hidden structure fields add a premise.

## Vacuity, junk values, readability and mechanical checks

H=0 and u=0 on I=(0,1) satisfy the assumptions. The derivative hypotheses rule out all junk partial derivatives. Openness cannot be dropped with these definitions: on I={0}, u=H=0 satisfy the classical equality but φ(t,x)=t is an upper test with residual 1. The actual theorem excludes that case. Empty I gives a legitimate vacuous PDE implication, not an existence result. No integrals or divisions occur.

The known compact-support/density, L∞ duality, vector-target and L¹ weak-compactness traps do not occur in these statements. Targets are concrete finite-dimensional real assertions. Where cutoffs enter the proof, their support is chosen inside an open neighbourhood; no restricted-measure support is substituted for this. No uniformity in an unstated parameter is claimed.

`mfg.py coherence` completed: 1097 notes, 0 problems. Its only message was the project-wide count of 426 upstream declarations without notes, not a warning about any of these statements. In particular it reported no argument-free Prop definition in these closures. Challenge and production signatures were compared as text after removing whitespace and agree for every target in this comparison; this is a statement audit, not a new kernel replay. No other system’s comparison was read.

Verdict: PASS — the target statements match the note’s mathematical Statement and the cited source content, with the explicitly justified scope differences above.

Form validation: `mfg.py audit-form` passed for this comparison using the requested shared tool, from the audited worktree. Only the eight requested comparison files were changed in the repository.
