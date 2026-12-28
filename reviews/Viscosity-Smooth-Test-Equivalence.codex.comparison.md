# Fidelity comparison: Viscosity-Smooth-Test-Equivalence

## Source premises (recorded before reading Lean)

Source: `literature/books/foundations/Evans2010.pdf, printed pp. 582–586`. The source files were read from the shared literature collection; this worktree has no literature directory.

Evans defines a solution of the Cauchy problem on positive time by all smooth tests at interior local maxima/minima, together with initial data and bounded uniform continuity on finite closed time strips. The Hamiltonian is continuous in (p,x). Step 2 of consistency mollifies a strict C1 test, obtains nearby extrema, and passes both values and first derivatives to the limit. This establishes the same test inequalities for C1 tests. Every test and interior contact point is universal.

## Comparison and independent mathematical check

All three equivalences in `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean:327`, `:573`, `:649` agree with `Challenges/PDEBase/HamiltonJacobi/ViscositySmoothTest.lean`. The right-hand sides quantify over every smooth test on the cylinder and every interior contact point, using ≤0 at maxima and ≥0 at minima. The solution target is the conjunction, not a one-sided substitute.

Evans's Step 2 supplies precisely the smooth-to-C¹ implication; the note correctly presents it as a standalone equivalence rather than a separately numbered source theorem. Omitting initial data and global bounded uniform continuity is justified because these are equivalences of interior test inequalities. For plan.md section 14's local generalization, choose a compact ball inside the cylinder. A smooth-domain test can be multiplied by a cutoff supported inside the cylinder to become globally C¹ without changing its value or derivatives near contact. Conversely, strictify a global C¹ test with a quadratic, localize, mollify in C¹, and take maximizers of u minus the smooth approximants on a compact ball. They approach the strict contact; continuity of H in all its variables and continuity of the test derivative pass the inequality to the limit. The same proof works for arbitrary open I and time-dependent H. No boundedness at infinity is used.

No constant or function is existential in the conclusions; auxiliary cutoff and mollifier choices disappear from the universally quantified equivalence.

## Binder inventory

Rows apply to each occurrence of that binder in the targets covered here; variant-specific assumptions are marked. All outer parameters are universal unless explicitly listed as existential. Predicate expansions below include their quantifiers; no project-defined structure bundle is assumed.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ (n for static/touching statements) | standing |
| I : Set ℝ, arbitrary time domain | ruled (plan.md section 14; local Euclidean generalization justified below) |
| hI : IsOpen I | ruled (plan.md section 14; local Euclidean generalization justified below) |
| H : time, position and spatial covector ↦ real Hamiltonian | ruled (plan.md section 14; local Euclidean generalization justified below) |
| u : real-valued function on space-time | source |
| hH : continuity of H on I × spatial space × covectors | standing |
| hu : continuity of u on the cylinder | ruled (plan.md section 14; local Euclidean generalization justified below) |
| RHS φ : universally quantified smooth-domain test | source |
| RHS ContDiffOn ℝ ∞ φ on the cylinder | source |
| RHS t₀ : contact time | source |
| RHS t₀ ∈ I | source |
| RHS x₀ : contact position | source |
| RHS local maximum/minimum hypothesis in the respective half | source |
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

Take H=0 and u=0 on I=(0,1). Openness and contact membership convert ContDiffOn to ContDiffAt, so the displayed fderiv is genuine. The C¹ side likewise has genuine derivatives. A zero-dimensional spatial space is harmless. No integral or division occurs in the statements; proof mollifications are of localized continuous functions, not a junk integral.

The known compact-support/density, L∞ duality, vector-target and L¹ weak-compactness traps do not occur in these statements. Targets are concrete finite-dimensional real assertions. Where cutoffs enter the proof, their support is chosen inside an open neighbourhood; no restricted-measure support is substituted for this. No uniformity in an unstated parameter is claimed.

`mfg.py coherence` completed: 1097 notes, 0 problems. Its only message was the project-wide count of 426 upstream declarations without notes, not a warning about any of these statements. In particular it reported no argument-free Prop definition in these closures. Challenge and production signatures were compared as text after removing whitespace and agree for every target in this comparison; this is a statement audit, not a new kernel replay. No other system’s comparison was read.

Verdict: PASS — the target statements match the note’s mathematical Statement and the cited source content, with the explicitly justified scope differences above.

Form validation: `mfg.py audit-form` passed for this comparison using the requested shared tool, from the audited worktree. Only the eight requested comparison files were changed in the repository.
