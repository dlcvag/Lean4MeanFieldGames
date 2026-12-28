# Fidelity comparison: Viscosity-Solution-Stability

## Source premises (recorded before reading Lean)

Source: `literature/books/Tran2021/chapter1-HJ.tex:770–807`. The source files were read from the shared literature collection; this worktree has no literature directory.

For every natural k, u_k is a viscosity solution for H_k with initial datum u_0,k. Assume H_k converges locally uniformly to H in position and gradient, initial data converge locally uniformly, and u_k converges locally uniformly on the closed half-cylinder. The continuous Hamiltonians and continuous solutions are standing conventions. The limit solves the equation for H and inherits the initial datum. The proof separately establishes each one-sided inequality using strict tests and nearby contact points.

## Comparison and independent mathematical check

The three targets in `lean/PDEBase/HamiltonJacobi/ViscosityStability.lean:125`, `:236`, `:294` match `Challenges/PDEBase/HamiltonJacobi/ViscosityStability.lean` and all three numbered assertions of the note. The Statement expressly covers the interior equation. Its Fidelity section explicitly omits the source's initial-data assertion, so this is the interior stability result, not the entire Cauchy stability theorem. This disclosed scope is permitted by plan.md section 7, “Restricted statements and project lemmas.” It must not be counted as a separate proof of initial-data convergence.

The time-dependent Hamiltonian and arbitrary open I serve the library's finite and infinite cylinders (plan.md section 14). Independent proof: strictify a C¹ upper test by a quadratic with zero derivative at contact, then obtain approximating maxima on a compact ball inside the cylinder. The sequence of (time,position,test derivative) converges. Local uniform Hk→H and continuity of H imply convergence of Hamiltonian values along those points, without continuity of individual Hk. Pass ≤0 to the limit; negate u and reflect the gradient argument in H for supersolutions. Continuity of u follows locally from convergence. Conjoin the two conclusions.

Global continuity of H and global local-uniform convergence in (t,x,p) are stronger than needed on I, but are expressly stated in the note and disclosed in Fidelity. They are a permitted disclosed restriction under plan.md section 7; in Tran's autonomous setting extending in time constantly satisfies them. No conclusion witness or constant is existential. In particular the result does not assert uniform convergence on the unbounded cylinder.

## Binder inventory

Rows apply to each occurrence of that binder in the targets covered here; variant-specific assumptions are marked. All outer parameters are universal unless explicitly listed as existential. Predicate expansions below include their quantifiers; no project-defined structure bundle is assumed.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ (n for static/touching statements) | standing |
| I : Set ℝ, arbitrary time domain | ruled (plan.md section 14; local Euclidean generalization justified below) |
| hI : IsOpen I | ruled (plan.md section 14; local Euclidean generalization justified below) |
| H : time, position and spatial covector ↦ real Hamiltonian | ruled (plan.md section 14; local Euclidean generalization justified below) |
| u : real-valued function on space-time | source |
| Hk : sequence of time-dependent Hamiltonians | ruled (plan.md section 14; local Euclidean generalization justified below) |
| uk : sequence of approximants | source |
| hH_cont : global continuity of H | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed global hypothesis) |
| hH_tend : global local-uniform convergence Hk→H | ruled (plan.md section 7, Restricted statements and project lemmas; disclosed global hypothesis) |
| hu_cont : each uk continuous on the cylinder | standing |
| hu_tend : local-uniform convergence on the open cylinder | ruled (plan.md section 7, Restricted statements and project lemmas; interior-only result) |
| hsub : every uk a subsolution (first target) | source |
| hsup : every uk a supersolution (second target) | source |
| hsol : every uk a solution (third target) | source |
| k : natural index in all sequence hypotheses | source |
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

Hk=H=0 and uk=u=0 satisfy all hypotheses on a nonempty interval. Each derivative in the predicate is of a globally C¹ test and is genuine. Empty I yields a harmless empty interior assertion; no nonempty-domain existence is inferred. No integral, infimum, division or weak-L¹ compactness is involved. Source misprint rows for later Tran theorems do not affect Theorem 1.17.

The known compact-support/density, L∞ duality, vector-target and L¹ weak-compactness traps do not occur in these statements. Targets are concrete finite-dimensional real assertions. Where cutoffs enter the proof, their support is chosen inside an open neighbourhood; no restricted-measure support is substituted for this. No uniformity in an unstated parameter is claimed.

`mfg.py coherence` completed: 1097 notes, 0 problems. Its only message was the project-wide count of 426 upstream declarations without notes, not a warning about any of these statements. In particular it reported no argument-free Prop definition in these closures. Challenge and production signatures were compared as text after removing whitespace and agree for every target in this comparison; this is a statement audit, not a new kernel replay. No other system’s comparison was read.

Verdict: PASS — the target statements match the note’s mathematical Statement and the cited source content, with the explicitly justified scope differences above.

Form validation: `mfg.py audit-form` passed for this comparison using the requested shared tool, from the audited worktree. Only the eight requested comparison files were changed in the repository.
