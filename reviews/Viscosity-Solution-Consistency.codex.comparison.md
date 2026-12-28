# Fidelity comparison: Viscosity-Solution-Consistency

## Source premises (recorded before reading Lean)

Source: `literature/books/foundations/Evans2010.pdf, printed pp. 585–586`. The source files were read from the shared literature collection; this worktree has no literature directory.

Let u be a viscosity solution in the preceding bounded uniformly continuous Cauchy-problem class, with continuous autonomous Hamiltonian. For any interior point where u is differentiable, the classical PDE holds at that point. Smooth tests define the viscosity inequalities. The proof produces C1 touching tests from above and below, smooths them, and passes to the limit; the two sides yield <=0 and >=0 independently.

## Comparison and independent mathematical check

The four targets at `lean/PDEBase/HamiltonJacobi/ViscosityBasics.lean:1111`, `:1142`, `:1173`, `:1197` match `Challenges/PDEBase/HamiltonJacobi/ViscosityBasics.lean`. Parts 1 and 2 retain the correct opposite signs, part 3 gives equality, and part 4 starts from smooth tests rather than assuming the desired PDE. The note states joint differentiability at a specified interior point, exactly as Lean does.

The note openly generalizes Evans's autonomous, bounded uniformly continuous Cauchy class to a local continuous function on an open cylinder. Independent justification under plan.md section 14: localize u by a cutoff supported within the cylinder and equal to one near the point. Its differentiable jet is unchanged. The touching lemma supplies a global C¹ test with a strict extremum. Fermat gives equality of the full derivatives of u and that test, and substitution gives the corresponding PDE inequality. No continuity of H is used in this exact substitution, so arbitrary H in parts 1–3 is legitimate. For part 4, continuity of H permits smoothing and passing the test inequalities to the limit, after which the first three parts apply. This is the pointwise consistency assertion itself, not merely a result for everywhere-smooth solutions. Initial data are irrelevant to this interior conclusion.

The contact point and all data are universal. There is no existential constant, exceptional set, almost-everywhere weakening, or hidden dependence condition.

## Binder inventory

Rows apply to each occurrence of that binder in the targets covered here; variant-specific assumptions are marked. All outer parameters are universal unless explicitly listed as existential. Predicate expansions below include their quantifiers; no project-defined structure bundle is assumed.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ (n for static/touching statements) | standing |
| I : Set ℝ, arbitrary time domain | ruled (plan.md section 14; local Euclidean generalization justified below) |
| hI : IsOpen I | ruled (plan.md section 14; local Euclidean generalization justified below) |
| H : time, position and spatial covector ↦ real Hamiltonian | ruled (plan.md section 14; local Euclidean generalization justified below) |
| u : real-valued function on space-time | source |
| hu_cont : u continuous on the cylinder | ruled (plan.md section 14; local Euclidean generalization justified below) |
| hu_sub : viscosity subsolution (part 1) | source |
| hu_sup : viscosity supersolution (part 2) | source |
| hu_visc : viscosity solution (part 3) | source |
| t₀ : specified time | source |
| ht₀ : t₀ ∈ I | source |
| x₀ : specified position | source |
| hdu : joint DifferentiableAt ℝ u (t₀,x₀) | source |
| hH : continuity of H on the cylinder and covectors (part 4) | standing |
| hu_sub : every smooth upper-test inequality (part 4) | source |
| hu_sup : every smooth lower-test inequality (part 4) | source |
| Part 4 inner φ : smooth-domain test | source |
| Part 4 inner ContDiffOn ℝ ∞ φ | source |
| Part 4 inner t₀ : universally quantified test time | source |
| Part 4 inner t₀ ∈ I | source |
| Part 4 inner x₀ : universally quantified test position | source |
| Part 4 inner local maximum hypothesis | source |
| Part 4 inner local minimum hypothesis | source |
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

Example: u=0, H=0, I=(0,1), any interior point. Joint differentiability implies differentiability of both partial slices, excluding zero fallback derivatives. Smooth test derivatives in part 4 are genuine by openness. No integral or division occurs. The conclusion includes every differentiability point, with no unjustified smoothness of u nearby.

The known compact-support/density, L∞ duality, vector-target and L¹ weak-compactness traps do not occur in these statements. Targets are concrete finite-dimensional real assertions. Where cutoffs enter the proof, their support is chosen inside an open neighbourhood; no restricted-measure support is substituted for this. No uniformity in an unstated parameter is claimed.

`mfg.py coherence` completed: 1097 notes, 0 problems. Its only message was the project-wide count of 426 upstream declarations without notes, not a warning about any of these statements. In particular it reported no argument-free Prop definition in these closures. Challenge and production signatures were compared as text after removing whitespace and agree for every target in this comparison; this is a statement audit, not a new kernel replay. No other system’s comparison was read.

Verdict: PASS — the target statements match the note’s mathematical Statement and the cited source content, with the explicitly justified scope differences above.

Form validation: `mfg.py audit-form` passed for this comparison using the requested shared tool, from the audited worktree. Only the eight requested comparison files were changed in the repository.
