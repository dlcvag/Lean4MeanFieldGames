# Fidelity comparison: Static-Viscosity-Test-Function-Equivalence

## Source premises (recorded before reading Lean)

Source: `literature/books/Tran2021/chapter1-HJ.tex:378–387, 469–490`. The source files were read from the shared literature collection; this worktree has no literature directory.

For an open Omega in finite-dimensional real Euclidean space, continuous u on Omega and continuous F(x,r,p), subsolution means F(x,u(x),p) <= 0 for every x in Omega and every supergradient p; supersolution reverses the sign and uses subgradients. The preceding C1 touching characterization and exercises permit C1 or smooth tests and strict or nonstrict extrema. All tests and contact points are universally quantified; additive constants in tests do not affect derivatives.

## Comparison and independent mathematical check

All fifteen targets in `lean/PDEBase/HamiltonJacobi/StaticViscosityTest.lean` were compared with `Challenges/PDEBase/HamiltonJacobi/StaticViscosityTest.lean`; their signatures agree after removing whitespace. Their locations and coverage are:

| Production lines | Suffixes, each for subsolution, supersolution and solution | Coverage |
|---|---|---|
| 62, 85, 108 | `_iff_contDiffOn` | C¹ on Ω |
| 126, 149, 172 | `_iff_contDiff` | Global C¹ |
| 233, 269, 305 | `_iff_contDiff_strictLocalMax`, `_strictLocalMin`, `_strictLocal` | Global C¹ and strict contacts |
| 364, 535, 588 | `_iff_contDiff_infty` | Global smooth tests, continuous F |
| 607, 628, 649 | `_iff_contDiffOn_infty` | Smooth tests on Ω, continuous F |

The note expressly distinguishes all five triples and the extra continuity assumption only for the smooth ones. Every subsolution uses ≤0 at an upper contact, every supersolution uses ≥0 at a lower contact, and every solution equivalence conjoins both conditions. F is evaluated at u(x₀), not at the possibly unnormalized test value. This matters because F may depend on the value variable.

Tran's Definition 1.9 and Theorem 1.8 establish the C¹ equivalence, and Exercises 1.2–1.3 give the change of smoothness and strictness. The note explicitly says that the book does not package these fifteen formulations as one numbered result. Removing continuity of F in the first nine targets is legitimate: the same gradient is substituted at the same point, with no limit of F. These are justified local Euclidean generalizations under plan.md section 14, useful in static comparison arguments.

Independent proof sketch: a supergradient p admits a C¹ upper touching function with gradient p, and the derivative of any upper touching C¹ function is a supergradient. A cutoff supported within Ω globalizes the local function without changing its contact jet. Adding ‖y−x₀‖² makes the maximum strict without changing that jet. The analogous constructions with a minus sign give minima. For smooth tests, localize and approximate the strict C¹ test in C¹ by smooth functions. Compact-ball maximizers approach x₀, their gradients approach the original gradient, and continuity of u and F in all three variables passes the inequality to the limit. Restricting a global smooth test to Ω gives one direction of the last triple, while localizing an Ω-test gives the other. No monotonicity, coercivity, convexity or properness assumption on F is required.

## Binder inventory

Each row applies to each occurrence in all fifteen targets where present, including both conjuncts of every solution target. All outer parameters and tests are universal. There is no project-defined structure hypothesis: the predicates expand to the rows below.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | standing |
| Ω : set of Euclidean space | source |
| hΩ : IsOpen Ω | source |
| F : position × value × gradient → ℝ | source |
| u : real-valued function, extended outside Ω | typing |
| hu : ContinuousOn u Ω | source |
| hF : continuity on Ω × ℝ × ℝⁿ (six smooth targets only) | standing |
| RHS φ : test function | source |
| RHS ContDiffOn ℝ 1 φ Ω (first triple) | source |
| RHS ContDiff ℝ 1 φ (second and third triples) | ruled (plan.md section 14; cutoff argument above) |
| RHS ContDiff ℝ ∞ φ (fourth triple) | ruled (plan.md section 14; localization and smoothing argument above) |
| RHS ContDiffOn ℝ ∞ φ Ω (fifth triple) | source |
| RHS x₀ : contact point | source |
| RHS x₀ ∈ Ω | source |
| RHS local maximum hypothesis (subsolution halves) | source |
| RHS local minimum hypothesis (supersolution halves) | source |
| RHS punctured strict upper inequality (third triple) | source |
| RHS punctured strict lower inequality (third triple) | source |
| y : dummy point of the local or strict extremum | typing |
| Static predicate x : universally quantified evaluation point | source |
| Static predicate x ∈ Ω | source |
| Static predicate p : universally quantified gradient | source |
| Static subsolution p ∈ frechetSuperdiffWithin Ω u x | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| Static supersolution p ∈ frechetSubdiffWithin Ω u x | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| Static solution first conjunct: subsolution | source |
| Static solution second conjunct: supersolution | source |
| Differential E, instantiated here by ℝⁿ | typing |
| Differential NormedAddCommGroup E instance | typing |
| Differential InnerProductSpace ℝ E instance | typing |
| Differential Ω parameter | source |
| Differential u parameter | source |
| Differential x parameter | source |
| Differential p : candidate member of its carrier set | source |
| Differential ε : universally quantified real error | source |
| Differential 0 < ε | source |
| Differential eventual y ∈ Ω approaching x | ruled (docs/SPEC_CHANGES.md, 4 December 2026, R13) |
| q : dummy triple in the uncurried continuity assumption | typing |

## Definition checks

Body: PASS. `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean` defines the within superdifferential by u(y)≤u(x)+⟨p,y−x⟩+ε‖y−x‖ eventually for every ε>0; the subdifferential reverses this with a minus error. These are exactly the source's limsup≤0 and liminf≥0 conditions on an open set. At y=x the inequality is equality, so including that point introduces no condition. The static predicates test F on every such gradient with the correct sign; solution is their conjunction.

Carrier/type: PASS. The gradient and differential carrier is real Euclidean space, exactly as in Tran. The imported generic differential definition is instantiated here in finite dimension; no unlisted completeness or compactness hypothesis is added to the theorem. The coercivity structure in the same file is not used by these statements and contributes no fields to their closure.

Representative independence: PASS. Within-differentials depend only on values on Ω. Since Ω is open, the ambient extrema on the right likewise depend only on the germ inside Ω. Arbitrary extensions outside Ω change neither side.

Characterization: PASS. Continuity of u is external to the predicates but is explicitly assumed in every target. The differential inequalities are an equivalent characterization, not merely a sufficient condition. Continuity of F is needed only when moving contact points in the smooth approximation step.

Arbitrary choice: PASS. No Classical.choose, fallback supremum, or selected representative appears in these definition bodies. The differential uses epsilon inequalities instead of a potentially ill-defined quotient at x.

## Vacuity, junk values, readability and mechanical checks

Take Ω=ℝⁿ, u=0, F=0. All assumptions and both formulations hold; strict tests include ±‖y−x₀‖². For a nontrivial failure of the tested property, F=1 and u=0 fail the subsolution condition on either side using the constant test and gradient zero. Thus the equivalence is not merely between vacuous tests. Empty Ω gives the mathematically correct empty-domain equivalence. Dimension zero gives a singleton and gradient zero, with the same inequalities; punctured strictness there is legitimately vacuous.

Every gradient is taken at a differentiability point: global C¹/smoothness supplies it, or openness and membership promote ContDiffOn to ContDiffAt. There is no junk derivative, integral, infimum or quotient in the statements. The compact-support issue is handled in the proof by a cutoff whose support lies inside Ω, not by support relative to a restricted measure. The L∞ duality and weak-L¹ compactness traps do not arise. Target spaces are finite-dimensional real scalars and gradients. The full equivalences are proved, not just one implication or an equation specialized to constant tests. There are no existential constants or conclusion witnesses; cutoff and smoothing choices are proof-local and may depend on the test and contact point.

The Tran misprint register's correction of test gradients in Definition 1.5 supports the intended use of Dφ; these statements follow Definition 1.9 and Theorem 1.8 and do not repeat that typo. Rows 22–23 concern the proof of the touching theorem and do not change its statement. The citations in the note were checked against the author's source; its empty front-matter sources list is a metadata omission, not a missing textual citation.

`mfg.py coherence` completed with 1097 notes, 0 problems. The only message was a project-wide count of 426 upstream declarations lacking notes, not a warning specific to these statements. No argument-free Prop warning was emitted. This was a source and statement audit, not a new kernel replay. No other system's comparison was read.

Verdict: PASS — all fifteen equivalences accurately express the note's Statement and the source's test-function characterizations, with the disclosed generalizations justified above.

Form validation: `mfg.py audit-form` passed for this comparison using the requested shared tool, from the audited worktree. Only the eight requested comparison files were changed in the repository.
