# Fidelity comparison: Power-Convexity-Criterion

Auditor: codex. Date: 2026-12-16.

## Premises reconstructed before opening the project Lean or challenge

Citation metadata identifies this as a project lemma with `sources: []`, not a
printed theorem. The checkout has no `literature/` directory; the main checkout's
literature inventory is accessible, but there is no bibliographic citation to
verify. The provenance task is `tasks/CONVEX-POWER-LOG-CRITERIA.toml`.
The harvest source locator identifies the private mass-coordinates formalization,
`Papers/mass_coordinates_mfg_convexity/PeriodicCalculus.lean:784` and `:811`
(paths here are relative to that source repository, not project modules).

The source quantifies universally over real T and a, with T >= 0, over an open
set I of real numbers containing [0,T], and over F : R -> R, twice continuously
differentiable on I and strictly positive at every point of I. For every t in
(0,T), assume F(t) F''(t) + (a-1)(F'(t))^2 >= 0. For a > 0 the conclusion is
convexity of F^a on [0,T]; for a < 0 it is concavity there. Derivatives are ordinary
real derivatives and powers are real powers of positive numbers. No periodicity,
integration, PDE assumption, or normalization is a binder of these source results.
T=0 is allowed. All the data are universal; there is no existential constant.

This reconstruction uses the actual private source signatures and the harvest
description. Only citation/provenance and Fidelity metadata of the note were
inspected while locating that source; the project statement and Lean were not
used to choose these premises. The comparison proceeds under the project-lemma
ruling in plan.md section 7, with an independent proof below.

## Verdict and correspondence

Verdict: PASS

Both named results faithfully express the note's sufficient criteria. The private
source uses strict signs for a; the note explicitly includes a=0 and explains
that F^0=1. This is a valid strengthening under the project-lemma and endpoint
rules in plan.md sections 7 and 14, not a missing hypothesis. Nothing is claimed
as coverage of a printed paper theorem.

The Statement matches `lean/AnalysisBase/Convex/PowerLogCriteria.lean:70` and
`:97`, and the corresponding targets in
`Challenges/AnalysisBase/Convex/PowerLogCriteria.lean:27` and `:36`.
The latter import Mathlib alone and have the same signatures. In particular,
the premise is on the open interval, whereas the conclusions are on the closed
interval. Both signs give the correct direction of curvature. The summary's
abbreviated regularity wording is made precise by the Statement's open
neighborhood. The generated excerpt prints the convex theorem, but the note's
declaration list and prose also name and correctly state the concave theorem.

## Binder and hypothesis table

Rows common to both theorems apply separately to each. There are no project-defined
structures or bundles in either statement's closure.

| Binder or hypothesis | Classification |
| --- | --- |
| `T : ℝ`, universally quantified interval endpoint | source |
| `a : ℝ`, universally quantified real exponent | source |
| `_hT : 0 ≤ T` | source |
| Convex theorem `ha : 0 ≤ a`, including the newly covered zero exponent | ruled (plan.md section 14, endpoints; section 7, project lemmas; proof below) |
| Concave theorem `ha : a ≤ 0`, including the newly covered zero exponent | ruled (plan.md section 14, endpoints; section 7, project lemmas; proof below) |
| `I : Set ℝ`, universally quantified neighborhood | source |
| `hI : IsOpen I` | source |
| `hIT : Set.Icc 0 T ⊆ I` | source |
| `F : ℝ → ℝ`, universally quantified function | source |
| `hF_cd : ContDiffOn ℝ 2 F I` | source |
| `hF_pos : ∀ t ∈ I, 0 < F t` | source |
| `t : ℝ` inside `hF_pos`, universally quantified | source |
| `t ∈ I` inside `hF_pos` | source |
| `hineq : ∀ t ∈ Set.Ioo 0 T, 0 ≤ F t * deriv (deriv F) t + (a-1) * (deriv F t)^2` | source |
| `t : ℝ` inside `hineq`, universally quantified | source |
| `t ∈ Set.Ioo 0 T` inside `hineq` | source |
| Lambda-bound `t : ℝ` in the conclusion's function `fun t ↦ (F t)^a` | typing |

The set-inclusion notation universally quantifies the point in [0,T], as in the
source. `ConvexOn` and `ConcaveOn` express the usual Jensen inequality for every
two points of [0,T] and every pair of nonnegative real weights summing to one;
there is no additional restriction concealed in them. The interval itself is
convex. There are no chosen constants, existential witnesses, uniformity
parameters, or dependencies on unmentioned data.

## Independent proof and boundary checks

Put G(t)=F(t)^a. Positivity and C^2 regularity on the open set I imply G is C^2
there. Twice applying the ordinary chain rule gives

    G'' = a F^(a-2) [F F'' + (a-1)(F')^2].

The middle factor is strictly positive. Thus G'' >= 0 when a >= 0 and G'' <= 0
when a <= 0 on (0,T). The mean value theorem makes G' respectively nondecreasing
or nonincreasing, yielding the secant-slope/Jensen inequality in the interior.
Continuity at 0 and T extends it to [0,T]. If T=0, the singleton satisfies both
inequalities directly. If a=0, G=1, so both assertions hold even without the
bracket premise; retaining that premise in a uniform sufficient criterion is
not an excess source assumption. Infinite exponents are not real powers and
are not an omitted endpoint of an L^p theorem.

Vacuity: for every T >= 0, I=R and F=1 satisfy the hypotheses for every a of the
required sign, with bracket zero. A nonconstant convex instance is T=1,
I=(-1/2,2), F(t)=1+t, a=2; its bracket is 1. A nonconstant concave instance on
the same I is F(t)=1/(1+t), a=-1: the bracket is zero and F^a=1+t.
These are genuine nonempty-interval examples, not only the T=0 boundary case.

## Definitions, junk values, readability, and traps

Definition-body check: PASS. The function is the ordinary real power on positive
values; the second derivative is the derivative of the first derivative.
Carrier/type check: PASS, ordinary real calculus. Representative-independence:
PASS, no quotient or representatives occur. Characterization: PASS, Mathlib's
convexity and concavity are precisely the Jensen notions used by the note.
Arbitrary-choice check: PASS, no project `Classical.choose`, conditional fallback,
or arbitrary witness defines the function or conclusion.

`deriv` is totalized, but C^2 regularity on an open neighborhood makes F, F', G,
and G' genuinely differentiable at every point where their derivatives are
used. This also prevents endpoint discontinuities from invalidating the
closed-interval conclusion. Positivity excludes problematic zero or negative
bases. No integral or denominator occurs in the statements.

Every hypothesis has a standard mathematical reading. The targets give full
convexity/concavity, not just the derivative identity. They are sufficient
criteria, not a claimed equivalence. No support/density, scalar-dual,
vector-valued target-space, or L^1 weak compactness issue from the known traps
arises here.

## Mechanical checks

Read the current compiled export without rebuilding (`export_current` returned
true), confirmed both declarations are present, and ran the same warning
functions used by `mfg.py coherence`. Each local statement closure contains only
its theorem; there are no project-defined fixed `Prop` assumptions or hidden
bundle fields, and the disguised-theorem warning list is empty.

The task warning says the proof is checked while
`CONVEX-POWER-LOG-CRITERIA` remains claimed. This is workflow state, not a
mathematical premise. The upstream-note check reports missing notes for
`ConcaveOn`, `ContDiffOn`, and `deriv`. These are Mathlib definitions, whose
meanings are addressed above; the missing documentation does not hide a local
assumption or affect this fidelity verdict.

No other system's comparison was read. This audit does not record approval or
claim a new kernel replay. Final comparison-form validation uses `mfg.py audit-form`.

Validation result: `mfg.py audit-form` accepted this comparison (PASS).
