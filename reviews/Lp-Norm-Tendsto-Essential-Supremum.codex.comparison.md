# Fidelity comparison: Lp norms tend to the essential supremum

## Premises reconstructed before opening Lean or the challenge

This note explicitly identifies a project lemma, has `sources: []`, and says that no
printed source is transcribed. There is therefore no book or paper with standing
conventions to reconstruct or citation to verify in `literature/` (that directory is
absent in this checkout). The applicable source-free rule is plan.md section 7,
“Restricted statements and project lemmas”. The upstream TauCeti attribution is
checked separately below; it is not a claim of a printed source.

Before opening either Lean statement, the mathematical claim to check independently
is this: for every measure space (X, μ) with μ(X) finite, every normed commutative
additive group F, and every almost everywhere strongly measurable function f : X → F,
the extended nonnegative Lp norm converges to the essential supremum of ‖f‖ as the
nonnegative real exponent p tends to infinity. No positive total mass, probability
normalization, integrability, boundedness, completeness, or finite dimensionality is
assumed. The result includes zero measure and infinite essential supremum. The
exponent is the variable of the limit; X, μ, F, and f are universally quantified
outside it. The exceptional value p = 0 does not affect a limit at infinity.

## Independent proof sketch

Write M = ess sup ‖f‖ and m = μ(X). If m = 0, every displayed extended
seminorm is zero. Suppose 0 < m < ∞. For each finite real a with 0 < a < M,
the set A = {x : a ≤ ‖f(x)‖} has positive measure c; otherwise M ≤ a.
Moreover c ≤ m < ∞. For every p > 0, the nonnegative integral gives
‖f‖p ≥ a c^(1/p), and c^(1/p) tends to 1. Thus liminf ‖f‖p ≥ a.
Taking all such a proves liminf ‖f‖p ≥ M, also when M = ∞; M = 0
has the same lower bound by nonnegativity. If M is finite, the almost
everywhere bound ‖f‖ ≤ M gives ‖f‖p ≤ M m^(1/p), whose limit is M.
If M = ∞, no upper estimate is needed. These arguments prove the stated
extended-real limit, without integrability or completeness. Almost everywhere
strong measurability supplies a measurable representative of the scalar norm;
changing that representative on a null set changes none of these quantities.

This justifies the project lemma under plan.md section 7 and its reusable measure
and target setting under section 14. The identified use is the note's passage
from uniform finite-exponent bounds to an essential bound, applicable to finite
restricted measures and vector-valued functions in the library.

## Binder and hypothesis table

There is no printed-source classification to assign: the mathematical setting
is justified by the project-lemma ruling and the proof above. No project-defined
structure or bundle occurs in the statement; the typeclasses below are upstream.

| Binder or hypothesis | Classification |
| --- | --- |
| Universe levels of `α` and `F` | typing |
| `α : Type*`, the underlying set X | ruled (plan.md section 7, project lemmas; section 14, general measures) |
| `F : Type*`, the target set | ruled (plan.md section 7, project lemmas; section 14, target spaces) |
| `[MeasurableSpace α]`, the sigma algebra | ruled (plan.md section 7, project lemmas; section 14, general measures) |
| `[NormedAddCommGroup F]`, a normed commutative additive group | ruled (plan.md section 7, project lemmas; section 14, target spaces) |
| `μ : Measure α` | ruled (plan.md section 7, project lemmas; section 14, general measures) |
| `[IsFiniteMeasure μ]`, meaning μ(X) < ∞ | ruled (plan.md section 7, project lemmas; section 14, hypotheses actually needed) |
| `f : α → F` | ruled (plan.md section 7, project lemmas) |
| `hf : AEStronglyMeasurable f μ` | ruled (plan.md section 7, project lemmas; section 14, hypotheses actually needed) |
| `p : ℝ≥0`, bound inside the function whose limit is taken | ruled (plan.md section 7, project lemmas; section 14, exponents) |

## Source, note, Lean, and challenge

The note honestly disclaims a printed source and carries `project-lemma`; its
empty bibliography does not hide a purported book theorem. The independent
argument above supplies the evidence required for that category.

The upstream attribution checks out: `lake-manifest.json` pins TauCeti to
`1f9b4414105d86e487a4ac4c3d3397076a44d0d2`. In that dependency,
`TauCeti/MeasureTheory/Function/Lp/TendstoExponentTop.lean:71` introduces
`TopologicalSpace` and `ContinuousENorm`, and its theorem at line 119 assumes
exactly finite measure and almost everywhere strong measurability. Specializing
the target to a normed additive group is accurately disclosed in the note.
The more abstract upstream result is not misrepresented as the local statement.

`lean/AnalysisBase/Interface/LpExponentTop.lean:25` applies that theorem directly.
`lean/AnalysisBase/Lp/ExponentTop.lean:23` applies the interface theorem directly.
`Challenges/AnalysisBase/Lp/ExponentTop.lean:19` has the same binders and
conclusion, imports only Mathlib, and has only the allowed target placeholder.
The companion JSON names the correct target and solution module. This is a
textual comparison, not a fresh compiled challenge check.

The note's Statement matches every assumption and quantifier in these signatures.
The exponent is a nonnegative real coerced to an extended nonnegative real,
so all exponents along the approaching function are finite. The limit is in the
usual topology of `ℝ≥0∞`, and the target is the genuine infinity-exponent
seminorm, not `toReal` of it. The conclusion is the entire limit, not just a
subsequence, a conditional estimate, or a weakened auxiliary lemma.

There are no existential constants or witnesses in the conclusion. In an
epsilon-neighborhood formulation, the eventual threshold may depend on f, μ,
and the neighborhood; the theorem promises no uniform convergence over f or μ.
This matches the prose and the proof sketch.

## Definitions, vacuity, junk values, and known traps

Definition-body check: PASS. Upstream
`Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean:69` defines the positive
finite-exponent expression using the nonnegative extended integral and the
1/p power. Lines 77 and 92 define the essential supremum and the case split
for `eLpNorm`. Under `hf`, these are precisely the quantities in the note.

Carrier/type check: PASS. The codomain is `[0, ∞]`; unbounded functions and
infinite integrals are intentionally retained. For p below 1 the usual
expression is a quasinorm rather than a norm; the “Lp norm” terminology does
not change the formula or the limit, whose tail has p ≥ 1.

Representative-independence check: PASS. Nonnegative integration and essential
supremum are invariant under almost everywhere equality. The theorem is stated
on actual functions, without an unreviewed project quotient or chosen section.

Characterization check: PASS. At infinity, with `hf`, the definition is the
essential supremum of the extended norm; in a normed group this is the ordinary
finite pointwise norm embedded into `[0, ∞]`. At finite positive p it is exactly
the power integral, so consistency with a desired bound is not being substituted
for the intended definition.

Arbitrary-choice/junk-value check: PASS. `eLpNorm` returns infinity on functions
that are not almost everywhere strongly measurable, but `hf` explicitly rules
out that fallback, including at the target exponent. Its zero-exponent value
is zero under `hf`, as the note says, and is irrelevant on the filter tail.
The proof never divides by zero on that tail. No Bochner integral's zero value
for a nonintegrable function, derivative fallback, or chosen witness enters.
The extended nonnegative integral is allowed to be infinite and remains meaningful.

Vacuity check: PASS. On a singleton with its full sigma algebra and unit Dirac
measure, the real constant function 1 satisfies all assumptions and has norm 1
for every p > 0 and at infinity. The zero function works on every finite measure
space. Zero measure is also valid and gives zero throughout; it is not excluded
by an implicit positive-mass assumption. An unbounded example is f(x) = 1/x on
(0,1) with Lebesgue measure: for every p ≥ 1 the seminorm is infinite, and so is
the essential supremum, consistent with the asserted topology and limit.

The finite-measure warning in the note is correct: on the real line with
Lebesgue measure, f = 1 has infinite norms for every finite p > 0 and essential
supremum 1. Thus that hypothesis is substantive. No compact-support density,
duality identification, or weak compactness claim occurs. The vector-valued
case uses only its scalar norm; no missing completeness, inner-product, or
finite-dimensional assumption is needed. The hypotheses remain readable in
standard mathematical language, and the endpoint at infinity is expressly
present as the limit value.

## Mechanical checks and verdict

`mfg.py coherence` printed no mechanical warning for this statement and no
argument-free `Prop` warning. It exited with the single failure that
`docs/ledger.csv` is out of date, and reported the aggregate count of 458 upstream
declarations lacking notes. Those are repository bookkeeping results, not
extra premises of this theorem. No generated files were changed. Direct
inspection of the statement confirms that it has no project predicate or
structure hiding an assumed theorem.

Verdict: PASS

The source-free status is explicit and permitted, the independent proof covers
all edge cases, and the note, interface, solution, and challenge have matching
mathematical content. The upstream attribution is correct. The audit does not
claim a fresh build, kernel replay, or recorded panel approval.

Form validation: `mfg.py audit-form` accepted this comparison (PASS).
