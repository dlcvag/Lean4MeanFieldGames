# Fidelity comparison: Lp-Intermediate-Convergence

Auditor: codex. Date: 2026-12-04.

## Premises reconstructed before reading Lean

Read literature/books/foundations/Brezis2011.pdf, Chapter 4 exercise convention on printed p. 118 and Exercise 4.5(3) on p. 119 (PDF pp. 133–134), before opening Lean. Omega is a sigma-finite measure space; functions are real-valued measurable functions modulo almost-everywhere equality. For every 1<=p<infinity and 1<=s<=infinity, every sequence f_n in L^p intersect L^s, every f in L^p, and a uniform finite bound C on ||f_n||_s, assume f_n->f in L^p. Then f belongs to L^t and f_n->f in L^t for every intermediate t between p and s, excluding s. The order s<p is allowed. Membership and a bound for the limit at the bounded endpoint follow from part 2; they are not extra source hypotheses. Metadata calls the audited result a project lemma; its independent proposed proof is interpolation of the differences with a uniform bound at the higher exponent.

The source reconstruction above was written before opening the note Statement, production Lean, or challenge. Only citation and Fidelity metadata was consulted to locate the sources. No other comparison was read.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| Universe `u_1` | typing |
| Universe `u_2` | typing |
| `α : Type u_1` | source |
| `MeasurableSpace α` | standing |
| `μ : Measure α`, arbitrary rather than sigma-finite | ruled (plan.md section 14, general measures; proof below) |
| `E : Type u_2` | ruled (plan.md section 14, normed targets; proof below) |
| `NormedAddCommGroup E` | ruled (plan.md section 14; scalar norm estimate below) |
| `p : ℝ≥0∞` | source |
| `q : ℝ≥0∞` (source intermediate exponent) | source |
| `r : ℝ≥0∞` (source bounded exponent) | source |
| `C : ℝ≥0∞` | source |
| `hp : 1 ≤ p` | source |
| `hpq : p ≤ q`, selected ordering | ruled (plan.md section 7, explicitly disclosed restricted project lemma) |
| `hqr : q < r` | ruled (plan.md section 7, disclosed ordering; endpoint excluded for the reason below) |
| `hC : C ≠ ⊤` | source |
| `f : ℕ → α → E` | source |
| `g : α → E` | source |
| `hconv`: lower-exponent difference norms tend to zero | source |
| `hf : ∀ n, eLpNorm (f n) r μ ≤ C` | source |
| `n : ℕ` in `hf` and the sequences | typing |
| `hg : eLpNorm g r μ ≤ C` | ruled (plan.md section 7, disclosed additional limit bound) |

## Source, note, and Lean comparison

Verdict: PASS

The reference is accurately identified as Exercise 4.5(3), not Exercise 4.16. The note explicitly identifies a project lemma, describes the source's two possible exponent orderings, discloses its selected ordering p≤q<r, and discloses that it assumes the upper-exponent bound for g which the source derives. Its Statement visibly contains both restrictions. This meets plan.md section 7's conditions for a restricted result; it must not count as complete coverage of the exercise.

The audited `tendsto_eLpNorm_of_tendsto_eLpNorm_of_le` in `lean/AnalysisBase/Lp/IntermediateConvergence.lean` and `Challenges/AnalysisBase/Lp/IntermediateConvergence.lean` agree in all binders and in the difference-norm limit. Their exported statement values are equal. The literal Statement is about norms of differences; it does not separately assert f_n,g∈L^p on an infinite measure space. This is appropriate for the stronger difference formulation. For example f_n=g=1 on ℝ with r=∞ satisfies it even though g is not in L¹. One must read the displayed mathematical Statement rather than infer separate L^p membership from the abbreviated title.

Independent proof for the permitted generality: finite r-bounds imply a.e. strong measurability of f_n and g at the pinned Mathlib definition, and ||f_n−g||_r≤2C by the triangle inequality. If q=p the conclusion is the hypothesis. Otherwise choose 0<θ<1 with 1/q=(1−θ)/p+θ/r, using 1/∞=0. Scalar Hölder applied to the norm of the difference yields ||f_n−g||_q≤||f_n−g||_p^(1−θ)(2C)^θ. The right side tends to zero. This argument uses neither sigma-finiteness nor completeness nor a scalar multiplication on E; a normed abelian group suffices. It serves the project's general measure estimates and is covered by plan.md section 14. Convergence ensures finite lower-exponent difference norms eventually; an irrelevant finite prefix may have infinite norms in the ENNReal formulation.

## Definitions, endpoints, and traps

Crucial pinned-definition check: `.lake/packages/mathlib/Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean:92` defines `eLpNorm` to be infinity when the function is NOT a.e. strongly measurable. Its theorem `aestronglyMeasurable_of_eLpNorm_ne_top` therefore validates the note's measurability assertion. `MemLp` at this pin is simply `eLpNorm < ∞`. An older-memory objection based on a nonmeasurable function of bounded absolute value would be wrong here: it would have infinite `eLpNorm` and fail the hypotheses. For measurable functions the definition is the usual integral-power norm or essential supremum. No project-defined bundles or predicates occur in this statement's closure.

The r=∞ endpoint is included. The excluded target q=r is genuinely false: on (0,1), for finite r>p take f_n=n^(1/r)1_(0,1/n), g=0; then the p-norm tends to zero but every r-norm is 1. For r=∞ use f_n=1_(0,1/n). These examples also justify excluding q=∞ when r=∞. The p=∞ case cannot satisfy p≤q<r; it is not a missing possible case of this ordering. The boundary q=p and C=0 are handled correctly.

No new witness or constant is returned. The input C is uniform over n; any convergence cutoff may depend on the full sequence, μ, exponents, C, and tolerance, as expected. Nonvacuity: zero functions with C=0 on any measure space, or the nonzero spike examples at intermediate q, satisfy the hypotheses. There is no Bochner-integral zero fallback, derivative, representative dependence, or arbitrary chosen value. The argument only integrates scalar norms, so it needs no hidden Banach or Radon–Nikodym property for E. It makes no compact-support, duality or weak-subsequence assertion. Every assumption has standard mathematical language.

## Mechanical checks and audit scope

Ran the implementation of `mfg.py coherence` with writes disabled and a guard refusing any stale-export rebuild. The export was current. There are no coherence warnings or failures for this statement, including no argument-free project `Prop` in its definition closure. Coherence's sole global failure was an out-of-date built book edition; this does not concern this statement. Inspected the actual statement and its local definition closure, not just the displayed status. No new build, audit record, approval, review command, or git write was performed. No other system's comparison or seeded-test fixture was read. The comparison is a fidelity judgment, not a new kernel-replay receipt.
