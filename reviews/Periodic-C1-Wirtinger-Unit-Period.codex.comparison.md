# Fidelity comparison: Periodic-C1-Wirtinger-Unit-Period

## Premises recorded before reading the statement or Lean

Only source metadata and source-disclaimer lines were inspected at this stage. The note lists `sources: []` and explicitly disclaims a printed source. Thus there are no cited passages or source standing assumptions to reconstruct from `literature/`. The accessible literature inventory was checked; no invented citation is substituted. Section 7 of `plan.md` permits project lemmas with an independent proof sketch. The following is the auditor's mathematical baseline, not an attribution to an external source.

For every real C¹ 1-periodic function f with integral_0^1 f=0, expect integral_0^1 f² <= (4 pi²)^(-1) integral_0^1 (f')². The constant is universal. A Fourier-series proof uses Parseval and the spectral weights (2 pi k)²; the zero mode vanishes. A nonzero first sine mode witnesses nonvacuity and sharpness.

Verdict: PASS — the note and Lean give the same finite-integral, sharp-coefficient inequality for every real C¹ periodic function of mean zero.

## Source against note; note against Lean

The note declares a project lemma with no printed source, consistently with `sources: []` and its `project-lemma` tag. The independent premise-first Fourier argument applies exactly. This is a classical C¹ statement, not a claim of full Sobolev regularity. Its change of scale is correct: g(θ)=f(θ/(2π)) changes ∫₀²π g²≤∫₀²π(g′)² into 4π²∫₀¹f²≤∫₀¹(f′)².

The solution at `lean/AnalysisBase/Sobolev/PeriodicC1Wirtinger.lean:118` and challenge at `Challenges/AnalysisBase/Sobolev/PeriodicC1Wirtinger.lean:27` have identical hypotheses and conclusion. The derivative is the real classical derivative; the interval integral bounds are 0 and 1; the mean is an integral over a cell of length one, so no normalization factor is missing. Existing challenge evidence records this target as passed.

## Binder and hypothesis classification

There is no printed source. Mathematical parameters below are admitted under the project-lemma ruling, supported by the independent proof sketch, rather than mislabeled as source premises.

| Binder or hypothesis | Classification |
|---|---|
| `f : ℝ → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `hf : ContDiff ℝ 1 f` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `hper : Function.Periodic f 1` (∀ x, f(x+1)=f(x)) | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `hmean : ∫ a in 0..1, f a = 0` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Real universally quantified periodicity variable and integral dummy variables | typing |

## Independent proof sketch and dependence

Use the complex Fourier coefficients cₙ=∫₀¹ f(t)e^(−2πint)dt. C¹ and periodicity make the integration-by-parts boundary term zero, giving cₙ(f′)=2πin cₙ(f). The zero coefficient of f vanishes by the mean condition. Parseval for f and f′ yields

4π²∫₀¹ f² = Σₙ 4π²|cₙ(f)|² ≤ Σₙ (2πn)²|cₙ(f)|² = ∫₀¹(f′)².

Both coefficient-square series are summable because f and f′ are continuous on a compact cell and hence L². In the n=0 term the left side is zero; for n≠0, n²≥1. This proof does not assume the desired inequality inside a predicate. The implementation at lines 122–172 separately establishes L² membership, the zero coefficient, the derivative relation and the summation comparison.

The coefficient 4π² is universal, with no dependence on f and no existential witness. For f(t)=sin(2πt), the two sides equal 2π²; the same holds for the cosine mode. Thus no larger coefficient works. The Statement asserts the inequality at this coefficient, rather than a separate formal optimality quantifier, and the note's optimality example is correct.

## Vacuity, junk values, definitions, and traps

The sine example is a nonzero inhabitant; f=0 also works. Nonzero constants are excluded by the mean, rather than incorrectly estimated by zero derivative energy. `hf` implies differentiability everywhere, so `deriv f` is never a junk value, and gives continuity of f′. Both squared integrands and f itself are interval integrable. Changing between [0,1] and (0,1] does not change a Lebesgue integral. The coefficient is positive; there is no division by a possibly zero parameter in the statement.

No project-defined bundle or predicate occurs, and the real scalar setting makes squares and the energy unambiguous. The theorem is the complete named C¹ estimate, not a weak auxiliary surrogate for a broader unmentioned regularity claim. A fixed quadratic spectral inequality does not purport to cover every Lᵖ exponent. There is no compact-support, L∞-dual, vector-target or weak-L¹-subsequence claim. Coherence printed no note-specific warning for this note.

## Mechanical evidence and scope

`mfg.py coherence` was run without `--write`. It reported no argument-free `Prop` warning for these statements. It failed because `docs/ledger.csv` is out of date; that is a generated-record discrepancy, not a counterexample to the mathematics, and was left untouched. Its two note-specific task warnings are addressed below where applicable. The global summary also reports 378 upstream declarations without notes; that is documentation coverage, not an extra hypothesis. The inspected statement closure has no project-defined structure, bundled assumptions, or fixed proposition assumed as a theorem. Upstream typeclass instances supply the usual real analysis or finite sums, not an additional mathematical premise.

This is a fidelity review, not a new kernel replay. Existing current export/check records were read, and the solution and challenge signatures were inspected directly. No other auditor's comparison or seeded-test answer was read. Only the seven requested comparisons were written. The final form is checked with `mfg.py audit-form`.
