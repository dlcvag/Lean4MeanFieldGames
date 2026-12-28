# Fidelity comparison: Lift-Substitution-Circle-Map

## Premises recorded before reading the statement or Lean

Only source metadata and source-disclaimer lines were inspected at this stage. The note lists `sources: []` and explicitly disclaims a printed source. Thus there are no cited passages or source standing assumptions to reconstruct from `literature/`. The accessible literature inventory was checked; no invented citation is substituted. Section 7 of `plan.md` permits project lemmas with an independent proof sketch. The following is the auditor's mathematical baseline, not an attribution to an external source.

For a real C¹ lift T with T(x+1)=T(x)+1 and a continuous real 1-periodic function g, expect the signed substitution identity integral_0^1 g(T(x)) T'(x) dx = integral_0^1 g(x) dx. Universally quantify both functions. No monotonicity is necessary: use a primitive G of g and the chain rule, then periodicity to translate an interval of length one. Check whether the note deliberately assumes an orientation-preserving diffeomorphism instead.

Verdict: PASS — the signed substitution identity is correct for every C¹ degree-one lift, without a monotonicity or injectivity assumption, and the note and challenge express exactly that identity.

## Source against note; note against Lean

The `project-lemma` tag and explicit no-source disclaimer satisfy section 7. The premise-first baseline agrees with the note: both functions are universally quantified, X is C¹, X(a+1)=X(a)+1 at every real a, and φ is continuous and 1-periodic. There is no assumption that X preserves orientation pointwise or is a homeomorphism.

The target at `lean/AnalysisBase/Sobolev/PeriodicC1Wirtinger.lean:45` and its independent counterpart at `Challenges/AnalysisBase/Sobolev/PeriodicC1Wirtinger.lean:46` use identical binders and conclusion. `deriv X a` is the signed real derivative; an absolute Jacobian would be wrong here. Both bounds are 0 and 1 with the same orientation. Existing challenge evidence records this target as passed.

The implementation docstring at line 44 says “homeomorphism”, which unnecessarily narrows its description: the theorem and note correctly say circle map. This is an advisory wording issue, not an extra hypothesis or a faulty conclusion. For example X(a)=a+sin(2πa) has derivative of both signs, is not injective, and still satisfies the theorem. The note's informal pushforward sentence must be understood with the signed derivative weight displayed in the Statement.

## Binder and hypothesis classification

There is no printed source. Mathematical parameters below are admitted under the project-lemma ruling, supported by the independent proof sketch, rather than mislabeled as source premises.

| Binder or hypothesis | Classification |
|---|---|
| `X : ℝ → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `φ : ℝ → ℝ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `hX : ContDiff ℝ 1 X` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `hX_lift : ∀ a, X (a+1) = X a+1` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `a : ℝ` universally bound inside `hX_lift` | typing |
| `hφ : Continuous φ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `hφ_per : Function.Periodic φ 1` (∀ x, φ(x+1)=φ(x)) | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Real dummy variables in the two interval integrals | typing |

## Independent proof sketch and dependence

Let F(t)=∫₀ᵗ φ(s) ds. Since φ is continuous, F′=φ everywhere. The chain rule and fundamental theorem give ∫₀¹ φ(X(a))X′(a) da = F(X(1))−F(X(0)). The lift identity gives X(1)=X(0)+1. The function H(c)=F(c+1)−F(c) has derivative φ(c+1)−φ(c)=0, so is constant; its value at zero is ∫₀¹ φ. This proves the assertion without a change-of-variables bijection. The checked proof at lines 49–59 implements the same signed substitution and interval-translation argument.

There are no existential constants or witnesses and no hidden dependence on X or φ. The period, cell length, and lift increment are fixed to one, as in the note.

## Vacuity, junk values, definitions, and traps

X(a)=a and φ=1 satisfy every hypothesis and both integrals equal 1. The nonmonotone lift above supplies a stronger boundary check. C¹ gives an actual derivative everywhere and makes X′ continuous; φ∘X times X′ is continuous and integrable on the compact cell. φ is integrable on every bounded interval, including the image endpoint interval. Neither integral can be justified by Lean's nonintegrable zero convention, and `deriv` is never its nondifferentiable fallback.

There is no custom definition in the statement, no quotient representative or arbitrary witness, and no reciprocal denominator. The hypotheses have their standard mathematical reading, and this is the complete stated substitution formula rather than a weaker auxiliary target. The compact-support, L∞-duality, vector-target, and weak-L¹-compactness traps do not arise: no support restriction, dual representation, vector target, or subsequence theorem is asserted. Coherence printed no note-specific warning for this note.

## Mechanical evidence and scope

`mfg.py coherence` was run without `--write`. It reported no argument-free `Prop` warning for these statements. It failed because `docs/ledger.csv` is out of date; that is a generated-record discrepancy, not a counterexample to the mathematics, and was left untouched. Its two note-specific task warnings are addressed below where applicable. The global summary also reports 378 upstream declarations without notes; that is documentation coverage, not an extra hypothesis. The inspected statement closure has no project-defined structure, bundled assumptions, or fixed proposition assumed as a theorem. Upstream typeclass instances supply the usual real analysis or finite sums, not an additional mathematical premise.

This is a fidelity review, not a new kernel replay. Existing current export/check records were read, and the solution and challenge signatures were inspected directly. No other auditor's comparison or seeded-test answer was read. Only the seven requested comparisons were written. The final form is checked with `mfg.py audit-form`.
