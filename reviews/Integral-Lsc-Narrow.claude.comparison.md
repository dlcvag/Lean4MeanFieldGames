# Claude audit of Integral-Lsc-Narrow

## Premises (source first)
The note is tagged `project-lemma`, and its Fidelity says plainly that no source prints this statement; Bog07 is cited as context only. I checked that context in `literature/books/foundations/Bog07-Vol2.txt`. Bogachev, Vol. II, Corollary 8.2.5 (printed p. 185): X completely regular; (μ_α) a net of Borel probability measures converging weakly to a τ-additive (for example Radon) Borel probability measure μ; f bounded and lower semicontinuous. Conclusion: liminf_α ∫ f dμ_α ≥ ∫ f dμ. Weak convergence is convergence against every bounded continuous function. Proposition 8.9.8 (p. 215) is the functional form for bounded f. Both are for bounded f, so the note's statement (unbounded above, extended-real valued, bounded below) is compared against standard mathematics, as a project lemma.

The statement to check, as mathematics: X a metric space with its Borel σ-algebra; f : X → [-∞, +∞] lower semicontinuous with c ≤ f for some real c. Then μ ↦ ∫ f⁺ dμ − ∫ f⁻ dμ is lower semicontinuous on P(X) with the narrow topology.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| X : Type* | source | the space of the note's Statement |
| [MetricSpace X] | source | the note's Statement assumes a metric space (Bogachev's context has completely regular X; a metric space is completely regular) |
| [MeasurableSpace X] | typing | carrier of the σ-algebra |
| [BorelSpace X] | source | "equipped with its Borel σ-algebra" |
| f : X → EReal | source | f : X → [-∞, +∞] |
| hf : LowerSemicontinuous f | source | f lower semicontinuous |
| hbdd : ∃ c : ℝ, ∀ x, (c : EReal) ≤ f x | source | f bounded below by a real constant, as stated; it is necessary (see below) |
| μ : ProbabilityMeasure X (variable of the functional) | source | P(X), all Borel probability measures, with Mathlib's narrow topology (induced by μ ↦ ∫ g dμ for bounded continuous g ≥ 0, the usual weak topology) |

## Proof sketch (project lemma)
Let C = max(−c, 0). Since f ≥ −C, f⁻ ≤ C, so ∫ f⁻ dμ ≤ C < ∞ and the difference is never ⊤ − ⊤. The function g = f + C is lower semicontinuous with values in [0, ∞], and pointwise f⁺ + C = g + f⁻ with all terms nonnegative, so ∫ f⁺ − ∫ f⁻ = ∫ g − C in [−∞, +∞] (both sides are +∞ when ∫ f⁺ = ∞). On a metric space every open set U is an increasing union of closed sets and 1_U is the increasing limit of the bounded continuous functions min(1, n·d(x, X∖U)). A nonnegative lower semicontinuous g is the increasing limit of finite sums 2^{-n} Σ_k 1_{g > (k+1)/2^n}, each a combination of indicators of open sets. Hence g is the pointwise supremum of a countable directed family of bounded continuous nonnegative functions h_j, and by monotone convergence ∫ g dμ = sup_j ∫ h_j dμ. Each μ ↦ ∫ h_j dμ is narrowly continuous, so the supremum is lower semicontinuous, and so is the functional after subtracting the constant C. No separability or completeness is needed. The statement is true.

Necessity of the lower bound (it is not decorative): on X = ℝ take f(x) = −|x| and μ_n = (1 − 1/n)δ_0 + (1/n)δ_{n²} → δ_0 narrowly, with ∫ f dμ_n = −n → −∞ < 0 = ∫ f dδ_0.

## Note against Lean (and challenge)
Lean (`lean/AnalysisBase/Transport/NarrowConvergence.lean`) and the challenge `Challenges/AnalysisBase/Transport/NarrowConvergence.lean` state the same signature: binders as in the table, conclusion `LowerSemicontinuous fun μ : ProbabilityMeasure X => ((∫⁻ x, (f x).toENNReal ∂μ : ℝ≥0∞) : EReal) − ((∫⁻ x, (−f x).toENNReal ∂μ : ℝ≥0∞) : EReal)`. `EReal.toENNReal` sends ⊤ to ⊤, a real r to max(r, 0), and ⊥ to 0, so `(f x).toENNReal = f⁺(x)` and `(−f x).toENNReal = f⁻(x)`, exactly the note's f⁺ and f⁻. The topology on EReal is the order topology, so `LowerSemicontinuous` is the usual notion. Quantifiers agree with the note.

## Constants and witnesses
The conclusion is a qualitative semicontinuity statement with no constants or witnesses; the bound c appears only in the hypothesis.

## Junk values and vacuity
No Bochner integral is used, so no zero fallback: `lintegral` is always defined, and since f is lower semicontinuous it is Borel measurable, so these are genuine Lebesgue integrals. The EReal subtraction ⊤ − ⊤ = ⊥ cannot occur, because the second integral is at most C. Values ⊥ of f are excluded by hbdd. Hypotheses are satisfiable (for example f = 0, or f(x) = d(x, x₀) on any metric space), so the statement is not vacuous.

## Mechanical warnings
I did not run `mfg.py coherence` (it is not quick here); the statement's closure uses only Mathlib definitions (`ProbabilityMeasure`, `lintegral`, `EReal.toENNReal`, `LowerSemicontinuous`) and contains no argument-free `Prop` of the project.

## Readability and weak targets
Each hypothesis is standard. The statement is the full lower semicontinuity of the integral functional on P(X), stronger than Bogachev's bounded case, not a weakened stand-in.

Verdict: PASS
