# Fidelity comparison: Distance-Function-Gradient-Norm-One

## Source premises reconstructed first

Source: `literature/books/foundations/EvansGariepy2015.pdf`, Theorem 3.14 proof, printed pp. 141–142, steps 1–3. For a Euclidean dimension n, every nonempty compact K in R^n defines d(x)=inf_{c in K}|x-c|. The proof first establishes d is 1-Lipschitz and hence differentiable Lebesgue-almost everywhere. At each differentiability point x outside K, a nearest c exists, |x-c|>0, and the inward segment gives |Dd(x)|=1. Thus the exceptional set is Lebesgue null in the complement of K; no boundary regularity, interior, or positive measure of K is required. Dd is the classical derivative, identified with its Euclidean gradient. This is an explicitly proved intermediate conclusion, not the whole level-set integration theorem.

These premises were recorded before opening the challenge or implementation. Citation metadata was used only to locate the source.


## Verdict and comparison

Verdict: PASS — the source's explicit intermediate conclusion, the note's Statement, the challenge, and the implementation agree, including existence of the derivative and restriction to the complement of K.

Reviewed `lean/AnalysisBase/GeometricMeasure/DistanceLevelSets.lean:96` against `Challenges/AnalysisBase/GeometricMeasure/DistanceLevelSets.lean:24`. The note correctly identifies this as steps 1–3 of the proof, not as the whole of Theorem 3.14. The assertion is printed explicitly on p. 142, so it is not an uncited project lemma. The added differentiability conjunct states the existence established on p. 141. Compactness and nonemptiness are retained exactly; no measure-zero hypothesis on K has been introduced.

## Binder inventory

| Binder or hypothesis | Classification | Meaning and source correspondence |
|---|---|---|
| `n : ℕ` | source | Euclidean dimension in Theorem 3.14; the harmless zero-dimensional extension is checked below. |
| `K : Set (EuclideanSpace ℝ (Fin n))` | source | Arbitrary subset of the source Euclidean space. |
| `hK : IsCompact K` | source | Compactness of K. |
| `hne : K.Nonempty` | source | Nonemptiness of K. |
| `x` in the almost-everywhere conclusion | source | Lebesgue-almost every point outside K. |
| `y` in each `fun y => Metric.infDist y K` | typing | Dummy variable displaying the distance function, not an additional premise. |

There are no project structure fields to inventory. Euclidean topology, norm, Borel structure, and volume are the canonical instances, not extra universally quantified structures. Restriction to `Kᶜ` is the source's domain of the conclusion, not an assumption of a positive-measure complement. Compactness makes K closed and its complement Borel.

## Definitions, junk values, and independent check

`Metric.infDist` is the real infimum distance, with the empty-set fallback excluded by `hne`. Compactness supplies a nearest point c; the value of the distance does not depend on choosing one nearest point rather than another. The derivative is the Fréchet derivative and its continuous-linear-map norm equals the Euclidean length of the gradient of a scalar function. Its carrier is correct, with no quotient representative. Definition checks: body correct; carrier correct; representative independence automatic; characterization is the actual distance and derivative, not just a compatible predicate; no arbitrary choice enters the conclusion.

My proof check: the distance is 1-Lipschitz, hence differentiable almost everywhere and has derivative norm at most one. At a differentiability point x outside K, choose a nearest c. The triangle inequality gives d(c+s(x-c))=s d(x) for 0<=s<=1. The left derivative at s=1 agrees with the derivative of the differentiable composition, so Dd(x)(x-c)=d(x)=|x-c|>0. The operator norm bound gives the reverse inequality. The implementation's use of uniqueness of the derivative within [0,1] at 1 validates precisely this one-sided step; it does not incorrectly assume the segment formula beyond its endpoint.

`DifferentiableAt` is a conclusion, never a premise. Thus `fderiv=0` at a non-differentiability point cannot create a spurious success. There are no integrals or divisions in the target. The constant 1 is universal; the exceptional null set may depend on n and K, as in the source. A nearest-point witness may depend on x and K but does not survive into the conclusion.

Non-vacuity: n=1, K=[0,1] yields derivative -1 on (-infinity,0) and +1 on (1,infinity). For K={0,1}, the midpoint is an actual exceptional point, which confirms why the almost-everywhere qualifier is necessary. For n=0, a nonempty K is the whole singleton space, so the restricted measure is zero. This explicitly documented extension adds only an empty-domain case; it does not make the positive-dimensional theorem vacuous. Removing nonemptiness would be wrong: n=1, K empty gives d identically zero and derivative norm zero everywhere. Extending the conclusion onto K would likewise fail for K=[0,1].

Readability and strength: every premise is elementary geometric language. The complete claimed gradient assertion is present; it is not substituted for the separate shell theorem.

## Citation-format finding

`mfg.py coherence` reports that reference 1 has no printed page at the end of its locus. The current text is `Theorem 3.14, pp. 141 to 142, proof, steps 1 to 3`. The verified location is correct; moving the page range to the end would satisfy the parser. This is a citation-format gate failure, not a mathematical fidelity failure, and the PASS does not claim that the branch passes coherence. The source pages were checked directly; no citation was silently accepted on the note's authority.

## Mechanical evidence and scope

The existing export was checked to be current before running `mfg.py coherence`; no rebuild was needed. The exported production statement agrees with its challenge statement, and the existing challenge-check record lists the target(s) as passed, with none unproved. This is existing compiled evidence, not a new kernel replay. Each target's exported local statement closure contains only that target theorem: no project-defined bundle, hidden structure field, or argument-free proposition occurs. `coherence.disguised_theorems` reports no warning for these targets.

The full coherence run reports an out-of-date ledger, two unrelated citation-relation errors, and the gradient-norm note's citation-locus error. It also reports the aggregate backlog of 388 upstream declarations without notes. These are not assertions that the present hypotheses include unproved theorems. No records or source files were changed. No other system's comparison was read.

Known traps checked: there is no compact-support/density claim, no identification of the dual of L-infinity, and no inference of weak compactness from an L1 bound. The ambient spaces are explicit finite-dimensional real Euclidean spaces; no missing infinite-dimensional or vector-valued integration hypothesis is hidden in the notation.

Form validation: `mfg.py audit-form` accepted all seven requested comparisons, including this one. A valid comparison form does not change its stated mathematical or metadata verdict.
