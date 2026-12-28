# Fidelity comparison: Projection-Convex-Nonexpansive

Auditor: codex. Source-first reconstruction recorded before reading the note body, Lean declaration, or challenge.

## Source premises and quantifiers

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), §5.1, Proposition 5.3, p.134, with Theorem 5.2 and the standing convention on p.132. H is a real Hilbert space (complete for its inner-product norm). For every nonempty closed convex K ⊆ H, the projection P_K is the unique distance minimizer in K supplied by Theorem 5.2. For all f₁,f₂ ∈ H, ‖P_K f₁−P_K f₂‖ ≤ ‖f₁−f₂‖. The constant is exactly 1 and is independent of H,K,f₁,f₂. There is no boundedness, finite dimension, separability, or linear-subspace hypothesis. The variational characterization is (f−P_K f,v−P_K f) ≤ 0 for every v ∈ K.

Source inspected: `literature/books/foundations/Brezis2011.pdf`; citation key `brezisFunctionalAnalysisSobolev2010` resolves in `bibliography/mfgv10_nn.bib` to this 2011 book (the key is unchanged).


## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `H` | typing | Lean universe bookkeeping. |
| `{H : Type*}` | standing | Arbitrary Hilbert space of §5.1. |
| `[NormedAddCommGroup H]` | standing | The norm associated with the inner product. |
| `[InnerProductSpace ℝ H]` | standing | The source's real inner-product structure. |
| `[CompleteSpace H]` | standing | The source defines Hilbert spaces to be complete. |
| `{K : Set H}` | source | Arbitrary subset to be projected onto. |
| `_hKne : K.Nonempty` | source | Proposition 5.3 explicitly requires nonemptiness. |
| `_hKc : IsClosed K` | source | Closedness is explicit even though unnecessary once minimizers are supplied. |
| `hK : Convex ℝ K` | source | Convexity is explicit. |
| `f₁ : H` | source | First arbitrary point. |
| `f₂ : H` | source | Second arbitrary point. |
| `u₁ : H` | source | Expands the source's `P_K f₁` notation. |
| `u₂ : H` | source | Expands the source's `P_K f₂` notation. |
| `hu₁ : u₁ ∈ K` | source | First projection belongs to K. |
| `hu₂ : u₂ ∈ K` | source | Second projection belongs to K. |
| `hmin₁ : ‖f₁-u₁‖ = ⨅ w : K, ‖f₁-w‖` | source | Theorem 5.2 definition of the first projection. |
| `hmin₂ : ‖f₂-u₂‖ = ⨅ w : K, ‖f₂-w‖` | source | Theorem 5.2 definition of the second projection. |
| `w : K` in the first infimum | source | Competitors range over all of K. |
| `w : K` in the second infimum | source | Competitors again range over all of K. |

There is no project-defined structure or bundle in the statement. The subtype `K` includes exactly membership in K, not a hidden analytic hypothesis.

## Source, note, and Lean

The note cites the correct proposition and page and preserves its complete real Hilbert setting. Its use of two specified minimizers is equivalent to the source's named projection: existence and uniqueness hold for every point under these assumptions by Theorem 5.2. The statement does not assume the distance estimate it is meant to prove. In particular, supplying minimizers here is an expansion of already-defined `P_K`, not a restriction of Proposition 5.3 or a replacement of its target by an existence lemma.

The declaration in `lean/AnalysisBase/FunctionalAnalysis/HilbertProjection.lean:45` and the independent target in `Challenges/AnalysisBase/FunctionalAnalysis/HilbertProjection.lean:32` have matching binders, two membership hypotheses, two minimization equations, and exactly the note's bound. The source and note have the same direction of the inequality. Neither bounded K nor finite-dimensional H is assumed. The constant 1 is fixed before all data and does not depend on K or either point. No new witness is quantified in the conclusion.

Independent proof check: write d=u₁−u₂. Projection inequalities with competitors u₂ and u₁ sum to ‖d‖² ≤ ⟨f₁−f₂,d⟩ ≤ ‖f₁−f₂‖‖d‖. If d=0 the result is immediate; otherwise divide by the positive ‖d‖. This proves the full target, including coinciding projections. The Lean proof performs this zero/positive split.

## Definitions, vacuity, junk values, and traps

Definition-body check: PASS. Real convexity is closure under real convex combinations; the two norm-infimum equalities characterize nearest points. Carrier/type check: PASS. The norm and inner product are compatible by `InnerProductSpace`; K is a genuine subset of H. Representative independence: PASS, no quotient representatives occur. Characterization check: PASS, the infimum is over precisely K and is attained by the supplied point. Arbitrary-choice check: PASS, no chosen projection function or fallback witness occurs in the statement; uniqueness makes any admissible minimizers identical.

The real infimum is safe: K is nonempty and its set of distance values is bounded below by 0, so this is the genuine real infimum, not a conditional-completeness fallback. For a concrete non-vacuity check take H=ℝ, K=ℝ, f₁=u₁=0, f₂=u₂=1: both minima equal 0 and the conclusion is the sharp equality 1≤1. K={0} gives the other useful boundary case. No derivatives, integrals, or reciprocals occur in the target. The proof's cancellation explicitly excludes a zero norm. There is no restricted-measure compact-support, L∞ duality, vector-target regularity, or L¹ weak-compactness issue. Every hypothesis has its usual mathematical reading and serves this projection statement.

## Mechanical warnings

The root auditor ran read-only `python3 tools/mfg.py coherence` for this batch. It exited 1 because the built book edition is out of date. Its only open-task warnings concerned unrelated GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, and GPSM16-Lemma-Parameters; it also summarized 331 upstream declarations without notes. It emitted no statement-specific warning for this note and no zero-argument `Prop` warning for its statement closure. These unrelated repository findings do not supply a premise or alter this statement. No build or ledger write was performed for this comparison.

Verdict: PASS — Proposition 5.3, the note, and the independent Lean target agree, with no excess premise or weakened conclusion.
