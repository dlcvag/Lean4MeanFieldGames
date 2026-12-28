# Independent fidelity comparison: Nonnegative-Function-Indicator-Series

## Source reconstruction recorded before project statement inspection

Audit system: codex. Source-only reconstruction, 23 November 2026. I read AGENTS.md and plan.md section 7 and section 14, then Evans–Gariepy (2015), Theorem 1.12, printed p. 19, section 1.1.4 on measurable functions, and Definitions 1.1 and 1.3 in section 1.1.1, through the supplied local PDF extraction. I have not read this note, its metadata, its Lean/challenge, or any earlier comparison in this audit.

The standing space X is an arbitrary nonempty set; μ is an outer measure defined on all subsets. μ-measurability is Carathéodory measurability. A map is μ-measurable when inverse images of open sets are μ-measurable. Theorem 1.12 quantifies over every μ-measurable f:X→[0,∞], allowing f=+∞ and requiring neither integrability nor finiteness of μ. It concludes existence of a sequence of μ-measurable subsets A_k, k≥1, with the pointwise identity f(x)=Σ_{k≥1}(1/k)1_{A_k}(x) for every x∈X. The series is a nonnegative extended-real sum and may diverge to +∞. The coefficients are exactly the harmonic reciprocals; the sets need not be disjoint. They may depend on the full function f. The greedy construction chooses A_1={f≥1}, and A_k={f≥1/k+Σ_{j<k}(1/j)1_{A_j}}. Partial sums increase and stay below f. For f(x)=∞ all sets contain x and the harmonic series diverges; for finite f(x), infinitely many terms must be skipped and the residual is then at most 1/k along those indices, forcing the full residual to zero. Only a sigma-algebra of measurable sets is needed in this argument; the numerical values of μ do not enter.


## Inspected project material

After recording the source reconstruction, I read `vault/AnalysisBase/Lp/Nonnegative-Function-Indicator-Series.md`, the actual `exists_measurableSet_eq_tsum_indicator` in `lean/AnalysisBase/Lp/DecompositionNonnegative.lean`, and its independent target in `Challenges/AnalysisBase/Lp/DecompositionNonnegative.lean`. I inspected Mathlib's `MeasurableSpace`, `Measurable`, `MeasurableSet`, indicator semantics, and `ENNReal.tsum_eq_iSup_nat`. Antigravity is the note's statement author. `docs/SPEC_CHANGES.md` has no specific ruling for this target. No previous comparison or seeded fixture was read.

## Binder table

No project-defined predicate, structure, or bundle occurs. The ordinary upstream sigma-algebra fields are expanded here to make explicit that they do not assert the result.

| Binder or hypothesis | Classification |
|---|---|
| Universe level of X | typing |
| `X : Type*`, an arbitrary underlying set, allowing empty X; plan.md section 14, proof below | ruled |
| `[MeasurableSpace X]`, arbitrary sigma-algebra in place of an outer measure; plan.md section 14, proof below | ruled |
| `MeasurableSpace.MeasurableSet' : Set X → Prop`, designation of measurable sets; plan.md section 14 | ruled |
| `MeasurableSpace.measurableSet_empty`, empty set measurable; plan.md section 14 | ruled |
| `MeasurableSpace.measurableSet_compl`, complement closure; plan.md section 14 | ruled |
| Set argument of complement closure | typing |
| Measurability premise of complement closure | typing |
| `MeasurableSpace.measurableSet_iUnion`, countable-union closure; plan.md section 14 | ruled |
| Sequence of sets in countable-union closure | typing |
| Measurability premise for each member of that sequence | typing |
| `f : X → ℝ≥0∞` | source |
| `hf : Measurable f` | source |
| Existential sequence `A : ℕ → Set X` | source |
| `k : ℕ` in the measurable-set conclusion, shifted from positive integers | typing |
| `MeasurableSet (A k)` for each k | source |
| `x : X` in the pointwise identity | source |
| `k : ℕ` bound by the infinite sum | typing |
| Dummy argument in `fun _ => ((k : ℝ≥0∞) + 1)⁻¹` | typing |
| Pointwise equality to the harmonic indicator series | source |

## Source, note, and target comparison

The source permits +∞ values and uses an actual extended nonnegative series. The note retains both features, and the actual implementation and challenge agree with it exactly. The only index change is k≥1 to k≥0 with coefficient 1/(k+1); no coefficient is omitted and none is altered. There is no assumption that A_k are disjoint, nested, finite in measure, or independent of f. The same single sequence works at every x, as in the source, rather than choosing a different sequence of sets after each point.

The Fidelity paragraph explicitly explains replacing outer-measure measurability by an arbitrary sigma-algebra. The source's statement is recovered by choosing the Carathéodory sigma-algebra; source measurability into [0,∞] then agrees with ordinary measurability into its Borel sigma-algebra. No completion, finite-measure, sigma-finiteness, or topology on X is required. The generalization serves the note's identified use in reducing general nonnegative functions to measurable sets, independently of the particular measure later integrated against. It remains readable as an elementary measurable-space theorem, as required by plan.md section 14.

Independent proof of every generalization ruled by plan.md section 14: start with s₀=0. Given measurable s_k, choose A_k={x:(k+1)⁻¹+s_k(x)≤f(x)} and set s_{k+1}=s_k+(k+1)⁻¹1_{A_k}. Measurability is preserved by continuous/order operations on ENNReal and finite piecewise definitions on measurable sets; s_k is nondecreasing and bounded above pointwise by f. At a fixed point let L=sup_k s_k(x). If L<f(x), then L is finite and the positive residual f(x)-L eventually dominates every reciprocal 1/(k+1). Every subsequent greedy increment is then taken. Their harmonic tail is unbounded, contradicting s_k(x)≤L. Hence L=f(x), including f(x)=∞. The extended sum is exactly this supremum of finite partial sums. This uses only sigma-algebra axioms, never the values of an outer measure. For empty X choose A_k=∅ and the pointwise assertion is vacuous in the ordinary mathematical sense, not via inconsistent premises.

The note gives the theorem number and printed page correctly. Its section locator says 1.1.3; the source places the theorem in 1.1.4. This is a bibliographic locator typo, not a change in statement or ambiguity about which numbered theorem is cited. The parent is informed of it; only this comparison is within my write scope.

## Definitions, representations, and junk-value checks

The carrier `ENNReal` is [0,∞], not ℝ or a finite-only subtype. Its order-top element is allowed in f and in the sum. The sigma-algebra is an ordinary measurable-space structure; the fields listed above are standard closure axioms and hide no approximation theorem. `Measurable` is the inverse-image-of-Borel-sets condition. `Set.indicator A (fun _ => c) x` is c on A and zero off A, so the Lean syntax is exactly the source's coefficient times characteristic function. The body, carrier, and characterization of all these definitions are correct.

In this codomain `tsum` is *not* the zero fallback for a divergent real series: `ENNReal.tsum_eq_iSup_nat` identifies it with the supremum of finite partial sums, possibly infinity. Every denominator k+1 is strictly positive and finite, so neither zero division nor infinity inversion changes a coefficient. No derivative or integral is involved. The greedy proof uses finite L before converting it to a real number, so `toReal ∞=0` is not being used to justify the target.

The conclusion is pointwise and not about quotient representatives. No arbitrary representative or choice is in its meaning; the proof even provides a deterministic greedy construction. Satisfiability and edge cases can be checked concretely: f=0 is represented by all A_k empty; f=∞ by all A_k=X and the harmonic sum infinity; on a singleton with f=1 the greedy construction takes the first term and none later. Infinite total measure is irrelevant. The theorem is the entire source representation, including the demanding infinite-value case, not a statement limited to simple or bounded functions.

There is no Lp exponent endpoint, vector-valued duality, compact-support-on-restricted-measure issue, or weak-L¹ compactness assertion. The parent coherence run reports no target-specific/nullary-Prop warning. Aggregate missing-upstream-note and unrelated stale-book warnings do not affect this target's semantics. No build or approval/audit-record mutation was performed.

The measurable-space generalization is justified and disclosed; the source and actual formal target retain the same representation and quantifier strength.

Verdict: PASS
