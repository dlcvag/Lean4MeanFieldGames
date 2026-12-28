# Fidelity comparison — Essential-Supremum-Countable-Subfamily

## Source premises recorded before reading the note and Lean

Auditor: codex. Source inspected first: `literature/books/foundations/Bog07-Vol1.txt`, §4.7(i), Theorem 4.7.1, printed pp. 277–278 (text lines 14804–14882). The canonical bibliography entry `Bog07` identifies Bogachev, Measure Theory (2007), Volumes I and II. The theorem quantifies over a measure space (X,A,μ) with σ-finite μ. L⁰ means real μ-measurable functions, ordered by almost-everywhere inequality, or their equivalence classes. For every family F with an upper bound h in this space, there is an at most countable subfamily whose pointwise supremum dominates each f∈F a.e. and lies below h a.e. The null set may depend on f. Completeness means order completeness for bounded-above families, not existence of a finite supremum for arbitrary families. The proof fixes f₀∈F; selection of a sequence presupposes nonemptiness. It first handles uniformly bounded nonnegative functions, enlarges the family by finite maxima, maximizes integrals, and takes increasing maxima. Thus the original family need not be directed; finite maxima need not belong to it. The concluding warning explicitly distinguishes an essential supremum from the pointwise supremum of an uncountable family.

Secondary source, where applicable: `literature/papers/GomesUcer2026/main.tex`, Lemma `lub-lemma` (lines 1339–1346), cited by canonical key `gomesExistenceStructureFirstOrder2026`. It quantifies over every nonempty family of Lebesgue measurable functions on a reference domain U and gives a sequence of members and a measurable f* such that finite maxima converge a.e. to f*, and every member is ≤f* a.e. A reference domain is an open Euclidean, torus, or space-time domain (line 1192), with Lebesgue measure. No upper bound is printed in that lemma. Its limit must be allowed to be extended real: the constant functions n on a domain of positive measure have no finite upper envelope. For a finite real-valued conclusion an additional finite a.e. upper bound is necessary. Witnesses may depend on the whole family and the measure; there is no uniform choice across families. Directedness is not a printed premise of either source theorem, but is relevant to obtaining increasing members rather than increasing finite maxima.

## Setting, definitions, and independent extension argument

Bogachev's §2.1.10 (printed pp. 108–109) uses completion-measurability and permits functions undefined on null sets. Lean uses total functions measurable for the supplied `MeasurableSpace`. To recover that convention, supply the completed space and extend representatives arbitrarily on their null exceptional sets. This does not impose completeness on every application: the result is also true for an uncompleted space and its measurable functions. It is not a claim that `Measurable` for the original sigma algebra equals completion-measurability. The note correctly says measurable, not a.e. measurable. This change of presentation preserves the source's a.e.-ordered result on choosing its completed sigma algebra.

Here is my independent proof of the extended-real version used to assess the generalizations under plan.md section 14 (general measure theory, reusable envelope constructions). On a finite-measure piece, for each rational q consider the measurable sets {fᵢ>q}. Choose finite unions with measures approaching the supremum of measures of all finite unions. Their countable union V contains each set modulo null sets: otherwise adjoining that set increases the limiting maximal measure. On a σ-finite exhaustion do this on each finite piece. The union of the selected indices over pieces and rationals is countable, K. Its pointwise extended-real supremum g is measurable. For each fixed i, outside the countable union of its rational exceptional sets, fᵢ≤g, since a rational separates any two distinct ordered extended reals. For any common a.e. upper bound h, countably many inequalities give g≤h a.e., without measurability of h. No uncountable intersection of full-measure sets is used. If K is empty its supremum is −∞, the correct bottom element. This proves existence with no boundedness hypothesis, including infinite values. It also recovers the source's bounded real case after choosing a member as a finite lower bound and a finite upper bound.

No project-defined structure, bundle, predicate or instance occurs in these theorem signatures: the only notions are upstream measure, measurability, sigma-finiteness, EReal/order/topology, filters and finite suprema. Thus there are no hidden project structure fields to classify. The a.e. order is `Filter.EventuallyLE` over `ae μ`, not pointwise order. EReal has genuine ±∞ endpoints and the order topology; its supremum is not the conditionally complete real supremum with an out-of-domain fallback. All statements are existential, so classical selection of indices does not assert a canonical pointwise representative. Essential suprema are unique modulo null sets by their two order inequalities; replacing each member by an a.e.-equal measurable representative preserves the envelope class, even for an uncountable family (each comparison has its own null set).

## Mechanical warnings and scope of verification

Attempted `PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` without `--write`. It failed before producing warnings: PermissionError opening `~/WorkLocal/lean4mfg/memory.lock`. Therefore this comparison does not claim a successful mechanical coherence run or a fresh kernel build. I inspected the source signatures, the entire proof module, and the independent challenge (which imports only Mathlib). The challenge and production signatures agree. Inspection of their statement dependencies finds no project-defined zero-argument Prop, assumed theorem in disguise, or bundled hidden premise. This addresses that trap manually; automated task/closure warning output remains unavailable in this sandbox. I did not read any other audit comparison or the seeded fixtures, and did not record an audit or run a writing git command.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `α : Type*` | source | The underlying set X; unrestricted general measure space. |
| `ι : Type*` | typing | Index presentation of the source family; repetitions are allowed. |
| `[MeasurableSpace α]` | standing | The sigma algebra, using the completion for the source convention described above. |
| `μ : Measure α` | source | The nonnegative measure. |
| `[SigmaFinite μ]` | source | Explicit in Bogachev 4.7.1. |
| `[Nonempty ι]` | source | Needed to select members as a sequence; explicit in lub-lemma, implicit when Bogachev fixes f₀∈F. |
| `f : ι → α → EReal` | ruled | plan.md section 14: extended-real envelope generalization, proved above; used for potentially unbounded envelopes. |
| `hf : ∀ i, Measurable (f i)` | source | Each member is measurable; completion/representative convention discussed above. |
| `i : ι` within `hf` | typing | Ranges over every member, not only the selected subfamily. |
| `u : ℕ → ι` (existential) | source | A countable sequence of members (repetitions permitted). |
| `i : ι` in the envelope bound | source | Every original member is below the envelope a.e.; null set may depend on i. |
| `h : α → EReal` in leastness | ruled | plan.md section 14: any upper bound, including nonmeasurable h; the countable argument above proves this strengthening. |
| `∀ i, f i ≤ᵐ[μ] h` | source | Antecedent expressing that h is an upper bound. |
| `i : ι` in that antecedent | typing | Ranges over the entire family. |
| `x : α` in each a.e. inequality | standing | The source a.e.-order convention; the event depends on the fixed indices and bounds. |
| `Measurable (fun x => ⨆ n, f (u n) x)` | source | Measurable countable supremum. |
| `x : α` in the pointwise supremum and convergence | ruled | plan.md section 14: everywhere convergence of these finite maxima in EReal, proved below. |
| `n : ℕ` in the supremum and convergence | typing | Countable enumeration and sequence time. |
| `k : ℕ` in the partial supremum | typing | Index of a member in the finite initial segment. |
| `k ≤ n` in the partial supremum | typing | Restricts to the nonempty initial segment 0,…,n. |

## Source → note → Lean; verdict

Verdict: PASS

The note discloses extended values, the lack of an upper-bound assumption, arbitrary comparison h, and the extra pointwise convergence conclusion. These are valid generalizations under plan.md section 14 by the proof above. Adjoin any i₀ to K and enumerate the resulting nonempty countable set, repeating elements if finite. The partial maxima over 0,…,n are monotone, and their supremum equals the supremum of the enumeration at each x. Monotone convergence in the compact extended-real order proves the stated convergence everywhere, even where that supremum is ±∞. This is stronger than the paper's a.e. convergence but true; it never asserts that the original selected functions themselves are monotone.

The note, independent challenge and production signature agree. In Lean `⨆ k ≤ n` is a bounded indexed supremum, with impossible proof fibers contributing the bottom element −∞, not zero. Its nonempty initial segment is precisely the finite maximum of the note. This is a genuine countable-subfamily realization, and implies the envelope target. The existential u depends on μ and the whole family, not on x or the subsequently quantified h; g is its actual pointwise supremum. No numerical constants occur.

For nonvacuity take one constant-zero member on a one-point probability space, and u constant; all conclusions hold. Nonempty is necessary even for zero measure because a map ℕ→∅ cannot exist. Constant functions n test the +∞ endpoint correctly; constant −∞ tests the bottom endpoint. There are no integrals, derivatives, division or `toReal` fallbacks. Representatives and classical choice affect only the permitted representative or enumeration, not the a.e. envelope class. No project definition requires separate definition verdicts. The notation is standard and serves measurable envelope construction. None of the four known compact-support/duality/vector-target/weak-L¹ traps is involved.
