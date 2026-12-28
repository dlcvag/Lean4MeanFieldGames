# Dominated-Subsequence — codex fidelity comparison

Date: 2026-11-27.

Source reconstruction (recorded before opening the production Lean or challenge)

Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Theorem 4.9, pp. 94–95; checked in `literature/books/foundations/Brezis2011.pdf`. The bibliography key `brezisFunctionalAnalysisSobolev2010` points to this 2011 book; the key suffix is not its publication year. PDF page numbers are printed page numbers + 15.

Standing setting: (Ω, M, μ) is a sigma-finite measure space (Chapter 4 opening, printed p. 89); functions are real valued, and functions equal almost everywhere are identified (p. 90). For every 1≤p≤∞, sequence f_n∈L^p and f∈L^p satisfying ||f_n−f||_p→0, there exist a strictly increasing k:ℕ→ℕ and h∈L^p with f_{k(n)}→f almost everywhere and |f_{k(n)}|≤h almost everywhere simultaneously for all n. Both k and h may depend on the whole sequence and its limit. The source explicitly includes p=∞.

Order disclosure: citation metadata/Fidelity citation lines were used to locate the source before this reconstruction; the complete note, production Lean, and challenge were not opened until afterward.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| universe level | typing | Universe of the measure-space carrier. |
| `α : Type*` | source | Arbitrary underlying set Ω. |
| `MeasurableSpace α` | standing | The source sigma algebra. |
| `μ : Measure α` | ruled | Arbitrary measure, permitted by plan.md section 14; independent proof below removes sigma finiteness. |
| `p : ℝ≥0∞` | source | Includes all finite exponents and ∞. |
| `hp : 1 ≤ p` | source | Exactly the source range 1≤p≤∞. |
| `f : ℕ → α → ℝ` | source | Arbitrary real function sequence. |
| `f₀ : α → ℝ` | source | Specified limit representative. |
| `hf : ∀ n, MemLp (f n) p μ` | source | Every term lies in Lp. |
| `n : ℕ` in the premise | typing | Universal sequence index. |
| `hf₀ : MemLp f₀ p μ` | source | Limit lies in Lp. |
| `hlim` | source | The Lp norm of the difference tends to zero. |
| `φ : ℕ → ℕ` in the conclusion | source | One existential subsequence, independent of the point x. |
| `h : α → ℝ` in the conclusion | source | One existential common dominator, independent of k. |
| `StrictMono φ` | source | Strictly increasing subsequence indices. |
| `MemLp h p μ` | source | The dominator itself belongs to Lp. |
| `x : α` in the a.e.-convergence conclusion | source | A.e. point with convergence of the entire selected sequence. |
| `k : ℕ` in the dominance conclusion | source | Every selected term is dominated. |
| `x : α` in the a.e.-dominance conclusion | source | Null sets may initially depend on k, equivalently one common null set by countability. |

Verdict: PASS

Source against note and Lean. Theorem 4.9 includes 1≤p≤∞ and supplies both a.e. convergence and one Lp dominator. All of these are retained. `hp` allows p=∞, and no `hp_top` silently removes it. `StrictMono φ` is a genuine subsequence. The quantifier `∀ k, ∀ᵐ x` is equivalent to `∀ᵐ x, ∀ k` since k ranges over ℕ; it does not allow incompatible exceptional sets across an uncountable family. The same h bounds every term and belongs to Lp.

Independent proof for arbitrary measures. Choose a strictly increasing φ with ||f_{φ(k)}−f₀||_p≤2^(−k). For 1≤p<∞ define H_N=Σ_(k≤N)|f_{φ(k)}−f₀|. Minkowski bounds ||H_N||_p by Σ2^(−k)≤2. Monotone convergence applied to H_N^p gives an a.e. finite H=Σ_k|f_{φ(k)}−f₀| in Lp with norm at most 2. Set h=|f₀|+H. Each selected term is dominated by h, and summability of its pointwise errors implies f_{φ(k)}→f₀ a.e. For p=∞, outside the countable union of exceptional null sets each error is at most 2^(−k); the same H is bounded by 2 and h∈L∞. No finite or sigma-finite measure assumption is used. This supplies the plan.md section 14 justification and supports the nonlinear limit-passage use named by the note.

Witness dependencies. φ and h may depend on μ,p, the entire sequence and its limit, but are chosen before k and x. There is no promised universal pointwise bound independent of the data. The explicit construction gives a common dominator, rather than merely a uniform bound on Lp norms.

Vacuity, totalized sums, and representatives. On [0,1] take f_n=1+1/(n+1) and f₀=1. This meets the hypotheses for every allowed p, and φ=id, h=2 satisfy the conclusion. In the implementation the chosen h uses a real `tsum`, which can be a junk zero when the series is not summable. The proof first establishes a.e. summability via `summable_norm_of_tsum_eLpNorm_ne_top` and the geometric norm bound; all bounds on h are asserted only a.e. Thus its arbitrary values on the exceptional null set neither spoil domination nor its Lp membership. This directly checks the possible choice/junk trap in the constructed witness. Norm convergence and membership are also a.e.-invariant, and countability preserves a.e. convergence when changing representatives.

Readability and strength. Both promised properties, not merely a.e. subsequential convergence, occur in the conclusion. Endpoints 1 and ∞ are included. There is no false vector-valued statement, scalar-duality identification or compact-support assertion. No unjustified inference from boundedness in L¹ is made: the hypothesis is strong Lp convergence.

Definitions and closure. At this pin, `MemLp f p μ` is defined as `eLpNorm f p μ < ∞`. Crucially, `eLpNorm` itself is ∞ when f is not almost everywhere strongly measurable; thus `MemLp` includes measurability, not just a numeric bound. For 0<p<∞ the norm is the p-th root of the nonnegative integral of |f|^p; at ∞ it is the essential supremum. `Integrable` explicitly includes almost-everywhere strong measurability and finiteness of the integral of the norm. `Lp` consists of a.e.-equivalence classes with finite norm. These are upstream definitions, not project-defined bundles. The exported local statement closure contains only the theorem, so there are no project structure fields or argument-free assumptions to expand. All assertions involving representatives are a.e.-invariant (a countable intersection handles a sequence). These theorem notes do not require separate definition verdicts; body, carrier, representative independence and choice dependence of the used definitions were nevertheless checked.

Mechanical checks. `python3 -B tools/mfg.py coherence` emitted no warning or failure naming this note, and no argument-free-Prop warning for its closure. Its global exit 1 was caused by “the built book edition is out of date”; three unrelated paper-task warnings and the aggregate notice of 388 undocumented upstream declarations were also printed. This is not a passing global coherence check. Production and challenge exported statement expressions are identical; source signatures and the note’s displayed signature also agree. No new build or kernel replay is claimed.

