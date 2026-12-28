# Fidelity comparison: Eberlein-Smulian-Reflexive

Auditor: codex. Source-first reconstruction recorded before reading the note body, challenge, or production declaration.

## Source premises and quantifiers

Source: `brezisFunctionalAnalysisSobolev2010`, H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), checked in `literature/books/foundations/Brezis2011.pdf`; Theorem 3.19, printed p. 70 (PDF p. 85), with Section 3.2 and bidual conventions. The bibliography key resolves to that book.

For every real Banach space E, assume: for every sequence (x_n) in E whose norms have a uniform finite upper bound, there exist a strictly increasing sequence of natural-number indices n_k and a point x of E such that f(x_{n_k}) tends to f(x) for every continuous real linear functional f on E. Then E is reflexive, i.e. its canonical evaluation map into its continuous bidual is onto. The subsequence and limit may depend on the original bounded sequence; they must work simultaneously for every f. No separability, finite dimensionality or prior reflexivity is assumed.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source correspondence |
| --- | --- | --- |
| `{E : Type*}` | source | Arbitrary real Banach space. |
| `[NormedAddCommGroup E]` | standing | Normed additive vector-space structure. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention. |
| `[CompleteSpace E]` | source | Theorem 3.19 explicitly assumes Banach completeness. |
| `hseq` | source | Every bounded sequence has a weakly convergent subsequence. |
| `u : ℕ → E` within `hseq` | source | Universal original sequence. |
| `Bornology.IsBounded (Set.range u)` | source | A uniform finite norm bound on that sequence. |
| `x : E` within `hseq` | source | Existential weak limit in E, chosen after u. |
| `φ : ℕ → ℕ` within `hseq` | source | Existential subsequence index map, chosen after u. |
| `StrictMono φ` | source | Genuine strictly increasing subsequence indices. |
| `f : StrongDual ℝ E` within `hseq` | source | Every continuous real linear functional; quantified after the common x and φ. |
| `n : ℕ` in the convergence expression | source | Index tending to infinity along that subsequence. |
| `Tendsto (fun n => f (u (φ n))) atTop (nhds (f x))` | source | Weak convergence against each continuous functional. |
| `Φ : StrongDual ℝ (StrongDual ℝ E)` implicit in the surjectivity conclusion | source | Every bidual element must be represented by evaluation. |
| `y : E` existentially implicit in surjectivity | source | A preimage allowed to depend on Φ. |

No project-defined structure, bundle, or predicate occurs in the signature. In particular `hseq` is an explicit quantified premise, not a fixed proposition hidden in a zero-argument definition.

## Comparison and adversarial checks

The note gives exactly Theorem 3.19, rather than claiming the full arbitrary-subset version of Eberlein–Šmulian. Its title and statement clearly identify the reflexivity criterion. The cited Problem 10, pp. 448–450, was also checked: it constructs a sequence and a countable family of norming functionals to prove weak compactness from the subsequence property, consistent with the note's proof sketch. The source's §3.2 definition and Proposition 3.5 identify convergence in σ(E,E') with pointwise convergence against all f in E'.

The challenge and `lean/AnalysisBase/FunctionalAnalysis/EberleinSmulian.lean:382` have matching signatures. The order `∀ u, bounded u → ∃ x φ, StrictMono φ ∧ ∀ f, ...` is essential and correct. It does **not** allow a different subsequence or a different limit for each functional. `StrongDual ℝ E` is E's continuous dual. The pinned Mathlib definition of `NormedSpace.inclusionInDoubleDual` is evaluation, with value at x,f equal to f(x), so surjectivity means reflexivity in the source's precise canonical sense, not just existence of some abstract isomorphism E≃E**.

Witness dependence matches the source: x and φ depend on u (and E), and the final preimage of Φ depends on Φ; no uniform choice over all sequences or Φ is asserted. There are no quantitative constants. The production proof first treats Φ=0 and only then divides by its nonzero norm; the statement itself contains no division. This prevents an internal normalization from relying on an inverse-of-zero fallback.

Vacuity: R satisfies the premise by Bolzano–Weierstrass, with ordinary convergence implying convergence of every continuous linear functional; the zero space also satisfies it. Conversely l1 does not satisfy `hseq`: its unit vectors have no weakly convergent subsequence (coordinate tests force a zero candidate and the all-ones dual functional rules it out). Thus the dangerous inference “bounded in L1 implies weakly sequentially compact” has not been smuggled into the premise. There is no L-infinity-dual identification, derivative, integral, compact-support issue, or quotient representative. The real Banach setting is readable and serves the source's functional analysis result. Completeness is explicit, no separability is added, and the full reflexivity conclusion is retained.

Verdict: PASS

The bounded-sequence premise, common subsequence/limit, full continuous dual, and canonical surjectivity conclusion match the source and note exactly.

## Mechanical and scope checks

The read-only `python3 tools/mfg.py coherence` run reported no warning for this statement and no zero-argument `Prop` definition in its closure. Its nonzero exit concerned the stale generated book; unrelated warnings concerned three paper tasks and unnoted upstream declarations. These are not evidence of a defect in this statement and were not changed. No other system's comparison was read. This is a fidelity audit of the current source, note, challenge, and production statement; no new build or kernel replay was run.
