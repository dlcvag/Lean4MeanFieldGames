# Fidelity comparison: Sobolev-One-Variable-Absolutely-Continuous

Auditor: codex.

## Source premises reconstructed before reading the note or Lean

Evans–Gariepy, literature/books/foundations/EvansGariepy2015.pdf, §4.9.1 Theorem 4.20, printed p. 188 (PDF 204): fix 1≤p<∞. For every real f∈W¹ᵖ_loc(R), its precise representative f* is absolutely continuous on every compact interval and (f*)′∈Lᵖ_loc. The proof identifies its classical derivative almost everywhere with the weak derivative of f, using an anchored primitive. Conversely, if f∈Lᵖ_loc equals almost everywhere a locally absolutely continuous g with g′∈Lᵖ_loc, then f∈W¹ᵖ_loc. Weak derivatives are distributional, tested against compactly supported C¹ real functions; Lebesgue measure and almost-everywhere equivalence are the conventions. The result specifies the precise representative, includes both directions, and excludes infinity in its stated range.

This reconstruction was written before opening the note body, target Lean, or challenge; only citation locators were consulted beforehand.

Verdict: PASS — the prescribed-derivative equivalence is faithful to its stated scope, and the infinity extension follows from local integrability.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Meaning and scope |
|---|---|---|
| `p : ℝ≥0∞` | typing | Extended exponent encodes infinity. |
| `hp : 1 ≤ p` | ruled (docs/SPEC_CHANGES.md, 5 December 2026, SobolevLines endpoints) | Finite source range plus justified infinity endpoint. |
| `u` (real-valued function) | source | The given almost-everywhere Sobolev value representative. |
| `g` (real-valued function) | source | The candidate derivative is fixed; source proof identifies this same derivative. |
| `hu : ∀ K, IsCompact K → MemLp u p (volume.restrict K)` | source | Local Lᵖ assumption on u. |
| `K` in `hu` | source | Every compact subset of the whole Euclidean domain. |
| `IsCompact K` in `hu` | source | Finite-measure localization. |
| `hg : ∀ K, IsCompact K → MemLp g p (volume.restrict K)` | source | Local Lᵖ assumption on the prescribed derivative. |
| `K` in `hg` | source | Every compact subset, independently of the set in hu. |
| `IsCompact K` in `hg` | source | Local integrability follows because p≥1. |
| `∀ φ` on the left of the equivalence | source | Every scalar real test function. |
| `ContDiff ℝ 1 φ` | source | C¹ test regularity. |
| `HasCompactSupport φ` | source | Compact support in the whole Euclidean domain. |
| `∃ v` on the right of the equivalence | ruled (plan.md, section 7, Restricted statements and project lemmas) | One almost-everywhere equal representative; precise-representative identification is disclosed as omitted. |
| `u =ᵐ[volume] v` | source | Correct almost-everywhere representative relation. |
| `∀ a : ℝ` | source | Every left interval endpoint. |
| `∀ b : ℝ` | source | Every right interval endpoint, for the same representative. |
| `a ≤ b` | source | Every compact ordered interval, including singletons. |
| `AbsolutelyContinuousOnInterval v a b` | source | Actual interval absolute continuity, not just continuity or a.e. differentiability. |
| `∀ᵐ t : ℝ` in the derivative clause | source | A Lebesgue-null exceptional set for the classical derivative. |
| `HasDerivAt v (g t) t` | source | Both derivative existence and the prescribed value. |
| `t : ℝ` in each integral | typing | Lebesgue integration variable. |

## Source against note; note against Lean

The source's membership characterization is formulated here with a candidate g supplied in advance and the same g in both the distribution identity and the classical derivative. Its proof establishes exactly that identification. The note states an equivalence, not merely the forward existence direction, and explicitly says that identification with the precise representative is omitted. This is a permissible, disclosed narrower conclusion under plan.md section 7. In dimension one continuous a.e.-equal representatives are in fact unique, but that additional theorem is not smuggled into the contract.

Read `lean/AnalysisBase/Sobolev/SobolevLines.lean:50` and `Challenges/AnalysisBase/Sobolev/SobolevLines.lean:24`. The local Lᵖ assumptions quantify over all compact sets; they are equivalent in this Euclidean setting to the usual local condition by compact exhaustion and finite covers. The left test quantifiers and negative integration-by-parts sign match the Statement. The existential v is outside the universal interval quantifiers and the derivative assertion: the theorem does not choose a different representative for each interval. `HasDerivAt` is stronger than an equation involving totalized `deriv` alone.

## Independent proof and witness dependence

Since p≥1, u and g are locally integrable, even at infinity. Let P(t)=∫₀ᵗg. P is locally absolutely continuous and P′=g almost everywhere. If the weak identity holds, u−P has zero distributional derivative. Testing against primitives of compactly supported zero-integral test functions proves u−P=c almost everywhere. Thus v=c+P works simultaneously on all compact intervals. Conversely, interval integration by parts for v and a compactly supported C¹ φ gives the whole-line identity, and replacing v by u a.e. preserves it. All integrands are integrable. This argument proves the p=∞ extension directly, without approximation in W¹∞. There is no quantitative constant; v may depend on u,g (and the fixed data), but not on the subsequently quantified interval, test function or evaluation point. In fact a continuous representative is pointwise unique once its a.e. class is fixed.

## Definitions, nonvacuity and junk values

The pinned Mathlib `AbsolutelyContinuousOnInterval` in `Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean` is equivalent to the usual finite-disjoint-interval epsilon-delta definition. The theorem assumes a≤b, so its unordered-interval implementation is harmless. `MemLp` includes a.e. strong measurability and finite norm. A compact set supporting φ also supports its derivative; bounded C¹ test factors times locally L¹ u,g are integrable. `deriv φ` is a genuine derivative. No project-defined predicate or hidden structure occurs.

For every p, u(t)=t, g(t)=1 and v=u satisfy all local assumptions and conclusions; the global functions need not be globally integrable. For u=0,g=1 the weak identity is false (choose a nonnegative nonzero bump), and no a.e.-zero locally AC v can have derivative 1. This checks that the equivalence actually constrains the derivative. A.e. equality, rather than pointwise equality of u and v, correctly permits modifying u at a point. No junk integral or arbitrary chosen representative determines the result.

## Mechanical checks and known traps

The export is current and the production/challenge exported signatures agree. `mfg.py coherence` has no warning or problem for this statement and no argument-free project `Prop` in its closure. The two global failures are stale generated book editions, not this statement; the upstream-note backlog is global. No other system's comparison was opened. This was a fidelity review with no build or audit-record mutation. `mfg.py audit-form` checks the completed comparison's form.

The target is scalar real. There is no vector-valued differentiation issue, assertion that the dual of L∞ is L¹, or L¹ weak subsequence argument. Compact support and integrability are checked explicitly above rather than inferred from a restricted measure.
