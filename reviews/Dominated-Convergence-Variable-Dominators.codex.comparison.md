# Fresh independent Codex fidelity comparison

Audit date: 2026-11-23. This report replaces prior text without reading it. The source-premises section below was written to this comparison file before opening any of the eight target notes (including metadata), challenge files, or production Lean. Source locations were supplied externally. No existing comparison or audit fixture was consulted. Rules read: plan.md sections 7 and 14.

## Source premises recorded first

Source: Evans-Gariepy (2015), local literature/books/foundations/EvansGariepy2015.pdf, bibliography key evansgariepy2015, Theorem 1.20 printed p. 28 (PDF p. 44), inspected in text and rendered page. Standing conventions checked: preface xiv, printed pp. 1 and 24-26. A nonempty set X and an outer measure mu on all its subsets are fixed. Measurability is Caratheodory measurability; no finite-measure, sigma-finite, topological, or Euclidean assumption occurs here. The source uses extended-real functions, calls an integral that may be infinite integrable, and calls a measurable function summable precisely when the integral of its absolute value is finite. Functions are not identified modulo null sets.

For every measurable sequence f_k and measurable limit f, every summable sequence g_k and summable g, assume f_k -> f mu-almost everywhere, |f_k| <= g_k for every k, g_k -> g mu-almost everywhere, and the finite real integrals of g_k converge to that of g. Conclusion: the integrals of |f_k-f| converge to zero. Integrability of f_k and f follows from domination and the limit; it must not be replaced by Lean's zero fallback for nonintegrable Bochner integrals. No conclusion witness or free constant occurs; convergence refers to the full original sequence. Nonnegativity of g_k and g follows almost everywhere from the bound and limits, not a separate source premise. The countable sequence index may start at zero without changing the result. Real representatives recover the source's summable/finite-almost-everywhere case.

## Source, note, challenge, and production comparison

Inspected vault/AnalysisBase/Lp/Dominated-Convergence-Variable-Dominators.md, Challenges/AnalysisBase/Lp/Lusin.lean:44, and lean/AnalysisBase/Lp/Lusin.lean:150-260 after recording the preceding premises. The independent challenge, generated signature, and actual production declaration agree binder for binder. The author metadata is antigravity; this is an independent OpenAI-family audit.

The note states the full variable-dominator convergence result, including convergence of the integrals of the dominators. It does not replace them by one fixed dominator or merely assert convergence of signed integrals of f_k. The source's outer-measure convention corresponds to taking its Caratheodory measurable space; conversely ordinary measure theory supplies the same proof. No finite or sigma-finite measure assumption is introduced. The notation f_0 for the limit and f_k for the indexed sequence is slightly overloaded in prose, but Lean unambiguously separates f₀ from f 0 and imposes no equality between them.

The two genuine harmless extensions are explicitly covered here under plan.md section 14: measurable functions become almost-everywhere strongly measurable real functions, and a pointwise domination becomes domination almost everywhere for each index. Real-valued representatives lose no summable case of the source: g_k and g are finite almost everywhere by summability; domination and convergence make f_k and f finite almost everywhere too. Changes on the countable union of exceptional null sets preserve every integral and convergence premise. The measurable limit need not be assumed separately because it follows from the almost-everywhere limit. Empty base spaces, omitted by the book's standing nonemptiness convention, trivially satisfy the result. These are reusable measure-theory choices for restricted Lebesgue measures and do not change the theorem's content.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe parameter u_1 | typing | Universe bookkeeping only. |
| α : Type u_1 | ruled | General base set of the source; allowing the empty set is harmless under plan.md section 14. The own proof sketch below includes that case. |
| [MeasurableSpace α] | typing | Encodes the measurable sets implicit in the source; use its Caratheodory sigma algebra for the outer-measure version. |
| μ : Measure α | source | The integration measure; no finiteness, sigma-finiteness, or geometric premise. |
| f : ℕ → α → ℝ | source | The full source sequence f_k, with real representatives of its finite-a.e. values. |
| g : ℕ → α → ℝ | source | The full sequence of summable dominators g_k. |
| f₀ : α → ℝ | source | The source limit f, independent of the first sequence term. |
| g₀ : α → ℝ | source | The summable limit dominator g. |
| k : ℕ in hf, hg, hdom, limits, and conclusion | standing | Countably infinite sequence index; starting at 0 rather than 1 is a reindexing. |
| x : α in almost-everywhere statements and integrals | typing | Bound integration/pointwise variable, not an additional assumption. |
| hf : ∀ k, AEStronglyMeasurable (f k) μ | ruled | Almost-everywhere measurable representatives suffice for real-valued integration, as allowed by plan.md section 14 and justified below. |
| hg : ∀ k, Integrable (g k) μ | source | Source summability of every g_k, not its weaker convention of merely having an integral. |
| hg measurability component for every g k | source | Part of source summability; Mathlib Integrable explicitly includes AEStronglyMeasurable. |
| hg finite norm-integral component for every g k | source | Source integral of absolute value is finite. |
| hg₀ : Integrable g₀ μ | source | Source summability of the limiting dominator. |
| hg₀ measurability component | source | Included in source summability. |
| hg₀ finite norm-integral component | source | Included in source summability. |
| hf_lim : ∀ᵐ x, f k x → f₀ x | source | Almost-everywhere pointwise convergence of the original full sequence. |
| hdom : ∀ k, ∀ᵐ x, abs(f k x) ≤ g k x | ruled | Source pointwise bound relaxed on null sets; plan.md section 14 and countable-null-union argument below. |
| hg_lim : ∀ᵐ x, g k x → g₀ x | source | Source almost-everywhere convergence of dominators. |
| hg_int : integral(g k) → integral(g₀) | source | The crucial finite integral convergence premise of Theorem 1.20. |

No project-defined structure, predicate bundle, or hidden field occurs in the statement. The expanded Integrable components above are upstream rather than project bundles and are included to expose the finite-integral guard.

## Own proof sketch and definition checks

Take a single common full-measure set for all countably many bounds and both limits. The limit gives abs(f₀)<=g₀ and nonnegativity of the dominators. A.e. measurability of f₀ follows by the pointwise-limit theorem, and domination gives integrability of all f_k and f₀. Set G_k=g_k+g₀-abs(g_k-g₀)=2 min(g_k,g₀). Then 0<=G_k<=2g₀ and G_k→2g₀ a.e. Dominated convergence plus hg_int gives integral abs(g_k-g₀)→0. Set H_k=max(abs(f_k-f₀)-abs(g_k-g₀),0). It lies between 0 and 2g₀ and tends to zero a.e. Apply dominated convergence again and use abs(f_k-f₀)<=H_k+abs(g_k-g₀). This proves the general measure-space statement, including the empty-space case; no geometric or measure-finiteness property was used. Production explicitly follows this argument and establishes `hf_int`, `hf₀_int`, and `hf_diff_int` before the integral squeeze.

Although this is a theorem rather than a new definition: body PASS (ordinary real absolute difference and integral); carrier/type PASS (scalar measurable functions); representative independence PASS (all hypotheses and conclusions invariant under a.e. changes, with countability of the sequence); characterization PASS (genuine L¹ convergence of f_k-f₀); arbitrary choice PASS (no chosen representative is named in the result). Integrable means both a.e. strong measurability and finite norm integral, as verified in Mathlib/MeasureTheory/Function/L1Space/Integrable.lean:58.

## Quantifiers, witnesses, vacuity, and traps

There is no existential output or quantitative constant. A convergence modulus may depend on the entire input data and epsilon; the statement asserts neither a uniform rate nor a subsequence. For any measure take f_k=f₀=g_k=g₀=0; all hypotheses hold. A nonzero example is Lebesgue measure on [0,1] with all four functions equal to 1. No Lean witness was compiled.

Every integral in the hypotheses is integrable by hg or hg₀, and every conclusion integrand is integrable by abs/sub closure after the proved integrability of f_k and f₀. Thus Bochner's nonintegrable-zero convention cannot manufacture the conclusion. There is no derivative, division, or infinite-exponent conversion. The compact-support, scalar-duality, vector-target, and bounded-L¹ weak-compactness traps do not occur. The target is the full source convergence assertion, not a weaker lemma.

Mechanical evidence: the root's read-only coherence run reported no warning for this target and no zero-argument Prop warning; its exit 1 was solely an out-of-date generated book. This audit ran no build and does not claim fresh compilation or kernel checking. No audit/approval/review record was written and no Git write occurred.

Verdict: PASS
