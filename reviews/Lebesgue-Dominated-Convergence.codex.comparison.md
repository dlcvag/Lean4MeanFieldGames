# Fidelity comparison: Lebesgue-Dominated-Convergence

Auditor: codex. Date: 2026-11-23.

## Source premises recorded before Lean

Source checked: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Theorem 4.2, printed p. 90, with the measure-space conventions on p. 89, in `literature/books/foundations/Brezis2011.pdf`; bibliography key `brezisFunctionalAnalysisSobolev2010` records year 2011. Before reading the note body, challenge, or implementation, I reconstruct: on a measure space (Omega, M, mu), for every sequence f_n in real L^1(mu), every real pointwise limit function f and every g in L^1(mu), assume f_n(x) -> f(x) for almost every x and for each n, |f_n(x)| <= g(x) for almost every x. Then f belongs to L^1(mu) and ||f_n-f||_1 -> 0. Chapter 4 assumes sigma-finiteness but explicitly says it is not essential. Functions are identified a.e. All quantifiers over n are uniform only in the choice of the single dominating g; exceptional null sets may initially depend on n, because there are countably many n. No convergence rate or constants are asserted.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| Universe level | typing | No mathematical restriction. |
| `α : Type*` | source | The underlying set of the measure space. |
| `[MeasurableSpace α]` | standing | The source sigma-algebra M. |
| `μ : Measure α`, with no sigma-finiteness instance | ruled | Arbitrary measure is allowed by plan.md section 14, measure-theory setting; independent proof below justifies dropping the book's explicitly nonessential standing assumption. |
| `f : ℕ → α → ℝ` | source | The real sequence f_n. |
| `f₀ : α → ℝ` | source | The specified pointwise a.e. limit. |
| `g : α → ℝ` | source | The one dominating function, fixed before n. |
| `hf : ∀ n, Integrable (f n) μ` | source | Every f_n is in L¹. |
| The universal `n : ℕ` in `hf` | source | All terms, not merely a subsequence. |
| `hg : Integrable g μ` | source | The integrable majorant. |
| `hae : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))` | source | A.e. pointwise convergence, with x quantified outside convergence in n. |
| `hdom : ∀ n, ∀ᵐ x, abs(f n x) ≤ g x` | source | The source's per-term a.e. domination. |
| The universal `n : ℕ` in `hdom` | source | Every term obeys domination. |
| The a.e. `x : α` in `hdom` | source | Null sets may depend on n; countability makes this equivalent to a simultaneous a.e. bound. |

There are no project-defined structures or bundled assumptions. The statement uses upstream `Integrable`, `eLpNorm` and filter convergence.

## Source, note, and Lean

The source conclusion includes both integrability of the limit and L¹ norm convergence. Both are present in the note and in the exact challenge/production signatures. The limit is not assumed integrable or measurable in advance; integrability is proved. The generalized measure-space setting is disclosed in Fidelity. Arbitrary representatives are harmless: the hypotheses and conclusion are invariant under a.e. changes, including changes to f₀ on the exceptional set.

Independent proof of the section 14 generalization: intersect the countably many full-measure sets giving domination with the a.e. convergence set. There |f₀|<=g, so f₀ has finite integral; it is a.e. strongly measurable as the a.e. limit of the measurable sequence. The nonnegative functions |f_n-f₀| converge a.e. to zero and are bounded by 2g. Fatou's lemma applied to 2g-|f_n-f₀|, or the dominated-convergence argument for nonnegative integrals, gives integral |f_n-f₀| -> 0. These facts for nonnegative integrals require no sigma-finiteness. The intended use includes arbitrary restricted measures, as allowed in section 14.

## Definitions, junk values, and dependencies

`Integrable` was checked in Mathlib: it requires a.e. strong measurability and a finite integral of the norm. The current `eLpNorm` checks a.e. strong measurability and returns infinity, not zero, for nonmeasurable input. At exponent 1 it is the nonnegative integral of the absolute value. Since the conclusion proves f₀ integrable, each difference f_n-f₀ is integrable, and its `ENNReal` seminorm is finite and agrees with the ordinary L¹ norm. Convergence in `ENNReal` to zero for these finite values is precisely convergence of those real norms. No junk Bochner-integral default, division by zero, derivative, or missing measurability hypothesis can prove this conclusion vacuously.

For nonvacuity use f_n=f₀=0 and g=0 on any measure space; more generally use f_n=f₀=h, g=|h| for any integrable h. The zero measure is a legitimate degenerate case. The theorem has no existential constants or witnesses and makes no convergence-rate claim. The scalar target is explicitly R, so no Banach-valued theorem has lost its target assumptions. This is genuine strong L¹ convergence under domination, not the invalid bounded-L¹ weak-subsequence principle. Neither L-infinity duality nor compact support occurs. All hypotheses have direct standard mathematical readings; the whole source result is retained.

## Mechanical warnings and scope of check

The parent auditor ran `python3 tools/mfg.py coherence` read-only on this checkout. It emitted no warning for this declaration and no nullary-`Prop` warning for its statement closure. The command's nonzero result was an unrelated stale generated book; unrelated open-task/upstream-coverage warnings do not supply hypotheses here. I inspected the cited source, note, challenge, implementation signature and relevant upstream definitions. This is a fidelity audit, not a fresh kernel replay. I did not read another comparison, run an audit-recording command, or change the statement.

Verdict: PASS

The source, note and Lean agree, and dropping sigma-finiteness is a valid, explicitly disclosed section 14 generalization.
