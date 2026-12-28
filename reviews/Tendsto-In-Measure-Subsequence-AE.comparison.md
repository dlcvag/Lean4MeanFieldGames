# Audit comparison: `Tendsto-In-Measure-Subsequence-AE`

Verdict: PASS

## Source reconstruction

- **Source:** V. I. Bogachev, *Measure Theory* (Springer, 2007), Vol. I, Theorem 2.2.3 (p. 111) and Theorem 2.2.5(i) (p. 112); H. Brezis (2011), Exercise 4.14(1) (p. 122).
- **Premises in source:**
  - A finite measure space $(X, \mathcal{A}, \mu)$.
  - A sequence of $\mu$-measurable (here a.e. strongly measurable) functions $f_n : X \to \mathbb{R}$ and a function $g : X \to \mathbb{R}$.
- **Conclusion in source:**
  - If $f_n \to g$ in measure, there exists a strictly increasing subsequence $(f_{n_k})$ converging to $g$ $\mu$-almost everywhere.
  - If $f_n \to g$ $\mu$-almost everywhere, then $f_n \to g$ in measure.

## Binder table

Target declaration: `AnalysisBase.Lp.tendstoInMeasure_subsequence_ae` in `Challenges.AnalysisBase.Lp.Vitali`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{α : Type u_1}`, `[MeasurableSpace α]`, `{μ : Measure α}`, `[IsFiniteMeasure μ]` | source | Finite measure space $(X, \mathcal{A}, \mu)$ in Bogachev Vol. I Theorems 2.2.3 and 2.2.5(i). |
| `{f : ℕ → α → ℝ}`, `{g : α → ℝ}` | source | Sequence $f_n$ and limit $g$ of real-valued functions (no separate measurability assumed on $g$). |
| `(hf : ∀ n, AEStronglyMeasurable (f n) μ)` | source | Almost-everywhere strong measurability of each $f_n$ (matching measurability with respect to the completed measure in Bogachev). |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** In the first conjunct, the strictly increasing subsequence index map `ns : ℕ → ℕ` depends on `α, μ, f, g`.
- **No junk values or vacuity:** `StrictMono ns` ensures a genuine subsequence; `TendstoInMeasure` uses outer measure on arbitrary sets, so no measurability of `g` is needed and no junk defaults occur.
- **Note vs. Lean:** The note's Statement and Fidelity section match `tendstoInMeasure_subsequence_ae` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `Tendsto-In-Measure-Subsequence-AE`.
