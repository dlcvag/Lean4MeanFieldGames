# Audit comparison: `Egorov-Theorem`

Verdict: PASS

## Source reconstruction

- **Source:** H. Brezis (2011), Theorem 4.29 (p. 115); V. I. Bogachev (2007), Vol. I, Theorem 2.2.1 (p. 110); L. C. Evans and R. F. Gariepy (2015), Theorem 1.16 (p. 23).
- **Premises in source:**
  - A finite measure space $(X, \mathcal{A}, \mu)$ (or a measurable set of finite measure in $\mathbb{R}^n$ in Evans–Gariepy).
  - Measurable functions $f_n : X \to \mathbb{R}$ (or $\mathbb{R}^m$ in Evans–Gariepy) converging $\mu$-almost everywhere to an a.e. finite limit $g$ (without a separate measurability hypothesis on $g$).
  - A real tolerance $\varepsilon > 0$.
- **Conclusion in source:** There exists a measurable set $T \subseteq X$ with $\mu(T) < \varepsilon$ (equivalently $\mu(T) \le \varepsilon$ since $\varepsilon > 0$ is arbitrary) such that $f_n \to g$ uniformly on $X \setminus T$.

## Binder table

Target declaration: `AnalysisBase.Lp.egorov_theorem` in `Challenges.AnalysisBase.Lp.Vitali`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{α : Type u_1}`, `[MeasurableSpace α]`, `{μ : Measure α}`, `[IsFiniteMeasure μ]` | source | Finite measure space $(X, \mathcal{A}, \mu)$ in Brezis Theorem 4.29 and Bogachev Theorem 2.2.1. |
| `{f : ℕ → α → ℝ}`, `{g : α → ℝ}` | source | Real-valued sequence $f_n$ and limit $g$ (everywhere finite, as in Brezis/Bogachev after modifying on a null set). |
| `(hf : ∀ n, StronglyMeasurable (f n))` | source | Measurability of each $f_n$ (for `ℝ`-valued functions, `StronglyMeasurable` is equivalent to `Measurable`). |
| `(hg : StronglyMeasurable g)` | ruled | Restricts the sources' statements by assuming measurability of the limit $g$ explicitly (unused by the proof, automatic when $\mu$ is complete); satisfies the restricted-statement rule decided 22 November 2026 in plan.md section 7 (explicitly stated in Statement, true as written, and Fidelity explicitly notes the sources do not require it). |
| `(hfg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))` | source | Pointwise $\mu$-almost everywhere convergence $f_n \to g$. |
| `{ε : ℝ}`, `(hε : 0 < ε)` | source | Positive measure tolerance $\varepsilon > 0$. |

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** The measurable exceptional set `t : Set α` depends on `α, μ, f, g, ε`, matching the sources.
- **No junk values or vacuity:** `μ t ≤ ENNReal.ofReal ε` for all `ε > 0` is equivalent to `μ t < ENNReal.ofReal ε` for all `ε > 0` (by applying to `ε / 2`). `TendstoUniformlyOn f g atTop tᶜ` asserts genuine uniform convergence at every point of `tᶜ`.
- **Note vs. Lean:** The note's Statement and Fidelity section match `egorov_theorem` faithfully, explicitly disclosing the extra `StronglyMeasurable g` hypothesis and the real-valued setting.

## Coherence warnings

None reported by `mfg.py coherence` for `Egorov-Theorem`.
