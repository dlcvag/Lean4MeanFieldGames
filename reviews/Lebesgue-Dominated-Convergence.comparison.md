# Fidelity comparison: Lebesgue-Dominated-Convergence

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis (2011), Theorem 4.2 (dominated convergence), printed p. 90 (PDF 105); chapter standing assumptions on printed p. 89 (PDF 104). I read both. Standing: $(\Omega, \mathcal{M}, \mu)$ is a measure space, assumed $\sigma$-finite "even though this is not essential"; $L^1$ is the space of real-valued integrable functions. Theorem 4.2: $(f_n)$ a sequence in $L^1$ with (a) $f_n(x) \to f(x)$ a.e.; (b) there is $g \in L^1$ with $|f_n(x)| \le g(x)$ a.e. for each $n$. Then $f \in L^1$ and $\|f_n - f\|_1 \to 0$. Measurability of $f$ is not a separate hypothesis: $f$ is an a.e. limit.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `α`, `MeasurableSpace α`, `μ : Measure α` | ruled | Book: $\sigma$-finite measure space, with the remark that $\sigma$-finiteness is not essential. Lean: any measure. More general, allowed by plan.md line 995 (section 14) ("General measures, with the hypotheses actually needed"). Sketch: the proof of dominated convergence uses only countable additivity (Fatou/monotone convergence), so it holds on any measure space. |
| `f : ℕ → α → ℝ` | typing | Real-valued as in the book. |
| `f₀ g : α → ℝ` | typing | Representatives of the limit and the majorant. |
| `hf : ∀ n, Integrable (f n) μ` | source | $f_n \in L^1$. |
| `hg : Integrable g μ` | source | $g \in L^1$. |
| `hae : ∀ᵐ x, Tendsto (n ↦ f n x) atTop (𝓝 (f₀ x))` | source | (a). |
| `hdom : ∀ n, ∀ᵐ x, \vert f n x\vert  ≤ g x` | source | (b), null set may depend on $n$, as in the book. |
| conclusion `Integrable f₀ μ` | source | $f \in L^1$ (includes a.e. strong measurability, which holds for an a.e. limit of such functions). |
| conclusion `Tendsto (n ↦ eLpNorm (f n - f₀) 1 μ) atTop (𝓝 0)` | source | $\Vert f_n - f\Vert _1 \to 0$; since $f_n - f_0$ is integrable, `eLpNorm … 1` is the genuine $L^1$ seminorm (as `ℝ≥0∞`, finite). |

Constants and witnesses: none.

## Traps

- Junk values: `eLpNorm` is $\infty$ for a non-a.e.-strongly-measurable function, but the first conclusion gives integrability of $f_0$, hence of $f_n - f_0$, so the second conclusion is about a finite quantity. No `∫` is used. Measurability and integrability appear as hypotheses ($f_n$, $g$) and as a conclusion ($f_0$); none silently absent.
- Vacuity: constant sequences satisfy everything; not vacuous.
- Class restriction: none (measure more general than the book's; real values as in the book).
- Statement stands alone: yes; $L^1$ is spelled out through "functions in $L^1(\alpha,\mu)$" and the norm is the standard $L^1$ norm.
- Mathlib restatement: yes. The proof is `aestronglyMeasurable_of_tendsto_ae` + `hasFiniteIntegral_of_dominated_convergence` + `MeasureTheory.tendsto_lintegral_norm_of_dominated_convergence` (plus `eLpNorm_one_eq_lintegral_enorm`). The note should carry `restates_mathlib: MeasureTheory.tendsto_lintegral_norm_of_dominated_convergence`.
- Fidelity section: accurate (Theorem 4.2, printed p. 90; discloses dropping $\sigma$-finiteness).

Verdict: PASS

Faithful to Theorem 4.2; the generalization to arbitrary measures is covered by plan.md line 995.
