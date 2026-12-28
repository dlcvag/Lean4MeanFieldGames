Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 3.2, Corollary 3.2.6, (3.2.3), printed p. 33:

> Let $f(t, \omega) \in \mathcal V(0, T)$ for all $T$. Then $M_t(\omega) = \int_0^t f(s, \omega)\,dB_s$ is a martingale w.r.t. $\mathcal F_t$ and
> $$P\Bigl[\sup_{0 \le t \le T} \lvert M_t \rvert \ge \lambda\Bigr] \le \frac{1}{\lambda^2} \cdot E\Bigl[\int_0^T f(s, \omega)^2\,ds\Bigr]; \qquad \lambda, T > 0. \quad (3.2.3)$$

## Declarations

`Challenges.AnalysisBase.Stochastic.ItoContinuousVersion` states:

1. `martingale_itoIntegral`
2. `measure_sup_itoIntegral_le`

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `{mΩ : MeasurableSpace Ω}`, `{B}`, `{ℱ}`, `{P}` | source | Filtered measure space and real process $B$. |
| `hB : IsFilteredPreBrownianReal B ℱ P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion for `ℱ` (implies `IsProbabilityMeasure P`). |
| `hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s` | standing | Definition 3.1.2 (p. 25) assumption that null sets lie in $\mathcal F_t$ (here measurable null sets in $\mathcal F_0$). |
| `hfm`, `hfa`, `hf` | source | Definition 3.1.4 conditions asserting $f \in \mathcal V(0, T)$ for every $T \ge 0$. |
| `{M}`, `hMm : ∀ t, Measurable (M t)`, `hM` | standing | Measurable version $M$ of $t \mapsto \int_0^t f\,dB$ (Definition 2.1.4). |
| `hMc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω` (part 2) | standing | Continuous-version convention stated immediately before Corollary 3.2.6 (p. 33). |
| `(T : ℝ≥0)`, `{ε : ℝ}`, `hε : 0 < ε` (part 2) | source | Parameters $T \ge 0$ (including trivial $T = 0$) and $\lambda > 0$ (renamed `ε`). |

## Conclusion and non-vacuity

- In `measure_sup_itoIntegral_le`, the iterated Bochner integral on the RHS is genuine because `hf T` gives $L^2((dt|_{[0,T]}) \otimes P)$ integrability.
- Supremum is taken in `ℝ≥0∞`, avoiding junk values.
- `Martingale` matches Definition 3.2.2 (i)–(iii).

## Note vs Lean

`vault/AnalysisBase/Stochastic/Ito-Integral-Martingale.md` matches both declarations and clearly notes the measurable null sets, continuous version, and `ε` naming.

## Verdict

Verdict: PASS.
