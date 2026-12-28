Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), Example 4.2.2 (printed p. 49):

- Standing probability space $(\Omega, \mathcal{F}, P)$ with filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$, $P = P^0$ (standing convention from p. 23: Brownian motion started at $0$), and continuous version of Brownian motion (standing convention from p. 15).
- Let $n \ge 2$ and let $B = (B_1, \dots, B_n)$ be Brownian motion in $\mathbb{R}^n$, and set $R(t, \omega) = \lvert B(t, \omega)\rvert = (B_1^2 + \dots + B_n^2)^{1/2}$.
- Conclusion:
  $$dR = \sum_{i=1}^n \frac{B_i\,dB_i}{R} + \frac{n - 1}{2R}\,dt.$$

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Bessel-Process.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/BesselProcess.lean` (`AnalysisBase.Stochastic.isItoProcessMultidim_bessel`)
- **No junk values:** Where $B_t(\omega) = 0$, Lean assigns `0` to $B_i / R$ and $(n - 1) / (2R)$. Since $n \ge 2$, $E[\int_0^t \lvert B_s\rvert^{-1}\,ds] < \infty$, so $\{(s, \omega) : B_s(\omega) = 0\}$ has $(ds \otimes P)$-measure zero and no integral depends on the values at $0$. The sharp hypothesis `hn : 2 ≤ n` is kept (for $n = 1$, Tanaka's formula adds a nonzero local time term).
- **Witnesses and dependencies:** No existential witness.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier. |
| `{mΩ : MeasurableSpace Ω}` | source | Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$. |
| `{n : ℕ}` | source | Ambient dimension $n$. |
| `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}` | source | $n$-dimensional Brownian motion $B = (B_1, \dots, B_n)$. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | source | Filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$. |
| `{P : Measure Ω}` | source | Underlying probability measure (implied by `IsPreBrownianMotion`). |
| `(hn : 2 ≤ n)` | source | Dimension $n \ge 2$ (necessary; false for $n = 1$). |
| `(hB : IsFilteredPreBrownianMotion B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | $n$-dimensional filtered pre-Brownian motion started at $0$ (Øksendal's standing p. 23 convention "$P$ means $P^0$"). |
| `(hBm : Measurable (Function.uncurry B))` | standing | Joint measurability of $B$ (Øksendal's p. 15 continuous-version convention). |
| `(hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)` | standing | Almost surely continuous paths of $B$ (Øksendal's p. 15 convention). |
| `{R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}` | source | Radial process $R$ viewed in $\mathbb{R}^1$ to match `IsItoProcessMultidim`. |
| `(hR : ∀ t ω, R t ω 0 = ‖B t ω‖)` | source | $R(t, \omega) = \lvert B(t, \omega)\rvert$. |

### Fields of `IsFilteredPreBrownianMotion B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianMotion : IsPreBrownianMotion B 0 P` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Independent real pre-Brownian coordinates started at $0$ under probability measure $P$. |
| `adapted : Adapted ℱ B` | source | $B_t$ is $\mathcal{F}_t$-measurable. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (B t - B s)) (ℱ s) P` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Vector increment $B_t - B_s$ is independent of $\mathcal{F}_s$. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
