Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), Example 4.1.4 (printed pp. 45–46):

- Standing probability space $(\Omega, \mathcal{F}, P)$ with filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ and a 1-dimensional Brownian motion $B_t$ started at $0$ (standing convention: $P = P^0$, and continuous version from p. 15, hence jointly measurable).
- Example 4.1.4 derives $d(t B_t) = B_t\,dt + t\,dB_t$, i.e. $t B_t = \int_0^t B_s\,ds + \int_0^t s\,dB_s$.

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Ito-Process-Time-Brownian.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/ItoProcessTime.lean` (`AnalysisBase.Stochastic.isItoProcess_time_mul_brownian`)
- **Definitions reused:** `IsFilteredPreBrownianReal`, `IsItoProcess`.
- **No junk values:** The diffusion $v(s, \omega) = s$ is deterministic, measurable, and bounded on every $[0, T]$, so $v \in \mathcal{V}(0, T) \subseteq \mathcal{W}(0, T)$. The drift $u = B$ is jointly measurable (`hBm`), adapted (`hB.adapted`), and satisfies $E[\int_0^n \lvert B_s\rvert\,ds] < \infty$ for every $n \in \mathbb{N}$ by Tonelli, hence (4.1.5) holds a.s. On $\mathcal{V}(0, t)$, `itoIntegralW` agrees a.s. with `itoIntegral`, which equals $t B_t - \int_0^t B_s\,ds$ by `Ito-Integral-Time`. At $t = 0$, $0 \cdot B_0 = 0$.
- **Witnesses and dependencies:** No existential witness.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier. |
| `{mΩ : MeasurableSpace Ω}` | source | Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$. |
| `{B : ℝ≥0 → Ω → ℝ}` | source | 1-dimensional Brownian motion $B_t$. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | source | Filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$. |
| `{P : Measure Ω}` | source | Underlying probability measure (implied by `IsPreBrownianReal`). |
| `(hB : IsFilteredPreBrownianReal B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Filtered pre-Brownian motion started at $0$. |
| `(hBm : Measurable (Function.uncurry B))` | standing | Joint measurability of $B$ (follows from Øksendal's p. 15 continuous-version convention; matches `IsItoProcess.measurable_drift`, ruling ST3). |

### Fields of `IsFilteredPreBrownianReal B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianReal : IsPreBrownianReal B P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion started at $0$ under probability measure $P$. |
| `adapted : Adapted ℱ B` | source | $B_t$ is $\mathcal{F}_t$-measurable. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (B t - B s)) (ℱ s) P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Increments $B_t - B_s$ are independent of $\mathcal{F}_s$. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
