Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), Section 4.1, printed pp. 43–44, (4.1.1)–(4.1.2) and the example immediately after Definition 4.1.1:

- Standing probability space $(\Omega, \mathcal{F}, P)$ with filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ and a 1-dimensional Brownian motion $B_t$ started at $0$ (standing convention: $P = P^0$, and continuous version from p. 15, hence jointly measurable).
- From Example 3.1.9, $\int_0^t B_s\,dB_s = \frac{1}{2} B_t^2 - \frac{1}{2} t$, rewritten as $\frac{1}{2} B_t^2 = \int_0^t \frac{1}{2}\,ds + \int_0^t B_s\,dB_s$.
- Immediately after Definition 4.1.1: "For example, (4.1.1) (or (4.1.2)) may be represented by $d(\frac{1}{2} B_t^2) = \frac{1}{2}\,dt + B_t\,dB_t$."

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Ito-Process-Brownian-Square.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/ItoProcess.lean` (`AnalysisBase.Stochastic.isItoProcess_brownian_sq`)
- **Definitions reused:** `IsFilteredPreBrownianReal`, `IsItoProcess`.
- **No junk values:** `B` is jointly measurable, adapted, and in $L^2(dt \otimes P)$ on every $[0, T] \times \Omega$, so $B \in \mathcal{V}(0, T) \subseteq \mathcal{W}(0, T)$; the drift `1 / 2` is constant (hence jointly measurable, adapted, and integrable on every $[0, t]$); `itoIntegralW B ℱ P 0 t B` agrees a.s. with `itoIntegral B ℱ P 0 t B = B_t^2 / 2 - t / 2`; and `B 0 = 0` a.s.
- **Exact match:** `IsItoProcess (fun t ω ↦ B t ω ^ 2 / 2) (fun _ _ ↦ 1 / 2) B B ℱ P` faithfully represents $d(\frac{1}{2} B_t^2) = \frac{1}{2}\,dt + B_t\,dB_t$ in the sense of `Ito-Process` (ST3).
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
| `(hBm : Measurable (Function.uncurry B))` | standing | Joint measurability of $B$ (follows from Øksendal's p. 15 continuous-version convention; also needed for `B ∈ itoClassW`). |

### Fields of `IsFilteredPreBrownianReal B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianReal : IsPreBrownianReal B P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion started at $0$ under probability measure $P$. |
| `adapted : Adapted ℱ B` | source | $B_t$ is $\mathcal{F}_t$-measurable. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (B t - B s)) (ℱ s) P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Increments $B_t - B_s$ are independent of $\mathcal{F}_s$. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
