Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), Theorem 4.1.5 (printed p. 46):

- Standing probability space $(\Omega, \mathcal{F}, P)$ with filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ and a 1-dimensional Brownian motion $B_t$ started at $0$ (standing convention: $P = P^0$, and continuous version from p. 15).
- Integrand $f(s, \omega)$ is in the domain of the Itô integral (Definition 3.3.2: jointly measurable and adapted), and $s \mapsto f(s, \omega)$ is continuous and of bounded variation on $[0, t]$ for a.a. $\omega$.
- Conclusion:
  $$\int_0^t f(s)\,dB_s = f(t) B_t - \int_0^t B_s\,df_s.$$

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Ito-Integration-By-Parts.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/ItoIntegrationByParts.lean` (`AnalysisBase.Stochastic.itoIntegralW_eq_mul_sub_riemannStieltjes`)
- **Riemann–Stieltjes integral `L`:** The conclusion explicitly asserts existence of `L : ℝ` to which the tagged Riemann–Stieltjes sums $\sum_{j=0}^{K_N - 1} B(\sigma_{N, j}) (f(\tau_{N, j+1}) - f(\tau_{N, j}))$ converge along every sequence of tagged partitions of $[0, t]$ with mesh tending to $0$. Since such sequences exist (e.g. uniform partitions), `L` is uniquely determined (no choice ambiguity). At $t = 0$, every partition has $\tau_{N, j} = \sigma_{N, j} = 0$, so every sum is $0$ and $L = 0$, matching `itoIntegralW B ℱ P 0 0 f = 0` and $f(0) B_0 = 0$ a.s.
- **No junk values:** Continuity of $s \mapsto f(s, \omega)$ on $[0, t]$ a.s. implies $\int_0^t f(s, \omega)^2\,ds < \infty$ a.s.; combined with `hfm` and `hfa`, this places `f ∈ itoClassW ℱ P 0 t`, so `itoIntegralW` never hits its fallback `0`. The book omits `f(0) B_0` because $B_0 = 0$ a.s. (part of `IsPreBrownianReal`).
- **Witnesses and dependencies:** `L` may depend on `ω` (and on `B, f, t`), matching the pathwise Riemann–Stieltjes integral $\int_0^t B_s(\omega)\,df_s(\omega)$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier. |
| `{mΩ : MeasurableSpace Ω}` | source | Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$. |
| `{B f : ℝ≥0 → Ω → ℝ}` | source | Brownian motion $B_t$ and integrand $f(s, \omega)$. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | source | Filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$. |
| `{P : Measure Ω}` | source | Underlying probability measure (implied by `IsPreBrownianReal`). |
| `(hB : IsFilteredPreBrownianReal B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Filtered pre-Brownian motion started at $0$. |
| `(hBc : ∀ᵐ ω ∂P, Continuous fun s ↦ B s ω)` | standing | Almost surely continuous paths of $B$ (Øksendal's p. 15 convention). |
| `(hfm : Measurable (Function.uncurry f))` | standing | Condition (i) of Def. 3.3.2 (joint measurability, required for $\int_0^t f\,dB$). |
| `(hfa : Adapted ℱ f)` | standing | Condition (ii)' b) of Def. 3.3.2 (adaptedness, required for $\int_0^t f\,dB$). |
| `{t : ℝ≥0}` | source | Upper endpoint $t \ge 0$ (includes $t = 0$). |
| `(hfc : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ f s ω) (Set.Icc 0 t))` | source | $f(\cdot, \omega)$ is continuous on $[0, t]$ for a.a. $\omega$. |
| `(hfv : ∀ᵐ ω ∂P, BoundedVariationOn (fun s ↦ f s ω) (Set.Icc 0 t))` | source | $f(\cdot, \omega)$ is of bounded variation on $[0, t]$ for a.a. $\omega$. |

### Fields of `IsFilteredPreBrownianReal B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianReal : IsPreBrownianReal B P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion started at $0$ under probability measure $P$. |
| `adapted : Adapted ℱ B` | source | $B_t$ is $\mathcal{F}_t$-measurable. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (B t - B s)) (ℱ s) P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Increments $B_t - B_s$ are independent of $\mathcal{F}_s$. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
