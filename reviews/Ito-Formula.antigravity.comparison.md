Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), Section 4.1, Theorem 4.1.2 (printed pp. 44–45) and (4.1.9) (printed p. 46):

- Standing probability space $(\Omega, \mathcal{F}, P)$ with filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ and a 1-dimensional Brownian motion $B_t$ started at $0$ (standing convention from p. 15: continuous version, hence jointly measurable and a.s. continuous paths).
- $X_t$ is an Itô process $dX_t = u\,dt + v\,dB_t$ (Definition 4.1.1): $v \in \mathcal{W}_{\mathcal{H}}$, $u$ is $\mathcal{H}_t$-adapted with $P(\int_0^t \lvert u\rvert\,ds < \infty\text{ for all } t \ge 0) = 1$, and $X_t = X_0 + \int_0^t u\,ds + \int_0^t v\,dB_s$ (with the standing convention from p. 33 that $\int_0^t f\,dB_s$ denotes a $t$-continuous version).
- $g \in C^2([0, \infty) \times \mathbb{R})$ (twice continuously differentiable on the closed half-plane $[0, \infty) \times \mathbb{R}$).
- Conclusion: $Y_t = g(t, X_t)$ is again an Itô process, given in (4.1.9) by
  $$g(t, X_t) = g(0, X_0) + \int_0^t \Bigl(\partial_t g + \partial_x g\,u + \tfrac{1}{2} \partial_{xx} g\,v^2\Bigr)(s, X_s)\,ds + \int_0^t \partial_x g(s, X_s)\,v_s\,dB_s.$$

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Ito-Formula.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/ItoFormula.lean` (`AnalysisBase.Stochastic.isItoProcess_comp`)
- **Definitions reused:** `IsFilteredPreBrownianReal`, `IsItoProcess` (`lean/AnalysisBase/Spec/Stochastic/`).
- **Exact match with (4.1.9):** The conclusion states `IsItoProcess (fun t ω ↦ g t (X t ω)) ... ... B ℱ P` with the exact drift and diffusion of (4.1.9).
- **No junk values in derivatives:** `g` is `ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)`. For every `t : ℝ≥0`, `t ≥ 0` lies in `Set.Ici 0`, so `derivWithin (fun r ↦ g r (X t ω)) (Set.Ici 0) t` is a genuine derivative (one-sided at `t = 0`), and for each fixed `t ≥ 0`, `x ↦ g t x` is globally `C²` on `ℝ`, so `deriv (g t) (X t ω)` and `deriv (deriv (g t)) (X t ω)` are genuine ordinary first and second derivatives everywhere. Values of `g` at `t < 0` play no role.
- **Extra regularity hypotheses on `X`:** `hXm`, `hXa`, `hXc` follow the owner's recorded ruling ST4 (`docs/SPEC_CHANGES.md`, 18 Dec 2026; `docs/STOCHASTIC_PLAN.md`, ST4), and `hXa` is genuinely needed (counterexample: $X_t = B_1$ with $u = v = 0$ and $g(t, x) = tx$).
- **Non-vacuity:** Satisfiable with a continuous jointly measurable Brownian motion (by `Brownian-Motion-Existence`) and $X = \frac{1}{2} B^2$ (by `Ito-Process-Brownian-Square`).
- **Witnesses and dependencies:** No existential witness; directly asserts `IsItoProcess` for $g(t, X_t)$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier. |
| `{mΩ : MeasurableSpace Ω}` | source | Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$. |
| `{B X u v : ℝ≥0 → Ω → ℝ}` | source | Brownian motion $B$, Itô process $X$, drift $u$, diffusion $v$. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | source | Filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$. |
| `{P : Measure Ω}` | source | Underlying probability measure (implied by `IsPreBrownianReal`). |
| `(hB : IsFilteredPreBrownianReal B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Filtered pre-Brownian motion started at $0$. |
| `(hBm : Measurable (Function.uncurry B))` | standing | Joint measurability of $B$ (follows from Øksendal's p. 15 continuous-version convention). |
| `(hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)` | standing | Almost surely continuous paths of $B$ (Øksendal's p. 15 convention). |
| `(hX : IsItoProcess X u v B ℱ P)` | source | $X$ is the Itô process $dX_t = u\,dt + v\,dB_t$ (Definition 4.1.1). |
| `(hXm : Measurable (Function.uncurry X))` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST4) | Joint measurability of $X$ (Itô's formula takes this as a hypothesis while `IsItoProcess` stays unchanged). |
| `(hXa : Adapted ℱ X)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST4) | Adaptedness of $X$ (required for the new drift/diffusion to be adapted). |
| `(hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST4) | Almost surely continuous paths of $X$ (Øksendal's p. 33 convention for stochastic integrals). |
| `{g : ℝ → ℝ → ℝ}` | source | Smooth transformation $g(t, x)$ (values at $t < 0$ unused). |
| `(hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))` | source | $g \in C^2([0, \infty) \times \mathbb{R})$ (Theorem 4.1.2). |

### Fields of `IsFilteredPreBrownianReal B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianReal : IsPreBrownianReal B P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion started at $0$ under probability measure $P$. |
| `adapted : Adapted ℱ B` | source | $B_t$ is $\mathcal{F}_t$-measurable. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (B t - B s)) (ℱ s) P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Increments $B_t - B_s$ are independent of $\mathcal{F}_s$. |

### Fields of `IsItoProcess X u v B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `mem_itoClassW : ∀ T, v ∈ itoClassW ℱ P 0 T` | source | $v \in \mathcal{W}_{\mathcal{H}}$ (Definition 4.1.1, (4.1.4)). |
| `measurable_drift : Measurable (Function.uncurry u)` | ruled (docs/SPEC_CHANGES.md, 19 Dec 2026; docs/STOCHASTIC_PLAN.md, ST3) | Joint measurability of drift $u$ so $\int_0^t u\,ds$ is a Lebesgue integral. |
| `adapted_drift : Adapted ℱ u` | source | Drift $u$ is $\mathcal{F}_t$-adapted (Definition 4.1.1). |
| `ae_lintegral_drift_lt_top : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s, ‖u s ω‖ₑ ∂(timeVolume 0 t) < ∞` | source | Condition (4.1.5): $P(\int_0^t \lvert u\rvert\,ds < \infty\text{ for all } t \ge 0) = 1$, using `∫⁻`. |
| `ae_eq : ∀ t, X t =ᵐ[P] fun ω ↦ X 0 ω + ∫ s, u s ω ∂(timeVolume 0 t) + itoIntegralW B ℱ P 0 t v ω` | source | Equation (4.1.3), almost surely for each $t$. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
