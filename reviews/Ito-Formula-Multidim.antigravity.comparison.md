Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), Section 4.2, Theorem 4.2.1 (printed p. 49):

- Standing probability space $(\Omega, \mathcal{F}, P)$ with filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ and an $m$-dimensional Brownian motion $B = (B_1, \dots, B_m)$ (standing convention from p. 15: continuous version, hence jointly measurable and a.s. continuous paths).
- $X = (X_1, \dots, X_n)$ is an $n$-dimensional Itô process $dX = u\,dt + v\,dB$ (4.2.1)–(4.2.3), with $u_i, v_{ij}$ satisfying the conditions of Definition 4.1.1, and $X$ continuous and adapted (standing convention from p. 33).
- $g = (g_1, \dots, g_p) : [0, \infty) \times \mathbb{R}^n \to \mathbb{R}^p$ is $C^2$.
- Conclusion: $Y_t = g(t, X_t)$ is again an Itô process, with component $k$ satisfying
  $$dY_k = \frac{\partial g_k}{\partial t}(t, X)\,dt + \sum_i \frac{\partial g_k}{\partial x_i}(t, X)\,dX_i + \frac{1}{2} \sum_{i, j} \frac{\partial^2 g_k}{\partial x_i \partial x_j}(t, X)\,dX_i\,dX_j,$$
  where $dB_i\,dB_j = \delta_{ij}\,dt$ and $dB_i\,dt = dt\,dB_i = 0$.

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Ito-Formula-Multidim.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/ItoFormulaMultidim.lean` (`AnalysisBase.Stochastic.isItoProcessMultidim_comp`)
- **Definitions reused:** `IsFilteredPreBrownianMotion`, `IsItoProcessMultidim`.
- **Exact algebraic match:** Substituting $dX_i = u_i\,dt + \sum_l v_{il}\,dB_l$ and $dX_i\,dX_j = \sum_l v_{il} v_{jl}\,dt$ gives the exact drift $\partial_t g_k + \sum_i \partial_i g_k\,u_i + \frac{1}{2} \sum_{i, j} \partial_{ij} g_k \sum_l v_{il} v_{jl}$ and diffusion $\sum_i \partial_i g_k\,v_{il}$.
- **No junk values:** `hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)` ensures `derivWithin (fun r ↦ g r (X t ω)) (Set.Ici 0) t` is genuine for all `t : ℝ≥0` (one-sided at `t = 0`), and `fderiv ℝ (g t)` and the second directional `fderiv` along `EuclideanSpace.single i 1`, `EuclideanSpace.single j 1` are genuine everywhere on `ℝⁿ`.
- **Witnesses and dependencies:** No existential witness.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier. |
| `{mΩ : MeasurableSpace Ω}` | source | Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$. |
| `{n m p : ℕ}` | source | Dimensions of $X$, $B$, and $g$. |
| `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}` | source | $m$-dimensional Brownian motion. |
| `{X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}` | source | $n$-dimensional Itô process. |
| `{u : Fin n → ℝ≥0 → Ω → ℝ}` | source | Drift vector $u = (u_i)$. |
| `{v : Fin n → Fin m → ℝ≥0 → Ω → ℝ}` | source | Diffusion matrix $v = (v_{il})$. |
| `{ℱ : Filtration ℝ≥0 mΩ}` | source | Filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$. |
| `{P : Measure Ω}` | source | Underlying probability measure (implied by `IsPreBrownianMotion`). |
| `(hB : IsFilteredPreBrownianMotion B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | $m$-dimensional filtered pre-Brownian motion started at $0$ (vector increment independence gives $dB_i\,dB_j = 0$ for $i \ne j$). |
| `(hBm : Measurable (Function.uncurry B))` | standing | Joint measurability of $B$ (Øksendal's p. 15 continuous-version convention). |
| `(hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)` | standing | Almost surely continuous paths of $B$ (Øksendal's p. 15 convention). |
| `(hX : IsItoProcessMultidim X u v B ℱ P)` | source | $X$ is the $n$-dimensional Itô process (4.2.1)–(4.2.3). |
| `(hXm : Measurable (Function.uncurry X))` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST4) | Joint measurability of $X$. |
| `(hXa : Adapted ℱ X)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST4) | Adaptedness of $X$. |
| `(hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST4) | Almost surely continuous paths of $X$ (Øksendal's p. 33 convention). |
| `{g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}` | source | Smooth map $g(t, x)$ (values at $t < 0$ unused). |
| `(hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))` | source | $g \in C^2([0, \infty) \times \mathbb{R}^n; \mathbb{R}^p)$ (Theorem 4.2.1). |

### Fields of `IsFilteredPreBrownianMotion B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianMotion : IsPreBrownianMotion B 0 P` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Independent real pre-Brownian coordinates started at $0$ under probability measure $P$. |
| `adapted : Adapted ℱ B` | source | $B_t$ is $\mathcal{F}_t$-measurable. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (B t - B s)) (ℱ s) P` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Vector increment $B_t - B_s$ is independent of $\mathcal{F}_s$. |

### Fields of `IsItoProcessMultidim X u v B ℱ P`

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `mem_itoClassW : ∀ i j T, v i j ∈ itoClassW ℱ P 0 T` | source | Each $v_{ij} \in \mathcal{W}_{\mathcal{H}}$ (4.2.1). |
| `measurable_drift : ∀ i, Measurable (Function.uncurry (u i))` | ruled (docs/SPEC_CHANGES.md, 19 Dec 2026; docs/STOCHASTIC_PLAN.md, ST3) | Joint measurability of each drift $u_i$. |
| `adapted_drift : ∀ i, Adapted ℱ (u i)` | source | Each drift $u_i$ is $\mathcal{F}_t$-adapted. |
| `ae_lintegral_drift_lt_top : ∀ i, ∀ᵐ ω ∂P, ∀ t, ∫⁻ s, ‖u i s ω‖ₑ ∂(timeVolume 0 t) < ∞` | source | Condition (4.1.5) for each $u_i$, using `∫⁻`. |
| `ae_eq : ∀ i t, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ X 0 ω i + ∫ s, u i s ω ∂(timeVolume 0 t) + ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (v i j) ω` | source | Equation (4.2.1), almost surely for each $i$ and $t$. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
