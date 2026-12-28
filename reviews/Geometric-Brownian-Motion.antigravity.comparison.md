Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), Example 5.1.1 (printed pp. 66–67), (5.1.3)–(5.1.5) and the Remark after (5.1.6):

- Standing probability space $(\Omega, \mathcal{F}, P)$ with filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ and a 1-dimensional Brownian motion $B_t$ started at $0$ (standing convention: $P = P^0$, and continuous version from p. 15).
- For constants $r, \alpha \in \mathbb{R}$ and given $N_0$, the Itô population growth equation $dN_t = r N_t\,dt + \alpha N_t\,dB_t$ (5.1.3) has solution $N_t = N_0 \exp((r - \frac{1}{2}\alpha^2)t + \alpha B_t)$ (5.1.5).
- Remark after (5.1.6): if $B_t$ is independent of $N_0$, then $E[N_t] = E[N_0] e^{rt}$.

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/Geometric-Brownian-Motion.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/GeometricBrownianMotion.lean`
- **Three target theorems:**
  1. `isContinuousItoProcess_geometricBrownian`: verifies that (5.1.5) solves (5.1.3) as a continuous Itô process for any $\mathcal{F}_0$-measurable $N_0$ (no positivity needed).
  2. `integral_geometricBrownian`: proves $E[N_t] = E[N_0] e^{rt}$ for a pre-Brownian motion $B$ and integrable $N_0$ independent of $B_t$.
  3. `ae_eq_geometricBrownian_of_isSDESolution`: proves uniqueness among all solutions of (5.1.3) on $[0, T]$ in the sense of `IsSDESolution` (with $n = m = 1$, $\mathcal{F}_0$-measurable $Z$, and $E\lvert Z\rvert^2 < \infty$), without needing positivity of $N_t$.
- **No junk values:** In part 1, `N` is continuous, adapted, and jointly measurable, so $rN$ and $\alpha N$ satisfy all Itô process conditions. In part 2, `hN₀ : Integrable N₀ P` and Gaussian MGF integrability make both Bochner integrals genuine. In part 3, `IsSDESolution` carries all four integrand-regularity fields repaired on 19 Dec 2026 (`docs/SPEC_CHANGES.md`), so neither the drift integral nor `itoIntegralW` hits a fallback `0`.
- **Witnesses and dependencies:** No existential witness. Note that the generated `## Formal status` block omits `[ℱ 0]` on `hN₀` and displays only the first theorem; the challenge file explicitly requires `Measurable[ℱ 0] N₀` and `Measurable[ℱ 0] Z` and contains all three theorems.

## Table of binders and hypotheses

Applies per theorem as noted in the Reason column:

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*}` | typing | Sample space carrier (parts 1–3). |
| `{mΩ : MeasurableSpace Ω}` | source | Ambient $\sigma$-algebra $\mathcal{F}$ on $\Omega$ (parts 1–3). |
| `{B : ℝ≥0 → Ω → ℝ}` / `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}` | source | 1-dimensional Brownian motion $B_t$ (parts 1–3). |
| `{ℱ : Filtration ℝ≥0 mΩ}` | source | Filtration $\mathcal{H} = (\mathcal{H}_t)_{t \ge 0}$ (parts 1 and 3). |
| `{P : Measure Ω}` | source | Probability measure on $(\Omega, \mathcal{F})$ (implied by `IsPreBrownianReal` / `IsPreBrownianMotion`). |
| `(hB : IsFilteredPreBrownianReal B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Part 1: filtered pre-Brownian motion started at $0$. |
| `(hB : IsPreBrownianReal B P)` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Part 2: real pre-Brownian motion started at $0$ (only marginal law of $B_t$ enters). |
| `(hB : IsFilteredPreBrownianMotion B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Part 3: 1-dimensional filtered pre-Brownian motion started at $0$. |
| `(hBm : Measurable (Function.uncurry B))` | standing | Parts 1 and 3: joint measurability of $B$ (Øksendal's p. 15 convention). |
| `(hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)` | standing | Parts 1 and 3: a.s. continuous paths of $B$ (Øksendal's p. 15 convention). |
| `(r α : ℝ)` | source | Drift rate $r$ and volatility $\alpha$ (parts 1–3). |
| `{N₀ : Ω → ℝ}` / `{Z : Ω → EuclideanSpace ℝ (Fin 1)}` | source | Initial value $N_0$ / $Z$ (parts 1–3). |
| `(hN₀ : Measurable[ℱ 0] N₀)` / `(hZ : Measurable[ℱ 0] Z)` | source | Parts 1 and 3: $\mathcal{F}_0$-measurability of the initial value. |
| `(hN₀ : Integrable N₀ P)` | source | Part 2: integrability so $E[N_0]$ is genuine (no Bochner junk value). |
| `{N : ℝ≥0 → Ω → ℝ}` | source | Parts 1 and 2: geometric Brownian motion process. |
| `(hN : ∀ t ω, N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω))` | source | Parts 1 and 2: formula (5.1.5). |
| `(t : ℝ≥0)` / `{T : ℝ≥0}` | source | Time $t$ (part 2) and horizon $T$ (part 3). |
| `(hind : IndepFun N₀ (B t) P)` | source | Part 2: independence of $N_0$ and $B_t$ (Remark after (5.1.6)). |
| `(hZ2 : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ∞)` | source | Part 3: $E\lvert Z\rvert^2 < \infty$ (Theorem 5.2.1), via `∫⁻`. |
| `{X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}` | source | Part 3: candidate solution of (5.1.3). |
| `(hX : IsSDESolution X (fun _ x ↦ r • x) (fun _ x i _ ↦ α * x i) Z B ℱ P T)` | source | Part 3: $X$ solves (5.1.3) on $[0, T]$ with $X_0 = Z$. |

### Fields of `IsFilteredPreBrownianReal` (part 1) and `IsFilteredPreBrownianMotion` (part 3)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianReal` / `toIsPreBrownianMotion` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Pre-Brownian motion started at $0$ under probability measure $P$. |
| `adapted : Adapted ℱ B` | source | $B_t$ is $\mathcal{F}_t$-measurable. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (B t - B s)) (ℱ s) P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Increments $B_t - B_s$ are independent of $\mathcal{F}_s$. |

### Fields of `IsSDESolution` (part 3, `docs/SPEC_CHANGES.md`, 19 Dec 2026)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `measurable : Measurable (Function.uncurry X)` | source | Joint measurability of $X$ (also ruling ST4). |
| `adapted : Adapted ℱ X` | source | Condition (5.2.4): $X$ is $\mathcal{F}_t$-adapted. |
| `ae_continuousOn : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)` | source | $t$-continuity on $[0, T]$. |
| `lintegral_sq_lt_top : ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞` | source | Condition (5.2.5): $E\int_0^T \lvert X_t\rvert^2\,dt < \infty$. |
| `measurable_drift : ∀ i, Measurable (Function.uncurry fun s ω ↦ b s (X s ω) i)` | ruled (docs/SPEC_CHANGES.md, 19 Dec 2026; docs/STOCHASTIC_PLAN.md, ST3) | Joint measurability of drift integrand $r X_s$. |
| `adapted_drift : ∀ i, Adapted ℱ fun s ω ↦ b s (X s ω) i` | ruled (docs/SPEC_CHANGES.md, 19 Dec 2026) | Adaptedness of drift integrand (prevents Bochner junk values). |
| `ae_lintegral_drift_lt_top : ∀ i, ∀ᵐ ω ∂P, ∫⁻ s, ‖b s (X s ω) i‖ₑ ∂(timeVolume 0 T) < ∞` | ruled (docs/SPEC_CHANGES.md, 19 Dec 2026) | Condition (4.1.5) for drift integrand on $[0, T]$. |
| `mem_itoClassW : ∀ i j, (fun s ω ↦ σ s (X s ω) i j) ∈ itoClassW ℱ P 0 T` | ruled (docs/SPEC_CHANGES.md, 19 Dec 2026) | Diffusion integrand lies in $\mathcal{W}(0, T)$ (Def. 3.3.2). |
| `ae_eq : ∀ t ≤ T, ∀ i, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ Z ω i + ∫ s, ... + ∑ j, itoIntegralW ...` | source | Equation (5.2.3) in integrated form, a.s. for each $t \le T$ and $i$. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
