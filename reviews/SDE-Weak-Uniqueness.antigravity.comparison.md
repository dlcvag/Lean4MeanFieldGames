Verdict: PASS

## Source premises first

From Øksendal, *Stochastic Differential Equations* (6th ed., 6th corrected printing 2013, `MR2001996`), Section 5.3, Lemma 5.3.1 (printed pp. 74–75):

- Standing conditions of Theorem 5.2.1: $T > 0$, measurable $b : [0, T] \times \mathbb{R}^n \to \mathbb{R}^n$ and $\sigma : [0, T] \times \mathbb{R}^n \to \mathbb{R}^{n \times m}$ satisfying (5.2.1) and (5.2.2), and $E[\lvert Z\rvert^2] < \infty$.
- Two weak (or strong) solutions $((X_t, \tilde{B}_t), \mathcal{H}_t)$ and $((\hat{X}_t, \hat{B}_t), \hat{\mathcal{H}}_t)$ of (5.2.3), possibly on different probability spaces $(\Omega, \mathcal{F}, P)$ and $(\Omega', \mathcal{F}', P')$, with the same initial law.
- Conclusion: weak uniqueness — any two solutions have the same finite-dimensional distributions.

## Comparison of note and Lean against source

- **Note:** `vault/AnalysisBase/Stochastic/SDE-Weak-Uniqueness.md`
- **Challenge:** `Challenges/AnalysisBase/Stochastic/WeakUniqueness.lean` (`AnalysisBase.Stochastic.map_eq_map_of_isSDESolution`)
- **No junk values:** `IsSDESolution` includes all four integrand-regularity fields repaired on 19 Dec 2026 (`docs/SPEC_CHANGES.md`), so neither the drift integral nor `itoIntegralW` takes a fallback `0`. Both $Z$ and $Z'$ are $\mathcal{F}_0$- and $\mathcal{F}'_0$-measurable with equal law (`P.map Z = P'.map Z'`), which automatically transfers $E\lvert Z'\rvert^2 < \infty$ from `hZ2`. Finite-dimensional distributions are compared at all times `t i ≤ T` (matching the domain of `IsSDESolution`).
- **Note about `hZ`/`hZ'` pretty-printing:** In the generated `## Formal status` block Lean drops `[ℱ 0]` / `[ℱ' 0]`, whereas the challenge file explicitly requires `(hZ : Measurable[ℱ 0] Z)` and `(hZ' : Measurable[ℱ' 0] Z')`.
- **Witnesses and dependencies:** No existential witness; direct equality of pushforward measures.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω Ω' : Type*}` | typing | Sample space carriers for the two weak solutions. |
| `{mΩ : MeasurableSpace Ω}`, `{mΩ' : MeasurableSpace Ω'}` | source | Ambient $\sigma$-algebras on $\Omega$ and $\Omega'$. |
| `{n m : ℕ}` | source | State dimension $n$ and Brownian dimension $m$. |
| `{T : ℝ≥0}` | source | Horizon $T \ge 0$ (includes $T = 0$). |
| `{b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}` | source | Drift coefficient $b(t, x)$. |
| `{σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}` | source | Diffusion coefficient $\sigma(t, x)$. |
| `(hb : Measurable (Function.uncurry b))`, `(hσ : Measurable (Function.uncurry σ))` | source | Measurability of $b$ and $\sigma$ (Theorem 5.2.1). |
| `{C D : ℝ}`, `(hC : ...)`, `(hD : ...)` | source | Linear growth (5.2.1) and Lipschitz (5.2.2) conditions for $t \le T$. |
| `{B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}`, `{ℱ : Filtration ℝ≥0 mΩ}`, `{P : Measure Ω}` | source | First Brownian motion, filtration, and probability measure. |
| `(hB : IsFilteredPreBrownianMotion B ℱ P)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | First $m$-dimensional filtered pre-Brownian motion started at $0$. |
| `(hBm : Measurable (Function.uncurry B))`, `(hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)` | standing | Joint measurability and a.s. continuous paths of $B$ (Øksendal's p. 15 convention). |
| `{Z : Ω → EuclideanSpace ℝ (Fin n)}`, `(hZ : Measurable[ℱ 0] Z)`, `(hZ2 : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ∞)` | source | First initial value, $\mathcal{F}_0$-measurable with $E\lvert Z\rvert^2 < \infty$. |
| `{X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}`, `(hX : IsSDESolution X b σ Z B ℱ P T)` | source | First weak solution of (5.2.3) on $[0, T]$. |
| `{B' : ...}`, `{ℱ' : ...}`, `{P' : ...}`, `(hB' : IsFilteredPreBrownianMotion B' ℱ' P')`, `(hBm' : ...)`, `(hBc' : ...)` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Second $m$-dimensional filtered pre-Brownian motion, with standing p. 15 joint measurability and path continuity. |
| `{Z' : Ω' → EuclideanSpace ℝ (Fin n)}`, `(hZ' : Measurable[ℱ' 0] Z')`, `(hZZ' : P.map Z = P'.map Z')` | source | Second initial value, $\mathcal{F}'_0$-measurable with the same law as $Z$ ($E\lvert Z'\rvert^2 < \infty$ follows from `hZZ'`). |
| `{X' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}`, `(hX' : IsSDESolution X' b σ Z' B' ℱ' P' T)` | source | Second weak solution of (5.2.3) on $[0, T]$. |
| `{k : ℕ}`, `(t : Fin k → ℝ≥0)`, `(ht : ∀ i, t i ≤ T)` | source | Finite collection of times $t_1, \dots, t_k \in [0, T]$ for finite-dimensional distributions. |

### Fields of `IsFilteredPreBrownianMotion` and `IsSDESolution` (both spaces)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `toIsPreBrownianMotion : IsPreBrownianMotion _ 0 _` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Independent real pre-Brownian coordinates started at $0$ under probability measure. |
| `adapted : Adapted _ _` | source | Brownian motion is adapted to its filtration. |
| `indep_sub : ∀ s t, s ≤ t → Indep (comap (_ t - _ s)) (_ s) _` | ruled (docs/SPEC_CHANGES.md, 18 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Vector increments independent of past filtration. |
| `IsSDESolution.measurable`, `adapted`, `ae_continuousOn`, `lintegral_sq_lt_top` | source | Joint measurability, (5.2.4), $t$-continuity on $[0, T]$, and (5.2.5). |
| `IsSDESolution.measurable_drift`, `adapted_drift`, `ae_lintegral_drift_lt_top`, `mem_itoClassW` | ruled (docs/SPEC_CHANGES.md, 19 Dec 2026; docs/STOCHASTIC_PLAN.md, ST3) | Itô-process integrand conditions on $[0, T]$ (prevent Bochner and `itoIntegralW` junk values). |
| `IsSDESolution.ae_eq` | source | Equation (5.2.3) in integrated form, a.s. for each $t \le T$ and $i$. |

## Mechanical warnings

None reported by `mfg.py coherence` for this note.
