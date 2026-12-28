# Fidelity Comparison: `FGU-Congestion-Growth-Assumption`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@ferreiraSolvingMeanFieldGames2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Assumption 2.4 (`onH.congestiongrowth`), lines 468–475, referencing (H1) `a:regularityH` at lines 380–381 and (H3) `a:mDpHat0` at lines 398–413):

- **Setting and Parameters:**
  - Spatial dimension $d \in \mathbb{N}$ and torus $\mathbb{T}^d$.
  - Hamiltonian $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$, momentum gradient $D_p H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}^d$, and limiting flux $J : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+_0 \to \mathbb{R}^d$.
  - Constants $C > 0$, $\alpha > 1$, $\beta > 0$, and congestion exponent $\tau \in [0, 1]$.
- **Conditions:**
  1. $H$ satisfies (H1) (`a:regularityH`) and (H3) (`a:mDpHat0`, with limiting flux $J$).
  2. For a.e. $x \in \mathbb{T}^d$ and all $(p, m) \in \mathbb{R}^d \times \mathbb{R}^+$:
     - `eq:assH.upper.congestion` (line 471): $H(x, 0, m) \le -\frac{1}{C} m^\beta + C$.
     - `eq:assH.DpH.upper.congestion` (line 472): $|D_p H(x, p, m)| \le C\left(\frac{1}{m} + \frac{1}{m^\tau}\right)|p|^{\alpha(1 + \tau/\beta) - 1} + C\left(m^{\beta - \beta/\alpha} + \frac{1}{m}\right)$.
     - `eq:assH.lower.congestion` (line 473): $H(x, p, m) \ge \frac{1}{C}\left(\frac{1}{m^\tau + 1}\right)|p|^{\alpha(1 + \tau/\beta)} - C(m^\beta + 1)$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (line 244). |
| `(H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)` | `source` | Hamiltonian $H(x, p, m)$ represented on the coordinate model of $\mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}$. |
| `(DpH : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))` | `source` | Explicit momentum gradient $D_p H(x, p, m)$. |
| `(J : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))` | `source` | Limiting flux $J(x, p, m)$ from (H3) (`a:mDpHat0`, lines 403–413). |
| `(C : ℝ)` | `source` | Growth constant $C > 0$ (Assumption `onH.congestiongrowth`, line 469). |
| `(α : ℝ)` | `source` | Momentum growth exponent $\alpha > 1$ (line 469). |
| `(β : ℝ)` | `source` | Density growth exponent $\beta > 0$ (line 469). |
| `(τ : ℝ)` | `source` | Congestion exponent $\tau \in [0, 1]$ (line 469). |
| `toRegularityH : RegularityH H DpH` | `source` | Standing regularity assumption (H1) (`a:regularityH`, line 469). |
| `periodic_H : ∀ p m, 0 < m → IsPeriodic (fun x => H x p m)` | `source` | Periodicity in $x$ representing a function on $\mathbb{T}^d$. |
| `measurable_H : Measurable (fun xpm : (Fin d → ℝ) × (Fin d → ℝ) × {m : ℝ // 0 < m} => H xpm.1 xpm.2.1 xpm.2.2)` | `ruled` | Joint Borel measurability on $\mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R}^+$, per author decision recorded in `docs/SPEC_CHANGES.md` ("2 November 2026: `lean/Papers/FerreiraGomesUcer2025/Spec/Hamiltonian.lean`"). |
| `continuous_H_pm : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ContinuousOn (fun pm : (Fin d → ℝ) × ℝ => H x pm.1 pm.2) {pm : 0 < pm.2}` | `source` | Continuity of $(p, m) \mapsto H(x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$ (`a:regularityH`, line 381). |
| `hasFDerivAt_H_p : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ∀ p m, 0 < m → HasFDerivAt (fun q => H x q m) (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (DpH x p m))) p` | `source` | Identification of `DpH` as the partial derivative $D_p H(x, p, m)$ for $m > 0$ and a.e. $x$ (lines 367 and 381). |
| `continuous_DpH_pm : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ContinuousOn (fun pm : (Fin d → ℝ) × ℝ => DpH x pm.1 pm.2) {pm : 0 < pm.2}` | `source` | Continuity of $(p, m) \mapsto D_p H(x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$ (`a:regularityH`, line 381). |
| `hC : 0 < C` | `source` | Positivity $C > 0$ (line 469). |
| `hα : 1 < α` | `source` | Superlinear momentum growth $\alpha > 1$ (line 469). |
| `hβ : 0 < β` | `source` | Positive density growth exponent $\beta > 0$ (line 469). |
| `hτ : τ ∈ Set.Icc (0 : ℝ) 1` | `source` | Congestion exponent range $\tau \in [0, 1]$ (line 469). |
| `limitingFlux : LimitingFlux DpH J` | `source` | Assumption (H3) (`a:mDpHat0`, line 469). |
| `limitingFlux.J_of_pos : ∀ x p m, 0 < m → J x p m = m • DpH x p m` | `source` | Identification $J(x, p, m) = m D_p H(x, p, m)$ for $m > 0$ (line 408). |
| `limitingFlux.tendsto_at_zero : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ∀ p, Tendsto (fun m => m • DpH x p m) (𝓝[>] 0) (𝓝 (J x p 0))` | `source` | Existence of the limit $J(x, p, 0) = \lim_{m \to 0^+} m D_p H(x, p, m)$ for a.e. $x$ and all $p$ (lines 399–409). |
| `limitingFlux.continuous_J : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ContinuousOn (fun pm : (Fin d → ℝ) × ℝ => J x pm.1 pm.2) {pm : 0 ≤ pm.2}` | `source` | Continuity of $(p, m) \mapsto J(x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+_0$ for a.e. $x$ (line 413). |
| `upper : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ∀ m, 0 < m → H x 0 m ≤ -(m ^ β) / C + C` | `source` | Zero-momentum upper bound `eq:assH.upper.congestion` (line 471). |
| `DpH_upper : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ∀ p m, 0 < m → ‖DpH x p m‖ ≤ C * (1 / m + 1 / m ^ τ) * ‖p‖ ^ (α * (1 + τ / β) - 1) + C * (m ^ (β - β / α) + 1 / m)` | `source` | Momentum-gradient congestion growth bound `eq:assH.DpH.upper.congestion` (line 472). |
| `lower : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ∀ p m, 0 < m → (1 / C) * (1 / (m ^ τ + 1)) * ‖p‖ ^ (α * (1 + τ / β)) - C * (m ^ β + 1) ≤ H x p m` | `source` | Coercivity lower bound `eq:assH.lower.congestion` (line 473). |

## 3. Five Separate Verdicts for the Definition

1. **Verdict on Body (`PASS`):** The structure fields of `HypothesisCongestionGrowth` faithfully encode (H1), (H3), the parameter constraints $C > 0$, $\alpha > 1$, $\beta > 0$, $\tau \in [0, 1]$, and the three almost-everywhere inequalities `eq:assH.upper.congestion`, `eq:assH.DpH.upper.congestion`, and `eq:assH.lower.congestion` on $(p, m) \in \mathbb{R}^d \times (0, \infty)$.
2. **Verdict on Carrier/Type (`PASS`):** `HypothesisCongestionGrowth` is a `Prop`-valued structure taking `(H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)`, `(DpH J : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))`, and `(C α β τ : ℝ)`. Using the coordinate space `Fin d → ℝ` (with sup norm `‖·‖`) and fundamental domain `UnitCube d` is documented in `docs/SPEC_CHANGES.md` and `paper_registry/FerreiraGomesUcer2025.toml` (`FGU-CUBE-MODEL`, `FGU-SUP-NORM`).
3. **Verdict on Representative Independence (`PASS`):** Every spatial condition (except `periodic_H` and `measurable_H`) is quantified with `∀ᵐ x ∂(volume.restrict (UnitCube d))`, matching the source's "for a.e. $x \in \mathbb{T}^d$", and every density condition restricts to `0 < m` (or `0 ≤ m` for `J`), so values at $m \le 0$ for `H` and `DpH` (and $m < 0$ for `J`) are unconstrained.
4. **Verdict on Characterizing the Source Concept (`PASS`):** The definition characterizes Assumption 2.4 (`onH.congestiongrowth`) of `@ferreiraSolvingMeanFieldGames2025`, up to the equivalence of the sup norm and Euclidean norm on $\mathbb{R}^d$ (which only rescales $C$ since $\alpha(1 + \tau/\beta) - 1 > 0$) and the Borel-measurability reading in (H1).
5. **Verdict on Arbitrary Choice / Junk Values (`PASS`):** Passing `DpH` and `J` explicitly and constraining them via `HasFDerivAt` and `Tendsto` avoids `fderiv` and `limUnder` junk values. All real powers and divisions in `upper`, `DpH_upper`, and `lower` have positive bases (`m > 0`, `‖p‖ ≥ 0` with positive exponent $\alpha(1+\tau/\beta) - 1 > 0$) and positive denominators (`C > 0`, `m > 0`, `m ^ τ > 0`, `m ^ τ + 1 > 0`).

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
