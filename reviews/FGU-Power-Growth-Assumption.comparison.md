# Fidelity Comparison: `FGU-Power-Growth-Assumption`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@ferreiraSolvingMeanFieldGames2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Assumption 2.3 (`onH.powergrowth`), lines 457–466, referencing (H1) `a:regularityH` at lines 380–381):

- **Setting and Parameters:**
  - Spatial dimension $d \in \mathbb{N}$ and torus $\mathbb{T}^d$.
  - Hamiltonian $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ and momentum gradient $D_p H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}^d$.
  - Constants $C > 0$, $\alpha > 1$, and $\beta > 0$.
- **Conditions:**
  1. $H$ satisfies (H1) (`a:regularityH`).
  2. For a.e. $x \in \mathbb{T}^d$ and all $(p, m) \in \mathbb{R}^d \times \mathbb{R}^+$:
     - `eq:assH.upper.simple` (line 461): $H(x, 0, m) \le -\frac{1}{C} m^\beta + C$.
     - `eq:assH.DpH.upper.simple` (line 463): $|D_p H(x, p, m)| \le C(|p|^{\alpha - 1} + m^{\beta - \beta/\alpha} + 1)$.
     - `eq:assH.lower.simple` (line 464): $H(x, p, m) \ge \frac{1}{C}|p|^\alpha - C(m^\beta + 1)$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (line 244). |
| `(H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)` | `source` | Hamiltonian $H(x, p, m)$ on the coordinate model. |
| `(DpH : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))` | `source` | Momentum gradient $D_p H(x, p, m)$. |
| `(C : ℝ)` | `source` | Growth constant $C > 0$ (Assumption `onH.powergrowth`, line 459). |
| `(α : ℝ)` | `source` | Momentum growth exponent $\alpha > 1$ (line 459). |
| `(β : ℝ)` | `source` | Density growth exponent $\beta > 0$ (line 459). |
| `toRegularityH : RegularityH H DpH` | `source` | Standing regularity condition (H1) (`a:regularityH`, line 459). |
| `periodic_H : ∀ p m, 0 < m → IsPeriodic (fun x => H x p m)` | `source` | Periodicity in $x$ representing a function on $\mathbb{T}^d$. |
| `measurable_H : Measurable (fun xpm : (Fin d → ℝ) × (Fin d → ℝ) × {m : ℝ // 0 < m} => H xpm.1 xpm.2.1 xpm.2.2)` | `ruled` | Joint Borel measurability on $\mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R}^+$, per author decision recorded in `docs/SPEC_CHANGES.md` ("2 November 2026: `lean/Papers/FerreiraGomesUcer2025/Spec/Hamiltonian.lean`"). |
| `continuous_H_pm : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ContinuousOn (fun pm : (Fin d → ℝ) × ℝ => H x pm.1 pm.2) {pm : 0 < pm.2}` | `source` | Continuity of $(p, m) \mapsto H(x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$ (`a:regularityH`, line 381). |
| `hasFDerivAt_H_p : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ∀ p m, 0 < m → HasFDerivAt (fun q => H x q m) (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (DpH x p m))) p` | `source` | Identification of `DpH` as the partial derivative $D_p H(x, p, m)$ for $m > 0$ and a.e. $x$ (lines 367 and 381). |
| `continuous_DpH_pm : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ContinuousOn (fun pm : (Fin d → ℝ) × ℝ => DpH x pm.1 pm.2) {pm : 0 < pm.2}` | `source` | Continuity of $(p, m) \mapsto D_p H(x, p, m)$ on $\mathbb{R}^d \times \mathbb{R}^+$ for a.e. $x$ (`a:regularityH`, line 381). |
| `hC : 0 < C` | `source` | Positivity $C > 0$ (line 459). |
| `hα : 1 < α` | `source` | Superlinear momentum growth $\alpha > 1$ (line 459). |
| `hβ : 0 < β` | `source` | Positive density growth exponent $\beta > 0$ (line 459). |
| `upper : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ∀ m, 0 < m → H x 0 m ≤ -(m ^ β) / C + C` | `source` | Zero-momentum upper bound `eq:assH.upper.simple` (line 461). |
| `DpH_upper : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ∀ p m, 0 < m → ‖DpH x p m‖ ≤ C * (‖p‖ ^ (α - 1) + m ^ (β - β / α) + 1)` | `source` | Momentum-gradient growth bound `eq:assH.DpH.upper.simple` (line 463). |
| `lower : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ∀ p m, 0 < m → ‖p‖ ^ α / C - C * (m ^ β + 1) ≤ H x p m` | `source` | Coercivity lower bound `eq:assH.lower.simple` (line 464). |

## 3. Five Separate Verdicts for the Definition

1. **Verdict on Body (`PASS`):** `HypothesisPowerGrowth` extends `RegularityH H DpH` and adds the parameter positivity conditions (`hC`, `hα`, `hβ`) and the three almost-everywhere growth bounds `eq:assH.upper.simple`, `eq:assH.DpH.upper.simple`, and `eq:assH.lower.simple` on $(p, m) \in \mathbb{R}^d \times (0, \infty)$.
2. **Verdict on Carrier/Type (`PASS`):** `HypothesisPowerGrowth` is a `Prop`-valued structure on `(H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)`, `(DpH : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))`, and `(C α β : ℝ)`. Using the coordinate space `Fin d → ℝ` (with sup norm `‖·‖`) and fundamental domain `UnitCube d` is documented in `docs/SPEC_CHANGES.md` and `paper_registry/FerreiraGomesUcer2025.toml` (`FGU-CUBE-MODEL`, `FGU-SUP-NORM`).
3. **Verdict on Representative Independence (`PASS`):** Every spatial growth bound is quantified with `∀ᵐ x ∂(volume.restrict (UnitCube d))`, matching "for a.e. $x \in \mathbb{T}^d$", and every density condition restricts to `0 < m`, so values of $H$ and $D_p H$ at $m \le 0$ are unconstrained.
4. **Verdict on Characterizing the Source Concept (`PASS`):** The definition characterizes Assumption 2.3 (`onH.powergrowth`) of `@ferreiraSolvingMeanFieldGames2025`, up to the equivalence of the sup norm and Euclidean norm on $\mathbb{R}^d$ (which only rescales $C$ since $\alpha - 1 > 0$) and the Borel-measurability reading in (H1).
5. **Verdict on Arbitrary Choice / Junk Values (`PASS`):** Passing `DpH` explicitly and constraining it via `HasFDerivAt` avoids `fderiv` junk values. All real powers and divisions in `upper`, `DpH_upper`, and `lower` have positive bases (`m > 0`, `‖p‖ ≥ 0` with positive exponent $\alpha - 1 > 0$ and $\alpha > 1$) and positive denominators (`C > 0`, `α > 1`).

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
