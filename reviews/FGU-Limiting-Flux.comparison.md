# Fidelity Comparison: `FGU-Limiting-Flux`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@ferreiraSolvingMeanFieldGames2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Assumption (H3) (`a:mDpHat0`), lines 398–414):

- **Parameters:**
  - Spatial dimension $d \in \mathbb{N}$ and torus $\mathbb{T}^d$.
  - Momentum gradient $D_p H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}^d$ and extended flux map $J : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+_0 \to \mathbb{R}^d$.
- **Conditions:**
  1. For $m > 0$, $J(x, p, m) = m D_p H(x, p, m)$ (line 408).
  2. For a.e. $x \in \mathbb{T}^d$ and all $p \in \mathbb{R}^d$, $\lim_{m \to 0^+} m D_p H(x, p, m) = J(x, p, 0)$ exists in $\mathbb{R}^d$ (lines 399–409).
  3. For a.e. $x \in \mathbb{T}^d$, the map $(p, m) \mapsto J(x, p, m)$ is continuous on $\mathbb{R}^d \times \mathbb{R}^+_0$ (line 413).

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (line 244). |
| `(DpH : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))` | `source` | Momentum gradient $D_p H(x, p, m)$ on the coordinate model. |
| `(J : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))` | `source` | Limiting flux $J(x, p, m)$ from (H3) (`a:mDpHat0`, lines 403–413). |
| `J_of_pos : ∀ x p m, 0 < m → J x p m = m • DpH x p m` | `source` | Identification $J(x, p, m) = m D_p H(x, p, m)$ for $m > 0$ (line 408). |
| `tendsto_at_zero : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ∀ p : Fin d → ℝ, Tendsto (fun m : ℝ => m • DpH x p m) (𝓝[>] (0 : ℝ)) (𝓝 (J x p 0))` | `source` | Existence of the right limit $J(x, p, 0) = \lim_{m \to 0^+} m D_p H(x, p, m)$ for a.e. $x$ and all $p$ (lines 399–409). |
| `continuous_J : ∀ᵐ x ∂(volume.restrict (UnitCube d)), ContinuousOn (fun pm : (Fin d → ℝ) × ℝ => J x pm.1 pm.2) {pm : 0 ≤ pm.2}` | `source` | Continuity of $(p, m) \mapsto J(x, p, m)$ on $\mathbb{R}^d \times [0, \infty)$ for a.e. $x$ (line 413). |

## 3. Five Separate Verdicts for the Definition

1. **Verdict on Body (`PASS`):** The three fields of `LimitingFlux` (`J_of_pos`, `tendsto_at_zero`, and `continuous_J`) match the three clauses of (H3) (`a:mDpHat0`, lines 398–414) in `@ferreiraSolvingMeanFieldGames2025`.
2. **Verdict on Carrier/Type (`PASS`):** `LimitingFlux` is a `Prop`-valued relational structure on `(DpH J : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))`. Rather than defining `J` via `limUnder` (which would introduce junk values where the limit does not exist), taking `J` as an explicit argument and constraining it via `J_of_pos` and `tendsto_at_zero` pins down `J(x, p, m)` uniquely for $m \ge 0$ and a.e. $x \in \mathrm{UnitCube}\,d$.
3. **Verdict on Representative Independence (`PASS`):** Both `tendsto_at_zero` and `continuous_J` are quantified with `∀ᵐ x ∂(volume.restrict (UnitCube d))`, matching "for a.e. $x \in \mathbb{T}^d$", and `J` is constrained only on $m \ge 0$, so values of `J` and `DpH` at $m < 0$ (or `DpH` at $m = 0$) are unconstrained and irrelevant.
4. **Verdict on Characterizing the Source Concept (`PASS`):** Since `Fin d → ℝ` is Hausdorff (`T2Space`) and `𝓝[>] (0 : ℝ)` is `NeBot`, the limit `J x p 0` in `tendsto_at_zero` is unique for a.e. $x$ and all $p$, and `J_of_pos` fixes `J x p m = m • DpH x p m` for $m > 0$. Thus the existence of $J$ satisfying `LimitingFlux DpH J` is equivalent to (H3) (`a:mDpHat0`).
5. **Verdict on Arbitrary Choice / Junk Values (`PASS`):** Expressing the limit at $m \to 0^+$ via `Filter.Tendsto` rather than `limUnder` or `Classical.choose` avoids all arbitrary choice and junk values.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
