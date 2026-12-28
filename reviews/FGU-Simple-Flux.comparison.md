# Fidelity Comparison: `FGU-Simple-Flux`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@ferreiraSolvingMeanFieldGames2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Remark 2.6 (`rmk:implied-a`), lines 495–502, and Lemma 2.9 (`lem:ADFGU`), line 566):

- **Parameters:**
  - Spatial dimension $d \in \mathbb{N}$.
  - Momentum gradient $D_p H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}^d$, spatial point $x \in \mathbb{T}^d$, momentum $p \in \mathbb{R}^d$, and density $m \in \mathbb{R}^+_0$.
- **Definition:**
  Under Assumption 2.3 (`onH.powergrowth`), the bound `eq:assH.DpH.upper.simple` forces $\lim_{m \to 0^+} m D_p H(x, p, m) = 0$, so the extended flux $J : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+_0 \to \mathbb{R}^d$ of (H3) (`a:mDpHat0`) is defined explicitly by
  $$J(x, p, m) = \begin{cases} m D_p H(x, p, m) & \text{if } m > 0, \\ 0 & \text{if } m = 0. \end{cases}$$

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (line 244). |
| `(DpH : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))` | `source` | Momentum gradient $D_p H(x, p, m)$ on the coordinate model. |
| `(x : Fin d → ℝ)` | `source` | Spatial point $x$. |
| `(p : Fin d → ℝ)` | `source` | Momentum vector $p \in \mathbb{R}^d$. |
| `(m : ℝ)` | `source` | Density value $m \in \mathbb{R}$. |

## 3. Five Separate Verdicts for the Definition

1. **Verdict on Body (`PASS`):** `simpleFlux DpH x p m := if 0 < m then m • DpH x p m else 0` matches the piecewise formula in Remark 2.6 (`rmk:implied-a`, lines 497–501) on $m \ge 0$.
2. **Verdict on Carrier/Type (`PASS`):** The definition takes `(DpH : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))`, `(x p : Fin d → ℝ)`, and `(m : ℝ)` and returns `Fin d → ℝ`, matching the signature required by `IsStrongSolutionTransport` and `IsStrongSolution`.
3. **Verdict on Representative Independence (`PASS`):** `simpleFlux` is a pointwise operation depending only on the values of `DpH` at $m > 0$. Because solutions satisfy $m \ge 0$ a.e. on `UnitCube d`, assigning `0` for $m \le 0$ agrees a.e. with the source's domain $m \in \mathbb{R}^+_0$.
4. **Verdict on Characterizing the Source Concept (`PASS`):** Under `HypothesisPowerGrowth`, $|m D_p H(x, p, m)| \le C m (|p|^{\alpha - 1} + m^{\beta - \beta/\alpha} + 1) \to 0$ as $m \to 0^+$ (since $1 + \beta - \beta/\alpha > 0$ for $\alpha > 1, \beta > 0$), so `simpleFlux DpH` is the unique continuous extension $J$ of $m D_p H(x, p, m)$ to $m = 0$ (Remark 2.6, `rmk:implied-a`).
5. **Verdict on Arbitrary Choice / Junk Values (`PASS`):** The definition uses only a decidable `if 0 < m then ... else 0` and scalar multiplication, involving no `Classical.choose` or limit junk values.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
