# Fidelity Comparison: `FGU-Exponents`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@ferreiraSolvingMeanFieldGames2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, display `eq:gamma`, lines 488–493):

- **Parameters:**
  - Growth exponents $\alpha > 1$ and $\beta > 0$ from Assumptions `onH.powergrowth`, `onH.congestiongrowth`, and `onH.weakgrowth`.
- **Definitions:**
  - Density integrability exponent: $\bar{\beta} = \beta + 1$.
  - Value/gradient Sobolev exponent: $\bar{\gamma} = \alpha \frac{\beta + 1}{\beta}$.
  - Dual/potential integrability exponent (Hölder conjugate of $\bar{\beta} = \beta + 1$): $\bar{\beta}' = \frac{\bar{\beta}}{\bar{\beta} - 1} = \frac{\beta + 1}{\beta}$ (so that $\bar{\gamma} = \alpha \bar{\beta}'$).

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `(α : ℝ)` | `source` | Momentum growth exponent $\alpha$ (`gammaBar`, line 491). |
| `(β : ℝ)` | `source` | Density growth exponent $\beta$ (`betaBar`, `gammaBar`, `betaBar'`, lines 490–493). |

## 3. Five Separate Verdicts for the Definition

1. **Verdict on Body (`PASS`):**
   - `betaBar (β : ℝ) : ℝ := β + 1` matches $\bar{\beta} = \beta + 1$ (`eq:gamma`, line 490).
   - `gammaBar (α β : ℝ) : ℝ := α * (β + 1) / β` matches $\bar{\gamma} = \alpha \frac{\beta + 1}{\beta}$ (`eq:gamma`, line 491).
   - `betaBar' (β : ℝ) : ℝ := (β + 1) / β` matches the Hölder conjugate $\bar{\beta}' = \frac{\beta + 1}{\beta}$ of $\bar{\beta} = \beta + 1$ for $\beta > 0$ (line 493).
2. **Verdict on Carrier/Type (`PASS`):** All three definitions take real parameters `α, β : ℝ` and return `ℝ`, which is then cast via `ENNReal.ofReal` in the $L^p$ hypotheses and conclusions of the main theorems.
3. **Verdict on Representative Independence (`PASS`):** The definitions are algebraic functions of real numbers `α, β : ℝ` and do not depend on equivalence-class representatives.
4. **Verdict on Characterizing the Source Concept (`PASS`):** For all $\alpha > 1$ and $\beta > 0$ (the domain of all three growth assumptions), `betaBar β`, `gammaBar α β`, and `betaBar' β` equal the exact exponents $\bar{\beta}, \bar{\gamma}, \bar{\beta}'$ of `eq:gamma`.
5. **Verdict on Arbitrary Choice / Junk Values (`PASS`):** Division by $\beta$ in `gammaBar` and `betaBar'` would evaluate to `0` at $\beta = 0$, but every theorem and assumption that invokes `gammaBar` or `betaBar'` includes the hypothesis `hβ : 0 < β` (inside `HypothesisPowerGrowth`, `HypothesisCongestionGrowth`, or `HypothesisWeakGrowth`), so division by zero never occurs in any theorem statement.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
