# Independent comparison for `FGU-Exponents`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Ferreira, Gomes, and Üçer (2025) (`eq:gamma`), for the growth exponents $\alpha > 1$ and $\beta > 0$, the paper defines
$$\bar\beta = \beta + 1, \qquad \bar\gamma = \frac{\alpha(\beta + 1)}{\beta}, \qquad \bar\beta' = \frac{\beta + 1}{\beta},$$
where all three exceed $1$ and $\bar\beta'$ is the Hölder conjugate exponent of $\bar\beta$.

## Five definition checks

1. **Body:**
   - `betaBar (β : ℝ) : ℝ := β + 1`
   - `gammaBar (α β : ℝ) : ℝ := α * (β + 1) / β`
   - `betaBar' (β : ℝ) : ℝ := (β + 1) / β`
   All three formulas match `eq:gamma` verbatim.
2. **Carrier and type:** Total functions on `ℝ` returning `ℝ`. For $\alpha > 1$ and $\beta > 0$, all three lie in $(1, \infty)$ and $\bar\beta'$ is the conjugate exponent of $\bar\beta$.
3. **Well-definedness independent of representatives:** Algebraic formulas on `ℝ`; no representative ambiguity.
4. **Characterization vs. mere consistency:** Exact definition of $\bar\beta$, $\bar\gamma$, and $\bar\beta'$ on the paper's range $\alpha > 1$, $\beta > 0$.
5. **Arbitrary choice and junk values:** Totalization on `ℝ` gives `gammaBar α 0 = 0` and `betaBar' 0 = 0` by Lean's division-by-zero convention. The updated Statement and Fidelity sections explicitly explain this total extension and note that every theorem supplies $\alpha > 1$ and $\beta > 0$. No `Classical.choose` is used.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(β : ℝ)` in `betaBar` | source | Density growth exponent $\beta$ ($\beta > 0$ in the paper). |
| `(α : ℝ)` in `gammaBar` | source | Momentum growth exponent $\alpha$ ($\alpha > 1$ in the paper). |
| `(β : ℝ)` in `gammaBar` | source | Density growth exponent $\beta$ ($\beta > 0$ in the paper). |
| `(β : ℝ)` in `betaBar'` | source | Density growth exponent $\beta$ determining the conjugate $\bar\beta' = (\beta + 1)/\beta$. |

## Note vs. Lean check

The updated note accurately describes `betaBar`, `gammaBar`, and `betaBar'`, their formulas, and the totalization outside $\alpha > 1$, $\beta > 0$. No discrepancies found.
