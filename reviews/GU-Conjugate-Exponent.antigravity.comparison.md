# Independent comparison for `GU-Conjugate-Exponent`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026) (`main.tex`, line 618), for the density integrability exponent $\beta > 1$ of Assumption~\ref{onH.powergrowth}, the Hölder conjugate exponent is defined as $\beta' := \beta / (\beta - 1)$.

## Five definition checks

1. **Body:** `def betaConj (β : ℝ) : ℝ := β / (β - 1)`. Exact formula from `main.tex`, line 618.
2. **Carrier and type:** Total function `ℝ → ℝ`. For $\beta > 1$, $\beta' \in (1, \infty)$ satisfies $\beta^{-1} + (\beta')^{-1} = 1$.
3. **Well-definedness independent of representatives:** Algebraic formula on `ℝ`; no representative ambiguity.
4. **Characterization vs. mere consistency:** Exact definition of $\beta'$.
5. **Arbitrary choice and junk values:** Totalized on `ℝ`, so `betaConj 1 = 0` by Lean's division-by-zero convention. Both Statement and Fidelity explicitly document this and note that every theorem supplies `1 < β` via `HypothesisPowerGrowth`. No `Classical.choose` is used.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(β : ℝ)` | source | Density growth exponent $\beta$ ($\beta > 1$ in the theorems) whose Hölder conjugate $\beta' = \beta/(\beta - 1)$ is formed. |

## Note vs. Lean check

The note accurately describes `TimeDependentMFGChallenge.Hamiltonian.betaConj`, including the formula and the totalization at $\beta = 1$. No discrepancies found.
