# Independent comparison for `FGU-Solution-Regularity`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Ferreira, Gomes, and Üçer (2025), for $\alpha > 1$ and $\beta > 0$ with $\bar\beta = \beta + 1$ and $\bar\gamma = \alpha(\beta + 1)/\beta$, the regularity of a solution $(m, u)$ is $(m, u) \in L^{\bar\beta}(\mathbb{T}^d) \times W^{1, \bar\gamma}(\mathbb{T}^d)$ with $m \ge 0$ a.e.

## Five definition checks

1. **Body:** `structure SolutionRegularity (α β : ℝ) (m u : Field d) (Du : Gradient d) : Prop` has three fields: `density_memLp : MemLpPer (ENNReal.ofReal (betaBar β)) m`, `density_nonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x`, and `sobolev_gradient : HasSobolevGradient (ENNReal.ofReal (gammaBar α β)) u Du`. For $\alpha > 1$ and $\beta > 0$, both exponents exceed $1$, so this matches $(m, u) \in L^{\bar\beta}(\mathbb{T}^d) \times W^{1, \bar\gamma}(\mathbb{T}^d)$ with $m \ge 0$ a.e. verbatim.
2. **Carrier and type:** A `Prop`-valued structure parameterized by `{d : ℕ}`, `(α β : ℝ)`, `(m u : Field d)`, and `(Du : Gradient d)`.
3. **Well-definedness independent of representatives:** `MemLpPer`, `∀ᵐ`, and `HasSobolevGradient` all depend only on `cubeMeasure d`-a.e. equivalence classes of `m`, `u`, and `Du`.
4. **Characterization vs. mere consistency:** Exact characterization of $(m, u) \in L^{\bar\beta}(\mathbb{T}^d) \times W^{1, \bar\gamma}(\mathbb{T}^d)$ with $m \ge 0$ a.e. and weak gradient $Du$ when $\alpha > 1$ and $\beta > 0$.
5. **Arbitrary choice and junk values:** No `Classical.choose` is used. Outside $\alpha > 1$ and $\beta > 0$, `betaBar β` and `gammaBar α β` can fall below $1$ (or to $0$ by division by zero), where `HasSobolevGradient` is no longer a Sobolev condition; the updated Statement and Fidelity sections explicitly document this and note that every theorem supplies $\alpha > 1$ and $\beta > 0$.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(α β : ℝ)` | source | Growth exponents $\alpha, \beta$ ($\alpha > 1, \beta > 0$ in the theorems) determining $\bar\beta$ and $\bar\gamma$. |
| `(m u : Field d)` | source | Candidate density $m$ and value function $u$. |
| `(Du : Gradient d)` | typing | Explicit weak gradient witness $Du$ for $u \in W^{1, \bar\gamma}(\mathbb{T}^d)$. |
| `density_memLp : MemLpPer (ENNReal.ofReal (betaBar β)) m` | source | $m \in L^{\bar\beta}(\mathbb{T}^d)$. |
| `density_nonneg : ∀ᵐ x ∂cubeMeasure d, 0 ≤ m x` | source | $m \ge 0$ a.e. on $\mathbb{T}^d$. |
| `sobolev_gradient : HasSobolevGradient (ENNReal.ofReal (gammaBar α β)) u Du` | source | $u \in W^{1, \bar\gamma}(\mathbb{T}^d)$ with weak gradient $Du$. |

## Note vs. Lean check

The updated note accurately describes `SolutionRegularity` and `SolutionRegularity.mk`, all three fields, and the totalization outside $\alpha > 1, \beta > 0$. No discrepancies found.
