# Independent comparison for `GU-Regular-MFG-Pair`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Definition 1.7 and Corollary 1.9 (`main.tex`, lines 379–400 and 431–434), a regular MFG solution pair $(m, u)$ is an MFG-solution to Problem 1 in the sense of Definition 1.1 (`def.strong.sol`) that additionally satisfies all five integrability bounds of Theorem 1.5: $m \in L^\beta(Q; \mathbb{R}_0^+)$, $Du \in L^\alpha(Q; \mathbb{R}^d)$, $(u_t)^- \in L^{\beta'}(Q)$, uniform-in-shift $\int_s^T \int_{\mathbb{T}^d} m(t - s, x - y)|Du(t, x)|^\alpha\,dx\,dt < \infty$, and $(-u_t + H(t, x, Du, 0))^+ \in L^{\beta'}(Q)$.

## Five definition checks

1. **Body:** `def IsRegularMFGPair T H DpH m₀ uT α β m u : Prop := ∃ Du ν u0 uEnd, IsMFGSolution T H DpH m₀ uT m u Du ν u0 uEnd ∧ SolutionRegularity T α β m Du ν ∧ HJUpperIntegrability T β H Du ν`. Exact conjunction of Definition 1.1 and all five integrability bounds of Theorem 1.5, existentially quantifying the BV derivative/trace witnesses `Du, ν, u0, uEnd`.
2. **Carrier and type:** A `Prop` predicate parameterized by `{d : ℕ}`, `(T : ℝ)`, `H DpH m₀ uT`, `(α β : ℝ)`, and `(m u : STField d)`.
3. **Well-definedness independent of representatives:** `IsMFGSolution`, `SolutionRegularity`, and `HJUpperIntegrability` all depend only on `cylMeasure T d`-a.e. equivalence classes of `m` and `u`. For $T > 0$, `IsBVCylinder` (inside `IsMFGSolution`) uniquely determines `Du, ν, u0, uEnd` up to null sets from `u`, so the existential quantification is canonical.
4. **Characterization vs. mere consistency:** Exact characterization of a regular MFG-solution pair in the sense of Definition 1.7 and Corollary 1.9 (subject to the recorded 26 November 2026 ruling on `IsMFGSolution`).
5. **Arbitrary choice and junk values:** No `Classical.choose` is used. Outside `ProblemSetting` and `1 < α, 1 < β`, the exponent conventions of `SolutionRegularity` and `HJUpperIntegrability` apply; Statement explicitly documents this and notes that every theorem supplies `ProblemSetting` and `HypothesisPowerGrowth`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of $Q = (0, T) \times \mathbb{T}^d$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `(DpH : SpaceTime d → Point d → ℝ → Point d)` | source | Momentum derivative $D_p H(t, x, p, m)$. |
| `(m₀ uT : Field d)` | source | Initial density $m_0$ and terminal cost $u_T$. |
| `(α β : ℝ)` | source | Power-growth exponents $\alpha, \beta$ ($\alpha, \beta > 1$ in the theorems). |
| `(m u : STField d)` | source | Candidate regular MFG-solution density $m$ and value function $u$. |

## Note vs. Lean check

The note accurately describes `TimeDependentMFGChallenge.IsRegularMFGPair`, the existential quantification over `(Du, ν, u0, uEnd)`, and the scope of the predicate outside `ProblemSetting` and $\alpha, \beta > 1$. No discrepancies found.
