# Independent comparison for `GU-Value-Class`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Definition 1.7 (`def:Um`, `main.tex`, lines 381–389), given $m \in L^\beta(Q; \mathbb{R}_0^+)$, the class $\mathcal{U}(m)$ of MFG value functions associated with $m$ is the set of $u \in BV(Q)$ satisfying the integrability bounds \eqref{integrability.further.du}, \eqref{integrability.further.ut}, \eqref{integrability.further.mdu}, \eqref{integrability.further.H}, such that $(m, u)$ is an MFG-solution in the sense of Definition 1.1 (equivalently a VI-solution in the sense of Definition 1.3 under the hypotheses of Theorem 1.6).

## Five definition checks

1. **Body:** `def ValueClassU T H DpH m₀ uT α β m : Set (STField d) := {u | IsRegularMFGPair T H DpH m₀ uT α β m u}`. Exact set-builder over `IsRegularMFGPair`, which combines `IsMFGSolution`, `SolutionRegularity`, and `HJUpperIntegrability`.
2. **Carrier and type:** Returns `Set (STField d)` parameterized by `{d : ℕ}`, `(T : ℝ)`, `H`, `DpH`, `m₀`, `uT`, `(α β : ℝ)`, and `(m : STField d)`.
3. **Well-definedness independent of representatives:** `IsRegularMFGPair` depends only on `cylMeasure T d`-a.e. equivalence classes of `m` and `u`, so `ValueClassU` is invariant under modifying `m` on a null set and is closed under a.e. equality of `u`.
4. **Characterization vs. mere consistency:** Exact characterization of $\mathcal{U}(m)$ via MFG-solutions (which coincides with the VI-solution formulation under the hypotheses of Theorem 1.6, as documented in Fidelity). Note that `IsRegularMFGPair` automatically implies `m ∈ L^β` and `m ≥ 0` a.e., so `ValueClassU` is empty unless `m` is an admissible density.
5. **Arbitrary choice and junk values:** No `Classical.choose` is used. Outside `ProblemSetting`, `IsDensity T β m`, and $\alpha, \beta > 1$, the caveats of `IsRegularMFGPair` apply; Statement explicitly documents this and notes that every theorem supplies those hypotheses.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of $Q = (0, T) \times \mathbb{T}^d$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `(DpH : SpaceTime d → Point d → ℝ → Point d)` | source | Momentum derivative $D_p H(t, x, p, m)$. |
| `(m₀ uT : Field d)` | source | Initial density $m_0$ and terminal cost $u_T$. |
| `(α β : ℝ)` | source | Growth exponents $\alpha, \beta$ ($\alpha, \beta > 1$ in the theorems). |
| `(m : STField d)` | source | Fixed density $m \in L^\beta(Q; \mathbb{R}_0^+)$ parameterizing $\mathcal{U}(m)$. |

## Note vs. Lean check

The note accurately describes `TimeDependentMFGChallenge.ValueClassU`, its definition via `IsRegularMFGPair`, the MFG-solution choice, and its behavior outside `ProblemSetting`, `IsDensity`, and $\alpha, \beta > 1$. No discrepancies found.
