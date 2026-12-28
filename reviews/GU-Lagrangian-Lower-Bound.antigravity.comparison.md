# Independent comparison for `GU-Lagrangian-Lower-Bound`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Assumption 7A (`onH.Lagrangianlowerbound`, `main.tex`, lines 845–848):
$$\operatorname{ess\,sup}_{(t, x) \in Q} H(t, x, 0, 0) < \infty,$$
i.e., there exists $M \in \mathbb{R}$ such that $H(t, x, 0, 0) \le M$ for almost every $(t, x) \in Q$.

## Five definition checks

1. **Body:** `structure HypothesisLagrangianLowerBound (T : ℝ) (H : SpaceTime d → Point d → ℝ → ℝ) : Prop` has the single field `bound : ∃ M : ℝ, ∀ᵐ z ∂cylMeasure T d, H z (0 : Point d) 0 ≤ M`. Exact characterization of $\operatorname{ess\,sup}_Q H(\cdot, 0, 0) < \infty$.
2. **Carrier and type:** A `Prop`-valued structure parameterized by `{d : ℕ}`, `(T : ℝ)`, and `(H : SpaceTime d → Point d → ℝ → ℝ)`.
3. **Well-definedness independent of representatives:** `∀ᵐ z ∂cylMeasure T d` is invariant under changing `H` on `cylMeasure T d`-null sets.
4. **Characterization vs. mere consistency:** Exact characterization of Assumption 7A (`onH.Lagrangianlowerbound`).
5. **Arbitrary choice and junk values:** None. No `Classical.choose` or junk values are used.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of the cylinder $Q = (0, T) \times \mathbb{T}^d$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `bound : ∃ M : ℝ, ∀ᵐ z ∂cylMeasure T d, H z (0 : Point d) 0 ≤ M` | source | One-sided essential upper bound $\operatorname{ess\,sup}_Q H(t, x, 0, 0) < \infty$ (line 847). |

## Note vs. Lean check

The note accurately describes `HypothesisLagrangianLowerBound` and `HypothesisLagrangianLowerBound.mk`. No discrepancies found.
