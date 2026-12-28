# Independent comparison for `GU-Monotonicity-Assumption`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Assumption 1 (`onH.monotone`, `hmon`, `main.tex`, lines 539–549):
For a.e. $(t, x) \in Q$ and all $(p_1, m_1), (p_2, m_2) \in \mathbb{R}^d \times [0, \infty)$:
$$(-H(t, x, p_1, m_1) + H(t, x, p_2, m_2))(m_1 - m_2) + (m_1 D_p H(t, x, p_1, m_1) - m_2 D_p H(t, x, p_2, m_2)) \cdot (p_1 - p_2) \ge 0.$$

## Five definition checks

1. **Body:** `structure HypothesisMonotone (T : ℝ) H DpH : Prop` has the single field `monotone : ∀ᵐ z ∂cylMeasure T d, ∀ (p₁ : Point d) (m₁ : ℝ) (p₂ : Point d) (m₂ : ℝ), 0 ≤ m₁ → 0 ≤ m₂ → 0 ≤ (-H z p₁ m₁ + H z p₂ m₂) * (m₁ - m₂) + (m₁ • DpH z p₁ m₁ - m₂ • DpH z p₂ m₂) ⬝ (p₁ - p₂)`. Signs, pairing, domain $m_1, m_2 \ge 0$, and quantifier order match `hmon` verbatim.
2. **Carrier and type:** A `Prop`-valued structure parameterized by `{d : ℕ}`, `(T : ℝ)`, `H : SpaceTime d → Point d → ℝ → ℝ`, and `DpH : SpaceTime d → Point d → ℝ → Point d`.
3. **Well-definedness independent of representatives:** `∀ᵐ z ∂cylMeasure T d` is invariant under changing `H` and `DpH` on `cylMeasure T d`-null sets.
4. **Characterization vs. mere consistency:** Exact characterization of Assumption 1 (`onH.monotone`).
5. **Arbitrary choice and junk values:** Values at $m_1 < 0$ or $m_2 < 0$ are unconstrained and guarded out by `0 ≤ m₁`, `0 ≤ m₂`. No `Classical.choose` or junk values enter.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of the cylinder $Q = (0, T) \times \mathbb{T}^d$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `(DpH : SpaceTime d → Point d → ℝ → Point d)` | source | Momentum derivative $D_p H(t, x, p, m)$ passed explicitly and tied to $H$ by `ProblemSetting`. |
| `monotone : ∀ᵐ z ∂cylMeasure T d, ∀ p₁ m₁ p₂ m₂, 0 ≤ m₁ → 0 ≤ m₂ → 0 ≤ (-H z p₁ m₁ + H z p₂ m₂) * (m₁ - m₂) + (m₁ • DpH z p₁ m₁ - m₂ • DpH z p₂ m₂) ⬝ (p₁ - p₂)` | source | Monotonicity inequality `hmon` (lines 541–548). |

## Note vs. Lean check

The note accurately describes `HypothesisMonotone` and `HypothesisMonotone.mk`, including the exact inequality `hmon` and inclusion of $m_i = 0$. No discrepancies found.
