# Independent comparison for `GU-Semi-Strict-Monotonicity`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Assumption 1⁺ (`onH.strict-monotone`, `main.tex`, lines 599–601):
In addition to Assumption 1 (`onH.monotone`), the monotonicity inequality \eqref{hmon} is strict ($> 0$) for a.e. $(t, x) \in Q$ and all $(p_1, m_1), (p_2, m_2) \in \mathbb{R}^d \times [0, \infty)$ whenever $m_1 \neq m_2$.

## Five definition checks

1. **Body:** `structure HypothesisSemiStrictMonotone (T : ℝ) H DpH : Prop extends HypothesisMonotone T H DpH` adds `strict : ∀ᵐ z ∂cylMeasure T d, ∀ (p₁ : Point d) (m₁ : ℝ) (p₂ : Point d) (m₂ : ℝ), 0 ≤ m₁ → 0 ≤ m₂ → m₁ ≠ m₂ → 0 < (-H z p₁ m₁ + H z p₂ m₂) * (m₁ - m₂) + (m₁ • DpH z p₁ m₁ - m₂ • DpH z p₂ m₂) ⬝ (p₁ - p₂)`. Matches Assumption 1⁺ verbatim.
2. **Carrier and type:** A `Prop`-valued structure extending `HypothesisMonotone T H DpH`, parameterized by `{d : ℕ}`, `(T : ℝ)`, `H`, and `DpH`.
3. **Well-definedness independent of representatives:** `∀ᵐ z ∂cylMeasure T d` is invariant under changing `H` and `DpH` on `cylMeasure T d`-null sets.
4. **Characterization vs. mere consistency:** Exact characterization of Assumption 1⁺ (`onH.strict-monotone`).
5. **Arbitrary choice and junk values:** Values at $m_1 < 0$ or $m_2 < 0$ are unconstrained and guarded out by `0 ≤ m₁`, `0 ≤ m₂`. No `Classical.choose` or junk values enter.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of the cylinder $Q = (0, T) \times \mathbb{T}^d$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `(DpH : SpaceTime d → Point d → ℝ → Point d)` | source | Momentum derivative $D_p H(t, x, p, m)$. |
| `toHypothesisMonotone : HypothesisMonotone T H DpH` (inherited `monotone`) | source | Assumption 1 (`onH.monotone`, line 600). |
| `strict : ∀ᵐ z ∂cylMeasure T d, ∀ p₁ m₁ p₂ m₂, 0 ≤ m₁ → 0 ≤ m₂ → m₁ ≠ m₂ → 0 < (-H z p₁ m₁ + H z p₂ m₂) * (m₁ - m₂) + (m₁ • DpH z p₁ m₁ - m₂ • DpH z p₂ m₂) ⬝ (p₁ - p₂)` | source | Strict inequality whenever $m_1 \neq m_2$ (line 600). |

## Note vs. Lean check

The note accurately describes `HypothesisSemiStrictMonotone` and `HypothesisSemiStrictMonotone.mk`, including the inheritance of `HypothesisMonotone` and strict inequality for $m_1 \neq m_2$ with arbitrary $p_1, p_2$. No discrepancies found.
