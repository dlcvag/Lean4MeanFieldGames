# Independent comparison for `GU-No-Density-High-Order`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Assumption 3 (`onH.high-order-p.has-no-m`, `main.tex`, lines 642–648):
In addition to Assumption 2 (`onH.powergrowth`, providing $\alpha > 1$, $\beta > 1$, $C > 0$, $V$), for a.e. $(t, x) \in Q$ and all $(p, m) \in \mathbb{R}^d \times [0, \infty)$:
$$|H(t, x, p, m) - H(t, x, p, 0)| \le C \bigl(|p|^{\alpha(\beta - 1)/\beta} + m^{\beta - 1} + V(t, x)\bigr).$$

## Five definition checks

1. **Body:** `structure HypothesisNoDensityHighOrder T H hpow : Prop` has the single field `bound : ∀ᵐ z ∂cylMeasure T d, ∀ (p : Point d) (m : ℝ), 0 ≤ m → |H z p m - H z p 0| ≤ hpow.C * (‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + m ^ (hpow.β - 1) + hpow.V z)`. Every term, exponent, and quantifier matches `eq:high-order-p.has-no-m` verbatim.
2. **Carrier and type:** A `Prop`-valued structure parameterized by `{d : ℕ}`, `(T : ℝ)`, `H`, implicit `{DpH}`, and `(hpow : HypothesisPowerGrowth T H DpH)`.
3. **Well-definedness independent of representatives:** `∀ᵐ z ∂cylMeasure T d` is invariant under modifying `H` or `hpow.V` on `cylMeasure T d`-null sets. Mathlib's supremum norm `‖p‖` on `Fin d → ℝ` is equivalent to the Euclidean norm up to a dimensional constant absorbed into `C`.
4. **Characterization vs. mere consistency:** Exact characterization of Assumption 3 (`onH.high-order-p.has-no-m`).
5. **Arbitrary choice and junk values:** Because `0 ≤ m`, `0 ≤ ‖p‖`, `1 < hpow.α`, and `1 < hpow.β`, both bases are nonnegative and both exponents `α(β - 1)/β` and `β - 1` are strictly positive, so `0 ^ e = 0` and no junk value is reached. No `Classical.choose` is used.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of the cylinder $Q = (0, T) \times \mathbb{T}^d$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `{DpH : SpaceTime d → Point d → ℝ → Point d}` | typing | Implicit argument needed to type `hpow : HypothesisPowerGrowth T H DpH`. |
| `(hpow : HypothesisPowerGrowth T H DpH)` | source | Assumption 2 (`onH.powergrowth`) providing `C`, `α`, `β`, `V` referenced in Assumption 3. |
| `bound : ∀ᵐ z ∂cylMeasure T d, ∀ p m, 0 ≤ m → abs (H z p m - H z p 0) ≤ hpow.C * (norm p ^ (hpow.α * (hpow.β - 1) / hpow.β) + m ^ (hpow.β - 1) + hpow.V z)` | source | Deviation bound `eq:high-order-p.has-no-m` (lines 643–646). |

## Note vs. Lean check

The note accurately describes `HypothesisNoDensityHighOrder` and `HypothesisNoDensityHighOrder.mk`, the exact bound, the supremum norm, and the sharing of `hpow`. No discrepancies found.
