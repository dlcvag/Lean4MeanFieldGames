# Independent comparison for `GU-No-Time-Space-High-Order`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Assumption 4 (`onH.remedy-bound`, `main.tex`, lines 650–657):
In addition to Assumption 2 (`onH.powergrowth`, providing $\alpha > 1$, $\beta > 1$, $C > 0$, $V$), for a.e. $(t, x) \in Q$, a.e. $(t', x') \in Q$, and all $p \in \mathbb{R}^d$:
$$|H(t, x, p, 0) - H(t', x', p, 0)| \le C \bigl(|p|^{\alpha(\beta - 1)/\beta} + V(t, x) + V(t', x')\bigr).$$

## Five definition checks

1. **Body:** `structure HypothesisNoTimeSpaceHighOrder T H hpow : Prop` has the single field `bound : ∀ᵐ z ∂cylMeasure T d, ∀ᵐ z' ∂cylMeasure T d, ∀ p : Point d, |H z p 0 - H z' p 0| ≤ hpow.C * (‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + hpow.V z + hpow.V z')`. Every term, exponent, and quantifier matches `remedy-bound` verbatim.
2. **Carrier and type:** A `Prop`-valued structure parameterized by `{d : ℕ}`, `(T : ℝ)`, `H`, implicit `{DpH}`, and `(hpow : HypothesisPowerGrowth T H DpH)`.
3. **Well-definedness independent of representatives:** Iterated `∀ᵐ` against `cylMeasure T d` is invariant under changing `H` or `hpow.V` on `cylMeasure T d`-null sets. Mathlib's supremum norm `‖p‖` on `Fin d → ℝ` is equivalent to the Euclidean norm up to a dimensional constant absorbed into `C`.
4. **Characterization vs. mere consistency:** Exact characterization of Assumption 4 (`onH.remedy-bound`).
5. **Arbitrary choice and junk values:** Since `0 ≤ ‖p‖`, `1 < hpow.α`, and `1 < hpow.β`, the exponent `α(β - 1)/β` is strictly positive, so `0 ^ e = 0` and no junk value is reached. No `Classical.choose` is used.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of the cylinder $Q = (0, T) \times \mathbb{T}^d$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `{DpH : SpaceTime d → Point d → ℝ → Point d}` | typing | Implicit argument needed to type `hpow : HypothesisPowerGrowth T H DpH`. |
| `(hpow : HypothesisPowerGrowth T H DpH)` | source | Assumption 2 (`onH.powergrowth`) providing `C`, `α`, `β`, `V` referenced in Assumption 4. |
| `bound : ∀ᵐ z ∂cylMeasure T d, ∀ᵐ z' ∂cylMeasure T d, ∀ p, abs (H z p 0 - H z' p 0) ≤ hpow.C * (norm p ^ (hpow.α * (hpow.β - 1) / hpow.β) + hpow.V z + hpow.V z')` | source | Deviation bound `remedy-bound` (lines 652–655). |

## Note vs. Lean check

The note accurately describes `HypothesisNoTimeSpaceHighOrder` and `HypothesisNoTimeSpaceHighOrder.mk`, the exact bound, the iterated a.e. quantifiers, and the supremum norm. No discrepancies found.
