# Independent comparison for `GU-Joint-High-Order-Free`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Assumption 6 (`onH.high-order-pm.has-no-tx`, `main.tex`, lines 714–723):
In addition to Assumption 2 (`onH.powergrowth`, providing $\alpha > 1$, $\beta > 1$, $C > 0$, $V \in L^{\beta'}(Q; \mathbb{R}_0^+)$ with $V \ge 1$ a.e.), for a.e. $(t, x) \in Q$, a.e. $(\bar t, \bar x) \in Q$, a.e. $(\tilde t, \tilde x) \in Q$, and all $(p, m) \in \mathbb{R}^d \times [0, \infty)$,
$$|H(t, x, p, m) - H(\bar t, \bar x, p, 0) - H(\tilde t, \tilde x, 0, m)| \le C \bigl(|p|^{\alpha(\beta - 1)/\beta} + m^{\beta - 1} + V(t, x) + V(\bar t, \bar x) + V(\tilde t, \tilde x)\bigr)^{1 - 1/C}.$$

## Five definition checks

1. **Body:** `structure HypothesisJointHighOrderFree T H hpow : Prop` has the single field `bound`, stating for a.e. `z`, a.e. `zb`, a.e. `zt` (with respect to `cylMeasure T d`), and all `p : Point d`, `m ≥ 0`, that `|H z p m - H zb p 0 - H zt 0 m| ≤ hpow.C * (‖p‖ ^ (hpow.α * (hpow.β - 1) / hpow.β) + m ^ (hpow.β - 1) + hpow.V z + hpow.V zb + hpow.V zt) ^ (1 - 1 / hpow.C)`. Every sign, exponent, and term matches `eq:H.triple-deviation` verbatim.
2. **Carrier and type:** A `Prop`-valued structure parameterized by `{d : ℕ}`, `(T : ℝ)`, `H`, implicit `{DpH}`, and `(hpow : HypothesisPowerGrowth T H DpH)`.
3. **Well-definedness independent of representatives:** `bound` uses iterated `∀ᵐ` against `cylMeasure T d`, so it is invariant under changing `H` or `hpow.V` on `cylMeasure T d`-null sets. Using Mathlib's supremum norm `‖p‖` on `Fin d → ℝ` is equivalent to the Euclidean norm up to a dimensional constant absorbed into `C`.
4. **Characterization vs. mere consistency:** Exact characterization of Assumption 6 (`onH.high-order-pm.has-no-tx`).
5. **Arbitrary choice and junk values:** Because `0 ≤ m`, `0 ≤ ‖p‖`, `1 < hpow.α`, `1 < hpow.β`, and `1 ≤ hpow.V` a.e., all bases of `rpow` are nonnegative, the exponents `α(β - 1)/β` and `β - 1` are strictly positive (so `0 ^ e = 0`), and the outer base is `≥ 3 > 0` a.e. No `Classical.choose` is used.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of the cylinder $Q = (0, T) \times \mathbb{T}^d$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `{DpH : SpaceTime d → Point d → ℝ → Point d}` | typing | Implicit argument needed to type `hpow : HypothesisPowerGrowth T H DpH`. |
| `(hpow : HypothesisPowerGrowth T H DpH)` | source | Assumption 2 (`onH.powergrowth`) providing `C`, `α`, `β`, `V` referenced in Assumption 6. |
| `bound : ∀ᵐ z, ∀ᵐ zb, ∀ᵐ zt, ∀ p m, 0 ≤ m → abs (H z p m - H zb p 0 - H zt 0 m) ≤ hpow.C * (norm p ^ (hpow.α * (hpow.β - 1) / hpow.β) + m ^ (hpow.β - 1) + hpow.V z + hpow.V zb + hpow.V zt) ^ (1 - 1 / hpow.C)` | source | Triple-difference bound `eq:H.triple-deviation` (lines 715–721). |

## Note vs. Lean check

The note accurately describes `HypothesisJointHighOrderFree` and `HypothesisJointHighOrderFree.mk`, the triple-difference inequality, the iterated a.e. quantifiers, the supremum norm, and the `C > 1` point for the author. No discrepancies found.
