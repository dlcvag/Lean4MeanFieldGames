# Independent comparison for `GU-Highest-Order-Free`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Assumption 5 (`onH.highest-order-p.has-no-txm`, `main.tex`, lines 661–668):
In addition to Assumption 2 (`onH.powergrowth`, providing $\alpha > 1$, $\beta > 1$, $C > 0$, and $V \in L^{\beta'}(Q; \mathbb{R}_0^+)$ with $V \ge 1$ a.e.), there exists a non-decreasing function $R : [0, \infty) \to [0, \infty)$ with $R(m) \ge 1$ for all $m \ge 0$, such that for a.e. $(t, x) \in Q$, a.e. $(t', x') \in Q$, and all $(p, m) \in \mathbb{R}^d \times [0, \infty)$,
$$|H(t, x, p, m) - H(t', x', p, 0)| \le C R(m) \bigl(|p|^\alpha + V(t, x) + V(t', x')\bigr)^{1 - 1/C}.$$

## Five definition checks

1. **Body:** `structure HypothesisHighestOrderFree T H hpow` bundles `R : ℝ → ℝ`, `R_monotone : MonotoneOn R (Set.Ici 0)`, `R_ge_one : ∀ m : ℝ, 0 ≤ m → 1 ≤ R m`, and `bound`, which states for a.e. `z` and a.e. `z'` (with respect to `cylMeasure T d`) and all `p : Point d`, `m ≥ 0`, that `|H z p m - H z' p 0| ≤ hpow.C * R m * (‖p‖ ^ hpow.α + hpow.V z + hpow.V z') ^ (1 - 1 / hpow.C)`. Matches `eq:devH-at-fixed.p-bound` and the normalization `R ≥ 1` faithfully.
2. **Carrier and type:** A `Type`-valued structure parameterized by `{d : ℕ}`, `(T : ℝ)`, `H`, implicit `{DpH}`, and `(hpow : HypothesisPowerGrowth T H DpH)`. Carrying `R` as a data field ensures theorems taking `HypothesisHighestOrderFree` quantify over all admissible moduli `R`.
3. **Well-definedness independent of representatives:** `bound` uses `∀ᵐ z ∂cylMeasure T d, ∀ᵐ z' ∂cylMeasure T d`, so it is invariant under changing `H` or `hpow.V` on `cylMeasure T d`-null sets. Using Mathlib's supremum norm `‖p‖` on `Fin d → ℝ` is equivalent to the Euclidean norm up to a dimensional constant absorbed into `C`.
4. **Characterization vs. mere consistency:** Exact characterization of Assumption 5 (`onH.highest-order-p.has-no-txm`).
5. **Arbitrary choice and junk values:** `R` is total on `ℝ`, with values at `m < 0` unconstrained and never used because `bound` guards with `0 ≤ m`. Since `hpow.V ≥ 1` a.e., the base `‖p‖ ^ hpow.α + hpow.V z + hpow.V z'` is `≥ 2 > 0` a.e., so `rpow` never hits a nonpositive base. No `Classical.choose` is used.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of the cylinder $Q = (0, T) \times \mathbb{T}^d$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `{DpH : SpaceTime d → Point d → ℝ → Point d}` | typing | Implicit argument needed to type `hpow : HypothesisPowerGrowth T H DpH`. |
| `(hpow : HypothesisPowerGrowth T H DpH)` | source | Assumption 2 (`onH.powergrowth`) providing `C`, `α`, `β`, `V` referenced in Assumption 5. |
| `R : ℝ → ℝ` | source | Non-decreasing modulus $R$ in Assumption 5 (line 662). |
| `R_monotone : MonotoneOn R (Set.Ici 0)` | source | $R$ is non-decreasing on $[0, \infty)$ (line 662). |
| `R_ge_one : ∀ m, 0 ≤ m → 1 ≤ R m` | source | Normalization $R(m) \ge 1$ for all $m \ge 0$ (line 667). |
| `bound : ∀ᵐ z, ∀ᵐ z', ∀ p m, 0 ≤ m → abs (H z p m - H z' p 0) ≤ hpow.C * R m * (norm p ^ hpow.α + hpow.V z + hpow.V z') ^ (1 - 1 / hpow.C)` | source | Deviation bound `eq:devH-at-fixed.p-bound` (lines 663–665). |

## Note vs. Lean check

The note accurately describes `HypothesisHighestOrderFree` (and `.mk`, `.R`), the monotonicity and lower bound on `R`, the `1 - 1 / C` exponent, the iterated a.e. quantifiers, and the supremum norm. No discrepancies found.
