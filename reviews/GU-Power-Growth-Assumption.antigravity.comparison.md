# Independent comparison for `GU-Power-Growth-Assumption`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Assumption 2 (`onH.powergrowth` with `eq:alpha.beta` and `eq:assH.potential`, `main.tex`, lines 606–624):
Fix $\alpha > 1$ and $\beta > 1$, with $\beta' := \beta / (\beta - 1)$. There exist a constant $C > 0$ and a potential $V \in L^{\beta'}(Q; \mathbb{R}_0^+)$ such that (after adding a positive constant to $V$ and increasing $C$ if necessary) $V(t, x) \ge 1$ for a.e. $(t, x) \in Q$, $\int_Q V(t, x)^{\beta'} \, dx\,dt \le C$, and for a.e. $(t, x) \in Q$ and all $(p, m) \in \mathbb{R}^d \times [0, \infty)$:
1. $H(t, x, 0, m) \le -\frac{1}{C} m^{\beta - 1} + C V(t, x)$ (`eq:assH.upper.simple`),
2. $|D_p H(t, x, p, m)| \le C \bigl(|p|^{\alpha - 1} + m^{\frac{\alpha - 1}{\alpha}(\beta - 1)} + V(t, x)^{\frac{\alpha - 1}{\alpha}}\bigr)$ (`eq:assH.DpH.upper.simple`),
3. $H(t, x, p, m) \ge \frac{1}{C} |p|^\alpha - C(m^{\beta - 1} + V(t, x))$ (`eq:assH.lower.simple`).

## Five definition checks

1. **Body:** `structure HypothesisPowerGrowth (T : ℝ) H DpH` bundles `C α β : ℝ`, `V : STField d`, `hC : 0 < C`, `hα : 1 < α`, `hβ : 1 < β`, `V_memLp : MemLp V (ENNReal.ofReal (betaConj β)) (cylMeasure T d)`, `V_ge_one : ∀ᵐ z ∂cylMeasure T d, 1 ≤ V z`, `V_integral_le : (∫ z, V z ^ (betaConj β) ∂(cylMeasure T d)) ≤ C`, and the three growth inequalities `H_zero_momentum_upper`, `DpH_upper`, `H_lower` for a.e. `z` and all `p`, `m ≥ 0`. Every sign, exponent, and normalization matches `main.tex` lines 606–624.
2. **Carrier and type:** A `Type`-valued structure parameterized by `{d : ℕ}`, `(T : ℝ)`, `H`, and `DpH`. Carrying `C, α, β, V` as data fields allows Assumptions 3–6 and the main theorems to refer directly to `hpow.C`, `hpow.α`, `hpow.β`, `hpow.V`.
3. **Well-definedness independent of representatives:** All cylinder conditions (`V_memLp`, `V_ge_one`, `V_integral_le`, and the three bounds) depend only on `cylMeasure T d`-a.e. equivalence classes of `V`, `H`, and `DpH`. Mathlib's supremum norm `‖·‖` on `Fin d → ℝ` is equivalent to the Euclidean norm in $\mathbb{R}^d$, defining the same class of Hamiltonians up to enlarging `C`.
4. **Characterization vs. mere consistency:** Exact characterization of Assumption 2 together with its normalization `eq:assH.potential`. Because `V_memLp` holds and `V ≥ 1` a.e., `V ^ (betaConj β)` is integrable, so `V_integral_le` is an honest integral bound and never vacuous.
5. **Arbitrary choice and junk values:** All bases (`m ≥ 0`, `‖p‖ ≥ 0`, `V ≥ 1` a.e.) are nonnegative and all exponents (`β - 1`, `α - 1`, `(α - 1)/α * (β - 1)`, `(α - 1)/α`, `α`, `β'`) are strictly positive (since `1 < α`, `1 < β`), so `0 ^ e = 0` and no junk value is reached. No `Classical.choose` is used.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of the cylinder $Q = (0, T) \times \mathbb{T}^d$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `(DpH : SpaceTime d → Point d → ℝ → Point d)` | source | Momentum derivative $D_p H(t, x, p, m)$. |
| `C : ℝ` | source | Growth constant $C$ in Assumption 2. |
| `α : ℝ` | source | Momentum growth exponent $\alpha$ (`eq:alpha.beta`). |
| `β : ℝ` | source | Density growth exponent $\beta$ (`eq:alpha.beta`). |
| `V : STField d` | source | Potential $V \in L^{\beta'}(Q; \mathbb{R}_0^+)$ in Assumption 2. |
| `hC : 0 < C` | source | Positivity $C > 0$ (line 611). |
| `hα : 1 < α` | source | Superlinear exponent $\alpha > 1$ (line 606). |
| `hβ : 1 < β` | source | Density exponent $\beta > 1$ (line 606). |
| `V_memLp : MemLp V (ENNReal.ofReal (betaConj β)) (cylMeasure T d)` | source | $V \in L^{\beta'}(Q)$ (line 611). |
| `V_ge_one : ∀ᵐ z ∂cylMeasure T d, 1 ≤ V z` | source | Standing normalization $V \ge 1$ a.e. (`eq:assH.potential`, line 620). |
| `V_integral_le : (∫ z, V z ^ (betaConj β) ∂(cylMeasure T d)) ≤ C` | source | Standing normalization $\int_Q V^{\beta'} \le C$ (`eq:assH.potential`, line 622). |
| `H_zero_momentum_upper : ∀ᵐ z, ∀ m, 0 ≤ m → H z 0 m ≤ -(m ^ (β - 1)) / C + C * V z` | source | Bound `eq:assH.upper.simple` (line 614). |
| `DpH_upper : ∀ᵐ z, ∀ p m, 0 ≤ m → norm (DpH z p m) ≤ C * (norm p ^ (α - 1) + m ^ ((α - 1) / α * (β - 1)) + V z ^ ((α - 1) / α))` | source | Bound `eq:assH.DpH.upper.simple` (line 615). |
| `H_lower : ∀ᵐ z, ∀ p m, 0 ≤ m → H z p m ≥ (norm p ^ α) / C - C * (m ^ (β - 1) + V z)` | source | Bound `eq:assH.lower.simple` (line 616). |

## Note vs. Lean check

The note accurately describes `HypothesisPowerGrowth` (and `.mk`, `.C`, `.α`, `.β`, `.V`), all three bounds, the built-in normalization `V ≥ 1` and `∫ V^β' ≤ C`, the supremum norm, and the quantifier order. No discrepancies found.
