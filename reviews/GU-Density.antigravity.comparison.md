# Independent comparison for `GU-Density`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026) (`main.tex`, lines 357, 381, 407, 416), for $\beta > 1$ from Assumption 2 (`onH.powergrowth`), $m \in L^\beta(Q; \mathbb{R}_0^+)$ means $m \in L^\beta(Q)$ and $m(t, x) \ge 0$ for almost every $(t, x) \in Q = (0, T) \times \mathbb{T}^d$.

## Five definition checks

1. **Body:** `structure IsDensity (T β : ℝ) (m : STField d) : Prop` has two fields: `memLp : MemLp m (ENNReal.ofReal β) (cylMeasure T d)` and `nonneg : ∀ᵐ z ∂cylMeasure T d, 0 ≤ m z`. Exact match with $m \in L^\beta(Q; \mathbb{R}_0^+)$ for $\beta > 1$.
2. **Carrier and type:** A `Prop`-valued structure parameterized by `{d : ℕ}`, `(T β : ℝ)`, and `(m : STField d)`.
3. **Well-definedness independent of representatives:** Both `MemLp` and `∀ᵐ` against `cylMeasure T d` depend only on the `cylMeasure T d`-a.e. equivalence class of `m`.
4. **Characterization vs. mere consistency:** Exact characterization of $m \in L^\beta(Q; \mathbb{R}_0^+)$ for $\beta > 1$.
5. **Arbitrary choice and junk values:** Because `β : ℝ` is unconstrained, `ENNReal.ofReal β` maps `β ≤ 0` to `0` (where `MemLp` requires only a.e. strong measurability). Statement and Fidelity explicitly document this and note that every theorem supplies `1 < β` via `HypothesisPowerGrowth`. No `Classical.choose` is used.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of $Q = (0, T) \times \mathbb{T}^d$. |
| `(β : ℝ)` | source | Density integrability exponent $\beta$ ($\beta > 1$ in the theorems). |
| `(m : STField d)` | source | Candidate density $m$ on $Q$. |
| `memLp : MemLp m (ENNReal.ofReal β) (cylMeasure T d)` | source | $m \in L^\beta(Q)$ (lines 357, 407, 416). |
| `nonneg : ∀ᵐ z ∂cylMeasure T d, 0 ≤ m z` | source | $m \ge 0$ a.e. on $Q$ (lines 357, 407, 416). |

## Note vs. Lean check

The note accurately describes `IsDensity` and `IsDensity.mk`, both fields, and the behavior of `ENNReal.ofReal β` outside $\beta > 1$. No discrepancies found.
