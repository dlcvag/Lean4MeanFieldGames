# Independent comparison for `GU-HJ-Upper-Integrability`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Theorem 1.5 (`integrability.further.H`, `main.tex`, lines 363–366), for $\beta > 1$ with conjugate $\beta' = \beta / (\beta - 1)$:
$$(-u_t + H(t, x, Du, 0))^+ \in L^{\beta'}(Q).$$
By the Lebesgue decomposition $du_t = u_t^{\text{ac}}\,dz + du_t^{\text{s}}$, the measure $-du_t + H(t, x, Du, 0)\,dz$ has positive part in $L^{\beta'}(Q)$ iff its singular positive part vanishes (i.e., $u_t^{\text{s}} \ge 0$) and $\max(-u_t^{\text{ac}} + H(t, x, Du, 0), 0) \in L^{\beta'}(Q)$.

## Five definition checks

1. **Body:** `structure HJUpperIntegrability (T β : ℝ) H Du ν : Prop` has two fields: `timeDeriv_singular_nonneg : SingularPartNonneg ν` and `posPart_memLp : MemLp (fun z => max (-(timeDerivAC ν z) + H z (Du z) 0) 0) (ENNReal.ofReal (betaConj β)) (cylMeasure T d)`. Exact characterization of `integrability.further.H` for $\beta > 1$.
2. **Carrier and type:** A `Prop`-valued structure parameterized by `{d : ℕ}`, `(T β : ℝ)`, `H`, `Du`, and `ν : SignedMeasure (SpaceTime d)`.
3. **Well-definedness independent of representatives:** `SingularPartNonneg ν` is canonical; `MemLp` depends only on the `cylMeasure T d`-a.e. equivalence classes of `timeDerivAC ν`, `H`, and `Du`.
4. **Characterization vs. mere consistency:** Exact characterization of $(-u_t + H(t, x, Du, 0))^+ \in L^{\beta'}(Q)$ (when $H(\cdot, Du, 0) \in L^1(Q)$, which follows from Assumption 2 and $Du \in L^\alpha$, and $\beta > 1$).
5. **Arbitrary choice and junk values:** `betaConj β` and `ENNReal.ofReal` are total on `ℝ` (mapping $\beta = 1$ to `0` and $\beta' \le 0$ to `0`); Statement and Fidelity explicitly document this and note that every theorem supplies `1 < β` via `HypothesisPowerGrowth`. `H` is evaluated at `m = 0`, inside its domain $[0, \infty)$. No `Classical.choose` is used.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` | source | Terminal time $T$ of $Q = (0, T) \times \mathbb{T}^d$. |
| `(β : ℝ)` | source | Density growth exponent $\beta$ ($\beta > 1$ in the theorems) determining $\beta' = \beta/(\beta - 1)$. |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(t, x, p, m)$. |
| `(Du : STGradient d)` | source | Weak spatial gradient $Du$ of $u$. |
| `(ν : SignedMeasure (SpaceTime d))` | source | Distributional time-derivative measure $du_t$. |
| `timeDeriv_singular_nonneg : SingularPartNonneg ν` | source | Vanishing of the singular positive part of $-du_t$, i.e., $u_t^{\text{s}} \ge 0$. |
| `posPart_memLp : MemLp (fun z => max (-(timeDerivAC ν z) + H z (Du z) 0) 0) (ENNReal.ofReal (betaConj β)) (cylMeasure T d)` | source | $(-u_t^{\text{ac}} + H(t, x, Du, 0))^+ \in L^{\beta'}(Q)$ (`integrability.further.H`, line 365). |

## Note vs. Lean check

The note accurately describes `HJUpperIntegrability` and `HJUpperIntegrability.mk`, both fields, the Lebesgue decomposition interpretation, and the behavior of `betaConj β` outside $\beta > 1$. No discrepancies found.
