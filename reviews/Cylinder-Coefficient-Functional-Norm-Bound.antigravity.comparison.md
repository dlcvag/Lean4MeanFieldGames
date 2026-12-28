# Audit comparison: `Cylinder-Coefficient-Functional-Norm-Bound`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** Diogo Gomes and Melih Üçer, *Existence and Structure for First-Order Time-Dependent Mean-Field Games with Local Couplings* (2026), equation (3.1) (`defA`) and the boundedness conclusion in the proof of Proposition 3.1 (printed p. 23, `literature/papers/GomesUcer2026/main.tex`, lines 1472–1483).
- **Premises in source:**
  - Open space-time cylinder $Q = (0, T) \times \mathbb{T}^d$ with $T > 0$, $d \ge 1$, and exponents $p = \beta > 1$, $q = \gamma = \alpha\beta' > 1$.
  - A bounded linear functional $F$ on $L^p(Q) \times W^{1,q}(Q)$ given by pairing $(\eta, \nu)$ against volume coefficients $(f, a, b) \in L^{p'}(Q) \times L^{q'}(Q) \times L^{q'}(Q; \mathbb{R}^d)$ and an initial-trace coefficient $c \in L^{q'}(\mathbb{T}^d)$.
- **Mathematical extraction (project lemma / generalization):**
  - Quantitative operator-norm bound on $F$ for arbitrary $d \in \mathbb{N}$, $T > 0$, $1 \le p, q \le \infty$, and arbitrary real coefficients $f \in L^{p'}(\mu_{d,T})$, $a, b_i \in L^{q'}(\mu_{d,T})$, $c \in L^{q'}(m_{\mathbb{T}^d})$, using the explicit trace bound $T^{-1} T^{1 - 1/q} + 2 T^{1 - 1/q}$ from `Cylinder-Initial-Trace`.

## Proof sketch for the `plan.md` section 14 generalization ($d \in \mathbb{N}$, $1 \le p, q \le \infty$, explicit trace constant)

For any $(\eta, \nu) \in X = L^p(\mu_{d,T}) \times W^{1,q}(Q)$, Hölder's inequality bounds each volume integral by the product of the corresponding coefficient norm and test coordinate norm (each at most $\|(\eta, \nu)\|_X$ under the maximum norm on $W^{1,q}(Q)$ and $X$). For the initial-trace pairing, Hölder's inequality and the trace norm bound $\|\operatorname{tr}_0 \nu\|_{L^q(m_{\mathbb{T}^d})} \le (T^{-1} T^{1 - 1/q} + 2 T^{1 - 1/q}) \|\nu\|_{W^{1,q}(Q)}$ (`norm_sliceTrace_apply_le`) bound $\bigl|\int_{\mathbb{T}^d} c\,\operatorname{tr}_0 \nu\,dm_{\mathbb{T}^d}\bigr|$ by $\|c\|_{L^{q'}} (T^{-1} T^{1 - 1/q} + 2 T^{1 - 1/q}) \|(\eta, \nu)\|_X$. By the triangle inequality and the definition of the operator norm `‖F‖`, this gives the claimed upper bound for all $d \in \mathbb{N}$ and all $1 \le p, q \le \infty$.

## Binder table

Target declaration: `AnalysisBase.Sobolev.norm_cylinder_coefficient_functional_le` in `Challenges.AnalysisBase.Sobolev.CylinderDual`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | `ruled` | Generalizes $d \ge 1$ in Gomes–Üçer (2026) to all $d \in \mathbb{N}$ (including $d = 0$) under `plan.md` section 14 (verified by proof sketch above) and uses the hybrid torus/cylinder model (decision D1 in `pending_decisions.md`, ruling R14 of 4 December 2026). |
| `{T : ℝ}`, `(hT : 0 < T)` | `source` | Finite positive time horizon $T > 0$ of $Q = (0, T) \times \mathbb{T}^d$ (also guards `T⁻¹` and `T ^ (1 - q.toReal⁻¹)`). |
| `{p q : ℝ≥0∞}`, `[Fact (1 ≤ p)]`, `[Fact (1 ≤ q)]` | `ruled` | Generalizes $p = \beta > 1, q = \gamma > 1$ in Gomes–Üçer Prop. 3.1 to all $1 \le p, q \le \infty$ under `plan.md` section 14 ("Exponents", verified by proof sketch above). |
| `(f a : ℝ × UnitAddTorus (Fin d) → ℝ)` | `ruled` | Abstract volume coefficients generalizing $\upsilon_t - H$ and $-\mu$ in Gomes–Üçer eq. (3.1), under `plan.md` section 7 ("Restricted statements and project lemmas") and section 14. |
| `(b : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)` | `ruled` | Abstract spatial-gradient coefficients generalizing $\mu D_p H$ in Gomes–Üçer eq. (3.1), under `plan.md` section 7 and section 14. |
| `(c : UnitAddTorus (Fin d) → ℝ)` | `ruled` | Abstract initial-trace coefficient generalizing $m_0 \in C(\mathbb{T}^d; \mathbb{R}^+_0)$ in Gomes–Üçer eq. (3.1), under `plan.md` section 7 and section 14. |
| `(hf : MemLp f (ENNReal.conjExponent p) (cylinderMeasure d T))` | `source` | Dual-exponent integrability $f \in L^{p'}(\mu_{d,T})$ from Proposition 3.1. |
| `(ha : MemLp a (ENNReal.conjExponent q) (cylinderMeasure d T))` | `source` | Dual-exponent integrability $a \in L^{q'}(\mu_{d,T})$ from Proposition 3.1. |
| `(hb : ∀ i, MemLp (b i) (ENNReal.conjExponent q) (cylinderMeasure d T))` | `source` | Dual-exponent integrability $b_i \in L^{q'}(\mu_{d,T})$ from Proposition 3.1. |
| `(hc : MemLp c (ENNReal.conjExponent q) (torusMeasure d))` | `ruled` | Weakens $m_0 \in C(\mathbb{T}^d; \mathbb{R}^+_0)$ to $c \in L^{q'}(m_{\mathbb{T}^d})$ under `plan.md` section 14 (verified by proof sketch above). |
| `(F : StrongDual ℝ (CylinderLp d T p × SobolevGraph d T q))`, `(hF : ∀ η ν, F (η, ν) = ...)` | `source` | The bounded linear functional on $X$ with the prescribed pairing formula (guaranteed to exist uniquely by `existsUnique_cylinder_coefficient_functional`). |

## Theorem verdicts (constants and witnesses)

- No existential constants in the conclusion; the bound is explicit in terms of the coefficient `Lp` norms, `T`, and `q`, independent of `η, ν`.

## Source vs. note vs. Lean

- **Source against note:** Transparently explains the relation to Gomes–Üçer Proposition 3.1, notes that the explicit trace constant comes from `CylinderTraceTheorem.norm_sliceTrace_apply_le` and is not printed in the paper, and documents all differences from the paper.
- **Note against Lean:** `norm_cylinder_coefficient_functional_le` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.CylinderDual` verbatim.
- **Vacuity and junk values:** Non-vacuous (guaranteed by `existsUnique_cylinder_coefficient_functional` for any `f, a, b, c`, e.g., zero). `T > 0` guards `T⁻¹` and `T ^ (1 - q.toReal⁻¹)`; at `q = ⊤`, `q.toReal = 0` so `1 - q.toReal⁻¹ = 1`, matching $1 - 1/\infty = 1$. All Bochner integrals are of integrable products by Hölder's inequality.

## Mechanical warnings

`mfg.py coherence` reports `1017 notes, 0 problems` and no warnings for `Cylinder-Coefficient-Functional-Norm-Bound`.
