# Audit comparison: `Cylinder-Coefficient-Functional`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** Diogo Gomes and Melih Üçer, *Existence and Structure for First-Order Time-Dependent Mean-Field Games with Local Couplings* (2026), equation (3.1) (`defA`) and Proposition 3.1 (printed p. 23, `literature/papers/GomesUcer2026/main.tex`, lines 1461–1483).
- **Premises in source:**
  - Open space-time cylinder $Q = (0, T) \times \mathbb{T}^d$ with $T > 0$, $d \ge 1$, and exponents $p = \beta > 1$, $q = \gamma = \alpha\beta' > 1$.
  - In Proposition 3.1, the operator $A$ maps $(\mu, \upsilon)$ to a bounded linear functional on $L^\beta(Q) \times W^{1,\gamma}_{\mathrm{term}=0}(Q)$ given by pairing $(\eta, \nu)$ against volume coefficients $(f, a, b) \in L^{\beta'}(Q) \times L^{\gamma'}(Q) \times L^{\gamma'}(Q; \mathbb{R}^d)$ and initial datum $c = m_0$ paired with the initial trace $\operatorname{tr}_0 \nu$.
- **Mathematical extraction (project lemma / generalization):**
  - Extracting the abstract bounded-functional assembly for arbitrary $d \in \mathbb{N}$, $T > 0$, $1 \le p, q \le \infty$, and arbitrary real coefficients $f \in L^{p'}(\mu_{d,T})$, $a, b_i \in L^{q'}(\mu_{d,T})$, $c \in L^{q'}(m_{\mathbb{T}^d})$ on the full product space $X = L^p(\mu_{d,T}) \times W^{1,q}(Q)$.

## Proof sketch for the `plan.md` section 14 generalization ($d \in \mathbb{N}$, $1 \le p, q \le \infty$, arbitrary coefficients)

For any $1 \le p, q \le \infty$, Hölder's inequality on $(Q, \mu_{d,T})$ gives bounded linear pairings $\eta \mapsto \int_Q f \eta\,d\mu_{d,T}$ on $L^p(\mu_{d,T})$ (since $f \in L^{p'}$) and $w \mapsto \int_Q a w\,d\mu_{d,T}$, $w \mapsto \int_Q b_i w\,d\mu_{d,T}$ on $L^q(\mu_{d,T})$ (since $a, b_i \in L^{q'}$). Composing with the continuous coordinate projections of $L^p(\mu_{d,T}) \times W^{1,q}(Q)$ gives bounded linear functionals for the volume terms. For the boundary term, `initialTrace hT q : W^{1,q}(Q) →L[ℝ] L^q(m_{\mathbb{T}^d})` is bounded linear and agrees with `initialSlice` for $T > 0$, so composing it with the bounded Hölder pairing $w \mapsto \int_{\mathbb{T}^d} c w\,dm_{\mathbb{T}^d}$ ($c \in L^{q'}$) yields a bounded linear functional. Summing the volume functionals and subtracting the boundary functional yields `F ∈ StrongDual ℝ X`, and since all products are integrable, the sum of integrals equals the integral of the sum. Uniqueness of `F` follows directly from extensionality of continuous linear maps. This holds for every $d \in \mathbb{N}$ (including $d = 0$, where the spatial sum is empty) and all $1 \le p, q \le \infty$.

## Binder table

Target declaration: `AnalysisBase.Sobolev.existsUnique_cylinder_coefficient_functional` in `Challenges.AnalysisBase.Sobolev.CylinderDual`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | `ruled` | Generalizes $d \ge 1$ in Gomes–Üçer (2026) to all $d \in \mathbb{N}$ (including $d = 0$) under `plan.md` section 14 (verified by proof sketch above) and uses the hybrid torus/cylinder model (decision D1 in `pending_decisions.md`, ruling R14 of 4 December 2026). |
| `{T : ℝ}`, `(hT : 0 < T)` | `source` | Finite positive time horizon $T > 0$ of $Q = (0, T) \times \mathbb{T}^d$. |
| `{p q : ℝ≥0∞}`, `[Fact (1 ≤ p)]`, `[Fact (1 ≤ q)]` | `ruled` | Generalizes $p = \beta > 1, q = \gamma > 1$ in Gomes–Üçer Prop. 3.1 to all $1 \le p, q \le \infty$ under `plan.md` section 14 ("Exponents", verified by proof sketch above). |
| `(f a : ℝ × UnitAddTorus (Fin d) → ℝ)` | `ruled` | Abstract volume coefficients generalizing $\upsilon_t - H$ and $-\mu$ in Gomes–Üçer eq. (3.1), under `plan.md` section 7 ("Restricted statements and project lemmas") and section 14 (verified by proof sketch above). |
| `(b : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)` | `ruled` | Abstract spatial-gradient coefficients generalizing $\mu D_p H$ in Gomes–Üçer eq. (3.1), under `plan.md` section 7 and section 14. |
| `(c : UnitAddTorus (Fin d) → ℝ)` | `ruled` | Abstract initial-trace coefficient generalizing $m_0 \in C(\mathbb{T}^d; \mathbb{R}^+_0)$ in Gomes–Üçer eq. (3.1), under `plan.md` section 7 and section 14. |
| `(hf : MemLp f (ENNReal.conjExponent p) (cylinderMeasure d T))` | `source` | Dual-exponent integrability $f \in L^{p'}(\mu_{d,T})$ from Proposition 3.1. |
| `(ha : MemLp a (ENNReal.conjExponent q) (cylinderMeasure d T))` | `source` | Dual-exponent integrability $a \in L^{q'}(\mu_{d,T})$ from Proposition 3.1. |
| `(hb : ∀ i, MemLp (b i) (ENNReal.conjExponent q) (cylinderMeasure d T))` | `source` | Dual-exponent integrability $b_i \in L^{q'}(\mu_{d,T})$ from Proposition 3.1. |
| `(hc : MemLp c (ENNReal.conjExponent q) (torusMeasure d))` | `ruled` | Weakens $m_0 \in C(\mathbb{T}^d; \mathbb{R}^+_0)$ to $c \in L^{q'}(m_{\mathbb{T}^d})$ under `plan.md` section 14 (verified by proof sketch above). |

## Theorem verdicts (constants and witnesses)

- The conclusion is `∃! F : StrongDual ℝ (CylinderLp d T p × SobolevGraph d T q), ...`: `F` is uniquely determined by the prescribed coefficients `f, a, b, c`, matching the note's statement.

## Source vs. note vs. Lean

- **Source against note:** Transparently explains that this extracts the bounded-functional assembly from Gomes–Üçer eq. (3.1) and Prop. 3.1 at full abstract generality, listing every difference from the paper.
- **Note against Lean:** `existsUnique_cylinder_coefficient_functional` matches the note's Statement and `Challenges.AnalysisBase.Sobolev.CylinderDual` verbatim.
- **Vacuity and junk values:** Non-vacuous (e.g., `f = a = b = c = 0`, `F = 0`, or constant `1`). By Hölder's inequality, all four products are genuinely integrable, so Bochner integrals never hit the non-integrable junk value `0`; `initialSlice ν` is in `SpatialLp d q` for all `ν` when `T > 0`.

## Mechanical warnings

`mfg.py coherence` reports `1017 notes, 0 problems` and no warnings for `Cylinder-Coefficient-Functional`.
