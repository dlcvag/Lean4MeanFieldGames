# Inner-Norm-Rpow-Smul-Sub-Nonneg: Claude comparison

Verdict: PASS. The Lean states that the γ-power map x ↦ ‖x‖^{γ-2} x is monotone on a real inner product space, for every γ > 1. This is the pointwise (integrand) form of what Gomes-Üçer state at lines 1517-1519: the regularization term is the Gâteaux derivative of a convex functional, and so defines a monotone operator. It is true at the origin as well (sketch below), and the junk value of `rpow` at 0 never matters, because it multiplies the zero vector. One remark, which does not fail the audit: the Fidelity section refers to internal planning labels ("the plan", "deliverable P3", "point 5 of the owner notes").

## Premises (from the source)

Source: D. Gomes and T. Üçer, `literature/papers/GomesUcer2026/main.tex`, (defAepsi) at lines 1505-1510, and the proof of `prop:regularized-solutions` at lines 1515-1520.

- Setting: γ = αβ' with α > 1 and β > 1, so γ > 1. The vectors are Dυ in R^d and the scalars are υ_t in R.
- Statement printed (lines 1517-1519): the term ε∫(|Dυ|^{γ-2} Dυ · Dν + |υ_t|^{γ-2} υ_t ν_t) is the Gâteaux derivative of the convex functional υ ↦ (1/γ)∫(|Dυ|^γ + |υ_t|^γ). "Therefore, the regularization term defines a monotone operator in the υ-component." Written out, for all υ_1, υ_2: ∫[(|Dυ_1|^{γ-2} Dυ_1 - |Dυ_2|^{γ-2} Dυ_2) · (Dυ_1 - Dυ_2) + (same with υ_t)] >= 0.
- The pointwise inequality ⟨|p|^{γ-2} p - |q|^{γ-2} q, p - q⟩ >= 0 in R^d and in R is the integrand of this, and it is the standard reason the integral is nonnegative (monotonicity of the gradient of the convex function |p|^γ / γ).

## Comparison with the note and the Lean

Lean (`lean/AnalysisBase/Convex/GammaPower.lean`, line 62) and challenge (`Challenges/AnalysisBase/Convex/GammaPower.lean`, line 33) are the same: `(hγ : 1 < γ) (x y : E) : 0 ≤ inner ℝ (‖x‖ ^ (γ - 2) • x - ‖y‖ ^ (γ - 2) • y) (x - y)`.

- Pointwise against integrated: the pointwise inequality implies the paper's integrated monotonicity at once. Conversely, the paper's operator monotonicity, localized at Lebesgue points, gives back the pointwise inequality. So the note states the paper's monotonicity in its pointwise form, and does not cite the paper for something it doesn't say. The Fidelity section says the paper deduces monotonicity from the convex energy, and that the note isolates the same pointwise inequality.
- Junk values: `‖0‖ ^ (γ - 2)` is a junk value when γ < 2, but it multiplies 0, so the vector is 0. The note says this.
- Generality: a real inner product space covers both R^d (gradients) and R (time derivatives). That is a generalization justified by plan.md section 14 and the sketch below.
- Note against Lean: the Statement matches.
- Vacuity: there are no hypotheses beyond γ > 1.

Proof sketch. Write a = ‖x‖ and b = ‖y‖. Expanding gives a^γ + b^γ - a^{γ-2}⟨x, y⟩ - b^{γ-2}⟨y, x⟩. By Cauchy-Schwarz, this is at least a^γ + b^γ - a^{γ-1} b - b^{γ-1} a = (a^{γ-1} - b^{γ-1})(a - b) >= 0, since t ↦ t^{γ-1} is increasing on [0, ∞) for γ > 1. If a = 0 or b = 0, the corresponding term is 0 and the same bound holds.

| Binder or hypothesis | Classification | Why |
|---|---|---|
| `E : Type*` with `NormedAddCommGroup E`, `InnerProductSpace ℝ E` | ruled | plan.md section 14: a generalization of the paper's R^d and R, true by the proof sketch above |
| `γ : ℝ`, `hγ : 1 < γ` | standing | γ = αβ' with α, β > 1 |
| `x y : E` | source | pointwise values Dυ_1, Dυ_2, or υ_{1,t}, υ_{2,t} |

## Constants and witnesses

None.

## Remark (not a ground for failure)

The Fidelity section cites "the plan", "deliverable P3" of `GU_EARLY_PLAN.md`, and "point 5 of the owner notes". These internal references should be replaced by the mathematical content they stand for: the convention at 0, and γ > 1 allowed.

## Mechanical warnings

None. Only Mathlib definitions are used.
