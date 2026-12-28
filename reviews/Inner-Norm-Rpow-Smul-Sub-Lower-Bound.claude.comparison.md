# Inner-Norm-Rpow-Smul-Sub-Lower-Bound: Claude comparison

Verdict: PASS. The Lean states: for γ > 1 there is C >= 0 such that ½‖x‖^γ - C‖y‖^γ <= ⟨‖x‖^{γ-2}x - ‖y‖^{γ-2}y, x - y⟩ for all x, y in a real inner product space. This is true (sketch below). It implies the inequality Gomes-Üçer print at lines 1542-1544, (|Dυ|^{γ-2}Dυ - |Du_T|^{γ-2}Du_T)·(Dυ - Du_T) >= (1/C)|Dυ|^γ - C when |Du_T| <= C. The note says plainly that it is a generalization of that display, not the paper's exact formula. The constant is chosen before x and y. The junk value of `rpow` at 0 never matters. One remark, which does not fail the audit: the Fidelity section refers to internal planning labels.

## Premises (from the source)

Source: D. Gomes and T. Üçer, `literature/papers/GomesUcer2026/main.tex`, proof of `prop:regularized-solutions`, lines 1540-1545.

- Setting: γ = αβ' > 1. Du_T is bounded, with |Du_T| <= C, because u_T is in C^1(T^d). Dυ is arbitrary in R^d.
- Printed (lines 1542-1544): "since |Du_T| <= C, Young's inequality gives (|Dυ|^{γ-2}Dυ - |Du_T|^{γ-2}Du_T)·(Dυ - Du_T) >= |Dυ|^γ - C|Dυ|^{γ-1} - C|Dυ| >= (1/C)|Dυ|^γ - C."
- Quantification: C depends on γ, d and the bound on Du_T, not on Dυ, and is fixed before the pointwise inequality.

## Comparison with the note and the Lean

Lean (`lean/AnalysisBase/Convex/GammaPower.lean`, line 105) and challenge (`Challenges/AnalysisBase/Convex/GammaPower.lean`, line 40) are the same: `(hγ : 1 < γ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : E, (1/2) * ‖x‖ ^ γ - C * ‖y‖ ^ γ ≤ inner ℝ (‖x‖ ^ (γ - 2) • x - ‖y‖ ^ (γ - 2) • y) (x - y)`.

- Relation to the paper: take x = Dυ and y = Du_T with ‖y‖ <= C_0. The Lean gives ⟨…⟩ >= ½|Dυ|^γ - C C_0^γ, which is the paper's (1/C')|Dυ|^γ - C' with C' = max(2, C C_0^γ). So the paper's display follows, and the base point no longer needs to be bounded. The note says so: "This is the proposed P4 statement, not a claim that the paper displays this exact formula." That is the plain disclosure the ruling asks for, and the generalization is true.
- Constants: C is existential before x and y, and after γ and E. The proof gives C depending only on γ, which is consistent with the paper.
- Junk values: as in the companion notes, ‖0‖^{γ-2} multiplies the zero vector. `‖x‖ ^ γ` is `rpow` of a nonnegative base with γ > 0. No division.
- Note against Lean: the Statement matches, including "C >= 0, chosen before x and y".
- Vacuity: there are no hypotheses beyond γ > 1. C = 0 does not work in general (y large, x = 0), so the existential is meaningful.

Proof sketch. Write a = ‖x‖ and b = ‖y‖. By Cauchy-Schwarz, the pairing is at least a^γ + b^γ - a^{γ-1}b - b^{γ-1}a. Young's inequality with exponents γ/(γ-1) and γ gives a^{γ-1}b <= ¼a^γ + K b^γ and a b^{γ-1} <= ¼a^γ + K b^γ, with K depending only on γ. Hence the pairing is at least ½a^γ + (1 - 2K) b^γ >= ½a^γ - C b^γ with C = max(0, 2K - 1). At a = 0 or b = 0 the same bounds hold.

| Binder or hypothesis | Classification | Why |
|---|---|---|
| `E : Type*` with `NormedAddCommGroup E`, `InnerProductSpace ℝ E` | ruled | plan.md section 14: a generalization of the paper's R^d, true by the proof sketch above |
| `γ : ℝ`, `hγ : 1 < γ` | standing | γ = αβ' with α, β > 1 |
| `C : ℝ`, `0 ≤ C` (existential) | source | the paper's constant C, before Dυ |
| `x : E` | source | Dυ, pointwise |
| `y : E` | ruled | plan.md section 14: the paper's Du_T with ‖Du_T‖ <= C; dropping the bound is a generalization, true by the sketch above |

## Constants and witnesses

C depends only on γ (formally, on γ and E), and is chosen before x and y. The paper's constant also depends on the bound for Du_T, which the homogeneous term C‖y‖^γ absorbs.

## Remark (not a ground for failure)

The Fidelity section refers to "the plan", "deliverable P4" of `GU_EARLY_PLAN.md`, and "points 3 and 5 of the owner notes". It should state their content directly.

## Mechanical warnings

None. Only Mathlib definitions are used.
