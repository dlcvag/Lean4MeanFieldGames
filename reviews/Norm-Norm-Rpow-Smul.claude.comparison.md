# Fidelity comparison: Norm-Norm-Rpow-Smul

Auditor: claude (Anthropic family), 2026-11-27. Re-audit of the note as corrected in commit e58bc535.

Verdict: PASS. A project lemma, tagged `project-lemma`, whose Fidelity section says plainly that no source prints it; the identity ‖ ‖x‖^(γ−2) x ‖ = ‖x‖^(γ−1) for γ > 1 is true, including at x = 0 under the convention the Statement itself states ("both sides are zero at x = 0"); Lean and challenge agree.

## Source premises, written before reading the Lean

Source checked: Gomes–Üçer, `literature/papers/GomesUcer2026/main.tex`, lines 1497-1517. The regularized operator A_ε adds ε ∫_Q (abs(Dυ)^(γ−2) Dυ · Dν + abs(υ_t)^(γ−2) υ_t ν_t), with γ = αβ' > β' > 1 (line 1473), Dυ in ℝ^d and υ_t in ℝ. The proof of Proposition prop:regularized-solutions (lines 1515-1517) says these terms are integrable by Hölder with exponents γ' and γ, which uses, without stating it, that abs(abs(p)^(γ−2) p) = abs(p)^(γ−1). The pointwise identity is not printed as a statement anywhere.

## Note against Lean

Statement: E a real inner product space, γ > 1, x in E; ‖ ‖x‖^(γ−2) x ‖ = ‖x‖^(γ−1); both sides 0 at x = 0. Lean `AnalysisBase.Convex.norm_norm_rpow_smul` and the challenge `Challenges/AnalysisBase/Convex/GammaPower.lean`: `{E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ} (hγ : 1 < γ) (x : E) : ‖‖x‖ ^ (γ - 2) • x‖ = ‖x‖ ^ (γ - 1)`. Identical.

At x = 0 with 1 < γ < 2, the scalar 0^(γ−2) is undefined in ordinary mathematics and is 0 under `Real.rpow`. The Statement does not rely silently on that: it states that the combined expression is zero at the origin, and the Fidelity section says the singular factor is not claimed continuous. With that stated convention (which is also the continuous extension, since ‖x‖^(γ−1) → 0), the Statement reads correctly as mathematics.

## Own proof sketch (project lemma)

x = 0: the left side is the norm of a multiple of 0, so 0; the right side is 0^(γ−1) = 0 since γ − 1 > 0. x ≠ 0: ‖x‖ > 0, ‖c x‖ = abs(c) ‖x‖ with c = ‖x‖^(γ−2) > 0, so the left side is ‖x‖^(γ−2) ‖x‖ = ‖x‖^(γ−1) by rpow_add for positive bases. The hypothesis γ > 1 is needed: at γ = 1, x = 0 gives 0 on the left and 0^0 = 1 on the right. The inner-product structure is not used (true in any normed space), so it restricts nothing that matters for the application (E = ℝ^d or ℝ).

## Table of binders

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, NormedAddCommGroup E, InnerProductSpace ℝ E | ruled | Project lemma, plan.md section 7 restricted-statements and project-lemma ruling decided 22 November 2026; the paper uses ℝ^d and ℝ, an inner product space covers both (plan.md section 14 setting); sketch above |
| γ : ℝ, hγ : 1 < γ | source | The paper's exponent γ = αβ' > 1 (main.tex line 1473) |
| x : E | ruled | Pointwise variable p = Dυ or υ_t; project lemma, plan.md section 7 ruling decided 22 November 2026 |
| conclusion: the identity | ruled | Not printed; project lemma, plan.md section 7 ruling decided 22 November 2026; true by the sketch above |

## Constants and witnesses

None; exact identity.

## Traps and checks

- Junk values: rpow at base 0 with negative exponent is the only one, discussed above; the Statement states the value at 0.
- Vacuity: none.
- Readability: good.
