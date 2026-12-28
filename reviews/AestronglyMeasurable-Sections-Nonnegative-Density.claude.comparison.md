# Fidelity comparison: AestronglyMeasurable-Sections-Nonnegative-Density

Auditor: claude (Anthropic family), 2026-11-27. Re-audit of the note as corrected in commit e58bc535.

Verdict: PASS. A project lemma, tagged `project-lemma`, whose Fidelity section says plainly that no source prints it; recovering every section, including density 0, from joint measurability and a.e. continuity is true for s-finite μ and the stated full-support parameter measure (sketch below); Lean and challenge agree.

## Source premises, written before reading the Lean

Source checked: Gomes–Üçer, `literature/papers/GomesUcer2026/main.tex`, line 206 (Problem prob.mfg): Q = (0,T) × 𝕋^d, H : Q × ℝ^d × ℝ^+_0 → ℝ is Lebesgue measurable, and (p,m) ↦ H(t,x,p,m) is continuous on ℝ^d × ℝ^+_0 for a.e. (t,x). Q has finite measure. The paper does not state that each section (t,x) ↦ H(t,x,p,m) is measurable, nor prove it; later lines use it tacitly. No printed lemma.

## Note against Lean

Statement: μ s-finite on Ω, P = ℝ^d × [0,∞) with ν = Lebesgue on ℝ^d times Lebesgue on [0,∞); H : Ω × P → ℝ a.e. strongly measurable for μ ⊗ ν; H(z,·) continuous on P for μ-a.e. z. Then for every v in P, z ↦ H(z,v) is a.e. strongly measurable. Lean `AnalysisBase.Lp.aestronglyMeasurable_sections_nonnegative_density` and challenge: `[SFinite μ]`, `H : Ω → EuclideanSpace ℝ (Fin d) × ℝ≥0 → ℝ`, joint `AEStronglyMeasurable` for `μ.prod (volume.prod (Measure.comap (fun m : ℝ≥0 => (m : ℝ)) volume))`, `hcont : ∀ᵐ z ∂μ, Continuous (H z)`. Identical. The comap is Lebesgue measure on [0,∞) transported to ℝ≥0 (the coercion is a measurable embedding onto a closed set), as the note says.

## Own proof sketch (project lemma)

H = G μ⊗ν-a.e. with G strongly measurable. ν is σ-finite and μ is s-finite, so by Fubini (via the product swap) for ν-a.e. v the section H(·,v) equals G(·,v) μ-a.e., and G(·,v) is strongly measurable. So the set S of good parameters has ν-null complement. ν charges every nonempty open subset of P (an open set near a point with m = 0 contains a box B × [0,ε), of positive measure), so S is dense in P. Given any v, take v_k in S with v_k → v. For μ-a.e. z, H(z,·) is continuous, so H(z,v_k) → H(z,v); an a.e. limit of a.e. strongly measurable real functions is a.e. strongly measurable. True, including at m = 0, and for d = 0.

## Table of binders

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Ω, MeasurableSpace Ω, μ | ruled | General measure space for the cylinder Q; project lemma, plan.md section 7 restricted-statements and project-lemma ruling decided 22 November 2026; sketch above |
| SFinite μ | ruled | Needed for Fubini; the paper's Q has finite measure, so it is satisfied there; project lemma, plan.md section 7 ruling decided 22 November 2026 |
| d : ℕ | standing | The paper's dimension |
| H | source | The paper's Hamiltonian, line 206 |
| parameter measure: Lebesgue on ℝ^d times Lebesgue on [0,∞) | standing | The paper's Lebesgue measurability convention on Q × ℝ^d × ℝ^+_0 |
| hmeas : H jointly a.e. strongly measurable | source | "H is Lebesgue measurable", line 206 |
| hcont : H(z,·) continuous for a.e. z | source | Continuity in (p,m) for a.e. (t,x), line 206 |
| v | ruled | Arbitrary parameter including m = 0; project lemma, plan.md section 7 ruling decided 22 November 2026 |
| conclusion | ruled | Not printed; project lemma, plan.md section 7 ruling decided 22 November 2026; true by the sketch above |

## Constants and witnesses

None.

## Traps and checks

- Junk: `Measure.comap` would be 0 if the map were not injective with measurable images; the coercion ℝ≥0 → ℝ is injective with measurable images, so the measure is genuine Lebesgue measure on [0,∞). No integrals or division.
- Vacuity: satisfiable (H continuous jointly).
- Readability: clear; the Statement explains s-finiteness.
