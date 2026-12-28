# Fidelity comparison: AestronglyMeasurable-Gradient-Sections

Auditor: claude (Anthropic family), 2026-11-27. Re-audit of the note as corrected in commit e58bc535.

Verdict: PASS. A project lemma, tagged `project-lemma`, whose Fidelity section says plainly that no source prints it; the Statement is true (difference-quotient sketch below), derivatives are given by explicit `HasGradientAt` evidence so no `fderiv` junk value enters, and Lean and challenge agree.

## Source premises, written before reading the Lean

Source checked: Gomes–Üçer, `literature/papers/GomesUcer2026/main.tex`, line 206 (Problem prob.mfg): H : Q × ℝ^d × [0,∞) → ℝ is Lebesgue measurable, and for a.e. (t,x) in Q the maps (p,m) ↦ H and (p,m) ↦ D_pH are continuous on ℝ^d × [0,∞). Lines 1477 and 1497 use D_pH(t,x,Dυ,μ) inside integrals, which tacitly needs measurability of z ↦ D_pH(z,p,m). The paper never states that measurability, and prints no lemma deriving it. So the note's result is an unprinted auxiliary lemma.

## Note against Lean

Statement: (Ω, μ) any measure space, M any set, d in ℕ, H : Ω × ℝ^d × M → ℝ, D : Ω × ℝ^d × M → ℝ^d; z ↦ H(z,p,m) a.e. strongly measurable for each p, m; for a.e. z, for all p, m, q ↦ H(z,q,m) has gradient D(z,p,m) at p. Then each z ↦ D(z,p,m) is a.e. strongly measurable. Lean `AnalysisBase.Lp.aestronglyMeasurable_gradient_sections` and the challenge `Challenges/AnalysisBase/Lp/CaratheodoryComposition.lean`: `hmeas : ∀ p m, AEStronglyMeasurable (fun z => H z p m) μ`, `hdiff : ∀ᵐ z ∂μ, ∀ p m, HasGradientAt (fun q => H z q m) (D z p m) p`, conclusion for all p m. Identical (the challenge quantifies p m in the conclusion, the library after the colon; same proposition). `HasGradientAt` on `EuclideanSpace` uses the Euclidean inner product, matching the Statement.

## Own proof sketch (project lemma)

Fix p, m and a coordinate i. For a.e. z, D_i(z,p,m) = lim_k k (H(z, p + e_i/k, m) − H(z,p,m)), by the gradient hypothesis. Each difference quotient is a.e. strongly measurable in z (finite combination of sections), and an a.e. pointwise limit of a.e. strongly measurable real functions is a.e. strongly measurable (metrizable target). The d coordinates assemble into an a.e. strongly measurable map into the finite-dimensional ℝ^d. No measure finiteness and no structure on M is used, since p and m are fixed. d = 0 is trivial. The uniform-in-(p,m) null set in hdiff is stronger than needed but matches the paper's "for a.e. (t,x), continuous in (p,m)" form.

## Table of binders

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Ω, MeasurableSpace Ω, μ | ruled | General measure space in place of the paper's cylinder Q; project lemma, plan.md section 7 restricted-statements and project-lemma ruling decided 22 November 2026; sketch above |
| M : Type | ruled | Parameter set standing for the density m in [0,∞); project lemma, plan.md section 7 ruling decided 22 November 2026 |
| d : ℕ | standing | Space dimension d of the paper |
| H | source | The paper's Hamiltonian (line 206) |
| D | source | The paper's D_pH, given as an explicit field |
| hmeas : sections of H a.e. strongly measurable | ruled | Consequence of the paper's Lebesgue measurability convention (see the companion note AestronglyMeasurable-Sections-Nonnegative-Density); project lemma, plan.md section 7 ruling decided 22 November 2026 |
| hdiff : for a.e. z, for all p, m, gradient D at p | source | The paper's a.e. existence of D_pH (line 206), with D as the witness |
| conclusion: sections of D a.e. strongly measurable | ruled | Not printed; project lemma, plan.md section 7 ruling decided 22 November 2026; true by the sketch above |

## Constants and witnesses

None.

## Traps and checks

- Junk values: none; `HasGradientAt` evidence, no `fderiv` or `gradient` default.
- Vacuity: satisfiable (H = 0, D = 0; or H(z,p,m) = abs(p)^2/2, D = p).
- Readability: clear.
