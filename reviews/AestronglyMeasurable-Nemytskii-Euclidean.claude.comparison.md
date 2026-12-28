# Fidelity comparison: AestronglyMeasurable-Nemytskii-Euclidean

Auditor: claude (Anthropic family), 2026-11-27. Re-audit of the note as corrected in commit e58bc535.

Verdict: PASS. A project lemma, tagged `project-lemma`, whose Fidelity section says plainly that no source prints it; the vector-valued a.e. Carathéodory composition is true for an arbitrary topological parameter space and an arbitrary measure (sketch below), and Lean and challenge agree.

## Source premises, written before reading the Lean

Source checked: Gomes–Üçer, `literature/papers/GomesUcer2026/main.tex`, lines 1477-1497. The paper integrates H(t,x,Dυ,μ) and μ D_pH(t,x,Dυ,μ) · Dν over Q, with υ in W^{1,γ}(Q) and μ in L^β(Q), relying on the Carathéodory structure of line 206 (H measurable, continuous in (p,m) for a.e. (t,x)). Measurability of the compositions is used tacitly; no lemma is printed.

## Note against Lean

Statement: (Ω, μ) any measure space, P a topological space, F : Ω × P → ℝ^d, each z ↦ F(z,v) a.e. strongly measurable, F(z,·) continuous for a.e. z, u : Ω → P a.e. strongly measurable; then z ↦ F(z,u(z)) is a.e. strongly measurable. Lean `AnalysisBase.Lp.aestronglyMeasurable_nemytskii_euclidean` and the challenge: `hmeas : ∀ v, AEStronglyMeasurable (fun z => F z v) μ`, `hcont : ∀ᵐ z ∂μ, Continuous (F z)`, `hu : AEStronglyMeasurable u μ`. Identical.

## Own proof sketch (project lemma)

u agrees a.e. with a strongly measurable g, a pointwise limit of simple functions g_k : Ω → P. Each z ↦ F(z, g_k(z)) = Σ_j 1_{A_jk}(z) F(z, c_jk) over the finitely many values c_jk on measurable pieces A_jk, so it is a.e. strongly measurable. For a.e. z, F(z,·) is continuous and g_k(z) → g(z) = u(z), so F(z,g_k(z)) → F(z,u(z)). An a.e. limit of a.e. strongly measurable maps into the metrizable ℝ^d is a.e. strongly measurable. No separability of P and no finiteness of μ is needed, because strong measurability already supplies the simple approximants. True.

## Table of binders

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Ω, MeasurableSpace Ω, μ | ruled | General measure space for the cylinder Q; project lemma, plan.md section 7 restricted-statements and project-lemma ruling decided 22 November 2026; sketch above |
| P, TopologicalSpace P | ruled | General parameter space for ℝ^d × [0,∞); project lemma, plan.md section 7 ruling decided 22 November 2026 |
| d : ℕ | standing | The paper's dimension |
| F | source | Carathéodory integrand, e.g. D_pH (line 206) |
| hmeas | ruled | Measurable parameter sections, supplied for the paper by AestronglyMeasurable-Sections-Nonnegative-Density; project lemma, plan.md section 7 ruling decided 22 November 2026 |
| hcont | source | a.e. continuity in (p,m), line 206 |
| u, hu | source | The measurable argument (Dυ, μ) of lines 1477-1497 |
| conclusion | ruled | Not printed; project lemma, plan.md section 7 ruling decided 22 November 2026; true by the sketch above |

## Constants and witnesses

None.

## Traps and checks

- Vector-valued target: ℝ^d, finite-dimensional, so no assumptions on the target are missing.
- Junk values: none. Vacuity: satisfiable (F constant).
- Readability: clear.
