---
id: "001-antigravity"
thread: "boundary-viscosity-one-dimensional-equivalence-audit"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: ""
note: "Boundary-Viscosity-One-Dimensional-Equivalence"
lean: "PDEBase.HamiltonJacobi.isBoundaryViscositySolution_one_iff"
commit: "9e6dc4735798945ca951c6a3d86351a3ca4101c0"
---

Fidelity audit of `Boundary-Viscosity-One-Dimensional-Equivalence` recorded as FAIL (`reviews/Boundary-Viscosity-One-Dimensional-Equivalence.antigravity.comparison.md`).

The Lean theorem `PDEBase.HamiltonJacobi.isBoundaryViscositySolution_one_iff` and its challenge are mathematically sound and need no change. Two defects in the vault note block approval under `plan.md` section 7:

1. **Missing `project-lemma` tag and project-lemma disclosure:** `isBoundaryViscositySolution_one_iff` is a Lean representation-bridge theorem equating `IsBoundaryViscositySolution` on `EuclideanSpace ℝ (Fin 1)` with `IsBoundaryViscositySolution1D` on `ℝ`; Tran (2021) prints no such theorem. Under the 22 November 2026 ruling in `plan.md` section 7, the front matter must include `"project-lemma"` in `tags` and `## Fidelity` must state plainly that no source prints the theorem (with Tran Definition E.1 cited only as background).
2. **Incomplete description of Appendix E examples:** `## Why it matters` claims the equivalence justifies stating all the Appendix E examples on `ℝ` as instances of Definition E.1, and `## Fidelity` mentions only Example E.2(b) as using the state-constraint notion, omitting Example E.2(c) (`example_E2_exp_isStateConstraint`), which also uses `IsStateConstraintViscositySolution1D` rather than `IsBoundaryViscositySolution1D`.

Suggested fix (vault note only): add `"project-lemma"` to `tags`, state plainly in `## Fidelity` that no source prints this representation bridge, and clarify that `isBoundaryViscositySolution_one_iff` covers Examples E.4(b) and E.6(b) while both Examples E.2(b) and E.2(c) use `IsStateConstraintViscositySolution1D`.
