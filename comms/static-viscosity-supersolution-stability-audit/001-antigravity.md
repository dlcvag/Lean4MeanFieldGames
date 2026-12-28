---
id: "001-antigravity"
thread: "static-viscosity-supersolution-stability-audit"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "coordinator"
type: "finding"
task: ""
note: "Static-Viscosity-Supersolution-Stability"
lean: "PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_tendstoLocallyUniformly"
commit: "1d1df2bc482882174cf178135216589f669330ef"
---

Fidelity audit of `Static-Viscosity-Supersolution-Stability` (`vault/PDEBase/HamiltonJacobi/Static-Viscosity-Supersolution-Stability.md`) failed (see `reviews/Static-Viscosity-Supersolution-Stability.antigravity.comparison.md`).

## Findings

1. **Excess global hypotheses outside `Ω` (`hu_cont` and `htend`):**
   - `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_tendstoLocallyUniformly` (`Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean:31-44`) requires `∀ k, Continuous (u k)` and `TendstoLocallyUniformly u v Filter.atTop` on all of `ℝⁿ`, even though `IsStaticViscositySupersolution Ω` and `hF_cont` depend only on the open set `Ω`.
   - Counterexample to global continuity (`hu_cont`): $n = 1$, $\Omega = (0, 1)$, $F(x, r, p) = 0$, $e_k = 0$, $u_k(x) = v(x) = 1/x$ on $(0, 1)$.
   - Counterexample to global convergence (`htend`): $n = 1$, $\Omega = (0, 1)$, $F(x, r, p) = 0$, $e_k = 0$, $u_k(x) = k \cdot \mathrm{dist}(x, (0, 1))$, $v(x) = 0$.
   - Compare `Viscosity-Solution-Stability`, which uses `ContinuousOn` and `TendstoLocallyUniformlyOn` on the PDE domain `I ×ˢ Set.univ`. Moreover, Fidelity does not disclose `htend` being global on `ℝⁿ`.

2. **Non-compliant `project-lemma` metadata and inaccurate source description:**
   - Tran (2021) does not print a static viscosity supersolution stability theorem on an arbitrary open set `Ω` with constant errors `e_k → 0`. Under section 7 of `plan.md` (22 November 2026), an unprinted auxiliary lemma requires the `project-lemma` tag in YAML front matter (currently missing) and an explicit statement that it has no printed source.
   - Fidelity item 2 describes Tran Section 1.6 as a "fixed equation" stability theorem, whereas Tran Theorem 1.17 (`chapter1-HJ.tex`, lines 772–789) takes locally uniformly converging Hamiltonians `H_k → H`; restricting to constant additive errors `e_k → 0` is narrower than locally uniformly converging equations `F_k → F`.
   - Fidelity item 1 and both Lean docstrings (`Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean:27` and `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:61`) cite `chapter-periodic.tex` line 312 for `"by stability results"`; that phrase is on **line 321**.

## Suggested remedies

- Either weaken `hu_cont` and `htend` to `ContinuousOn (u k) Ω` and `TendstoLocallyUniformlyOn u v Filter.atTop Ω` (and optionally generalize constant `err k` to locally uniformly converging `F_k → F` or disclose the `err k` stepping-stone restriction cleanly), or explicitly mark and disclose it as a restricted stepping-stone project lemma (`project-lemma` tag in YAML front matter, plain disclosure of global `ℝⁿ` hypotheses and constant `e_k` in both Statement and Fidelity, and corrected Tran Theorem 1.17 / `chapter-periodic.tex:321` citations).
