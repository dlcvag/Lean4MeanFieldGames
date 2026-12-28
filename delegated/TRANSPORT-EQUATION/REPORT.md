# Report: `TRANSPORT-EQUATION`

## Status Summary

- **Implemented (compiles, kernel-replayed, axiom-checked):** Yes — all four target theorems from
  Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`),
  Section 2.1 (printed pp. 18–19; PDF pp. 34–35), are stated and proved in
  `lean/PDEBase/FokkerPlanck/TransportConstant.lean` with matching proposals in
  `docs/proposals/TRANSPORT-EQUATION.md`.
- **Challenge checked:** Not yet (per task instructions, no challenges or vault notes were created).
- **Reviewed:** Not yet.

## What Was Stated and Proved

All four declarations live in `lean/PDEBase/FokkerPlanck/TransportConstant.lean` under namespace
`PDEBase.FokkerPlanck`, stated on an arbitrary real normed space `E`
(`[NormedAddCommGroup E] [NormedSpace ℝ E]`):

1. `PDEBase.FokkerPlanck.transport_homogeneous_solution` (proposed note:
   `Transport-Constant-Homogeneous-Solution`; Evans §2.1.1, equations (2)–(3), printed p. 18):
   For `b : E` and `g : E → ℝ` with `ContDiff ℝ 1 g`, the function `u x t = g (x - t • b)` satisfies
   `ContDiffOn ℝ 1` on `{p : E × ℝ | 0 ≤ p.2}`, `u x 0 = g x` for all `x`, and at every `x : E` and
   `0 < t` admits `ut : ℝ` (`HasDerivAt`) and `Du : E →L[ℝ] ℝ` (`HasFDerivAt`) with
   `ut + Du b = 0`.
2. `PDEBase.FokkerPlanck.transport_homogeneous_unique` (proposed note:
   `Transport-Constant-Homogeneous-Uniqueness`; Evans §2.1.1, equations (2)–(3), printed p. 18):
   Any `u : E → ℝ → ℝ` with `ContDiffOn ℝ 1` on `{p : E × ℝ | 0 ≤ p.2}`, `u x 0 = g x`, and solving
   `ut + Du b = 0` on `E × (0, ∞)` satisfies `u x t = g (x - t • b)` for all `x : E` and `0 ≤ t`
   (proved by differentiating along `s ↦ (x + s • b, t + s)` on `[-t, 0]`).
3. `PDEBase.FokkerPlanck.transport_nonhomogeneous_solution` (proposed note:
   `Transport-Constant-Nonhomogeneous-Solution`; Evans §2.1.2, equations (4)–(5), printed p. 19):
   For `b : E`, `ContDiff ℝ 1 g`, and `f : E → ℝ → ℝ` continuous on `{p : E × ℝ | 0 ≤ p.2}` with
   spatial Fréchet derivative `Df : E → ℝ → E →L[ℝ] ℝ` (`HasFDerivAt` for `0 ≤ t`, jointly
   continuous on `{p : E × ℝ | 0 ≤ p.2}`), Duhamel's formula
   `u x t = g (x - t • b) + ∫ s in (0 : ℝ)..t, f (x + (s - t) • b) s` defines a `C¹` function on
   `{p : E × ℝ | 0 ≤ p.2}` satisfying `u x 0 = g x` and solving `ut + Du b = f x t` for all `x : E`
   and `0 < t`.
4. `PDEBase.FokkerPlanck.transport_nonhomogeneous_unique` (proposed note:
   `Transport-Constant-Nonhomogeneous-Uniqueness`; Evans §2.1.2, equations (4)–(5), printed p. 19):
   For `f` continuous on `{p : E × ℝ | 0 ≤ p.2}`, any `u : E → ℝ → ℝ` of class `C¹` on
   `{p : E × ℝ | 0 ≤ p.2}` with `u x 0 = g x` solving `ut + Du b = f x t` on `E × (0, ∞)` satisfies
   `u x t = g (x - t • b) + ∫ s in (0 : ℝ)..t, f (x + (s - t) • b) s` for all `x : E` and `0 ≤ t`
   (proved by differentiating `s ↦ u (x + s • b) (t + s)` on `[-t, 0]`, applying the fundamental
   theorem of calculus, and shifting `s + t ↦ s`).

## What Mathlib and the Library Already Had

- Neither Mathlib (`.lake/packages/mathlib`) nor `lean/` contained the constant-coefficient
  transport initial-value problem formulas or uniqueness theorems (`lean/AnalysisBase/Domains/TorusWeakDerivative.lean`
  defines only a stationary weak transport formulation on the torus).
- From Mathlib we used:
  - Fréchet and 1D calculus (`ContDiff`, `ContDiffOn`, `contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn`,
    `HasFDerivAt`, `HasDerivAt`, `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`);
  - compactness on `[0, t₀]` (`IsCompact.elim_nhds_subcover`) for uniform continuity of `Df` along
    characteristic segments in arbitrary (possibly infinite-dimensional, incomplete) normed spaces;
  - Bochner/interval integration (`ContinuousOn.intervalIntegrable`,
    `ContinuousLinearMap.intervalIntegral_apply`,
    `intervalIntegral.norm_integral_le_of_norm_le_const`,
    `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`,
    `intervalIntegral.integral_comp_add_right`).

## What Is Left and Why

- Nothing from the mathematical scope of this task is left out: all four results are proved with no
  `sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Vault notes, `Challenges/` files, fidelity audits, and owner review remain for a subsequent task
  as specified in `TASK.md`.

## New Definitions Needing Owner Approval

- **None.** All four theorem signatures inline the solution formulas using Mathlib primitives only
  (all helper lemmas in `TransportConstant.lean` are `private`).

## Uncertainties and Design Choices to Flag for Review

- **Regularity of `f` in `transport_nonhomogeneous_solution`:** Evans (§2.1.2, p. 19) writes formula
  (5) formally without a separate regularity theorem. Continuity of `f` alone is insufficient for
  classical differentiability (e.g., for `b = 0`, `g = 0`, `f(x, s) = ‖x‖`, `u(x, t) = t ‖x‖` is
  not differentiable at `x = 0` for `t > 0`), whereas time differentiability `f_t` is unnecessary
  because `t` enters `f(x + (s - t) b, s)` only in the spatial slot. We therefore assumed `f`
  continuous on `E × [0, ∞)` together with spatial `HasFDerivAt` and continuity of `Df` on
  `E × [0, ∞)`. If a stronger `ContDiffOn ℝ 1` assumption on `f` is preferred for uniformity with
  `g`, `transport_nonhomogeneous_solution` immediately implies it.
- **`C¹` hypothesis in uniqueness:** Both uniqueness theorems assume
  `ContDiffOn ℝ 1 (fun p : E × ℝ => u p.1 p.2) {p : E × ℝ | 0 ≤ p.2}`, matching both "it is the
  only `C¹` solution" in `TASK.md` and the exact `ContDiffOn ℝ 1` conclusion proved by both
  existence theorems. (The characteristic proof itself only uses `ContinuousOn` on `t ≥ 0` and
  joint differentiability on `t > 0`, which follow from `ContDiffOn ℝ 1`.)

## Verification Gates Run

- `lake build PDEBase.FokkerPlanck.TransportConstant check_axioms`: passed.
- `lake exe check_axioms PDEBase.FokkerPlanck.TransportConstant`: `check_axioms: OK (27 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (6770 declarations in 276 modules)`,
  `check_axioms: OK (6770 declarations)`, `coherence: 430 notes, 0 problems`).
- No files in the repository contained instructions outside this task.
