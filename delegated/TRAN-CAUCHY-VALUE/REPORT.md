# Report: TRAN-CAUCHY-VALUE

## Summary

Definition 2.22 (`chapter2-HJ.tex`, lines 750–754) and Theorem 2.24 (`CauchyDPP`, `chapter2-HJ.tex`, lines 764–770; proof lines 774–814) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, have been stated in `docs/proposals/TRAN-CAUCHY-VALUE.md` and proved in `lean/PDEBase/Control/CauchyValue.lean` (namespace `PDEBase.Control`), with no `sorry`, no extra axioms, and no metaprogramming.

## What was stated and proved

In `lean/PDEBase/Control/CauchyValue.lean` (matching the exact signatures in `docs/proposals/TRAN-CAUCHY-VALUE.md`):

1. `cauchyAdmissible_zero`: the zero velocity is always `CauchyAdmissible L x t 0`, establishing nonemptiness of the admissible set.
2. `cauchyValue_bddBelow` and `cauchyValue_le_action`: for `t ≥ 0` and bounded-below `L` (`∀ z v, cL ≤ L z v`) and `u₀` (`∀ z, m₀ ≤ u₀ z`), the admissible action set is bounded below by `cL * t + m₀` (so `sInf` is not a junk value), and `cauchyValue L u₀ x t ≤ cauchyAction L u₀ x t ω` for every admissible `ω`.
3. `cauchyValue_zero`: `cauchyValue L u₀ x 0 = u₀ x` (used implicitly in Tran's proof where he writes `u(γ(0), 0)` for `u₀(γ(0))`).
4. `cauchyAction_split`: splitting an admissible velocity `ω` on `[0, t]` at `s ∈ [0, t]` produces an admissible velocity on `[0, s]` ending at `path x t ω s` and splits the action into `∫_s^t L(γ, ω) + cauchyAction L u₀ (path x t ω s) s ω`.
5. `cauchyAction_concat`: concatenating an admissible velocity `ω₁` on `[0, s]` ending at `path x t ω₂ s` with an admissible velocity `ω₂` on `[0, t]` ending at `x` yields an admissible velocity on `[0, t]` whose action equals `∫_s^t L(path x t ω₂, ω₂) + cauchyAction L u₀ (path x t ω₂ s) s ω₁`.
6. `cauchyValue_dpp` (Theorem 2.24, `CauchyDPP`, `chapter2-HJ.tex`, lines 764–770): for all `x ∈ ℝⁿ` and `0 ≤ s ≤ t`,
   `cauchyValue L u₀ x t = sInf {r | ∃ ω, CauchyAdmissible L x t ω ∧ r = (∫ τ in s..t, L (path x t ω τ) (ω τ)) + cauchyValue L u₀ (path x t ω s) s}`.

## New definitions needing owner approval

Three new definitions are introduced in `lean/PDEBase/Control/CauchyValue.lean` (none under `Spec/` or `Interface/`):

1. `PDEBase.Control.CauchyAdmissible`: `IntervalIntegrable ω volume 0 t ∧ IntervalIntegrable (fun r => L (path x t ω r) (ω r)) volume 0 t`.
2. `PDEBase.Control.cauchyAction`: `(∫ r in (0 : ℝ)..t, L (path x t ω r) (ω r)) + u₀ (path x t ω 0)`.
3. `PDEBase.Control.cauchyValue`: `sInf {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n), CauchyAdmissible L x t ω ∧ r = cauchyAction L u₀ x t ω}`.

## What Mathlib and the library already had

- `PDEBase.Control.ActionValueBasics`: already defines `PDEBase.Control.path x t ω r := x + ∫ σ in t..r, ω σ`, which we reuse directly (for `r ∈ [0, t]`, `path x t ω t = x` and `path x t ω` is the absolutely continuous path with velocity `ω` ending at `x`).
- `PDEBase.Control.value` (`ActionValueBasics.lean`) and `PDEBase.Control.value_dpp` (`DynamicProgramming.lean`): require `IsTonelli` (power growth `a ‖v‖^r - b ≤ L ≤ B(1 + ‖v‖^r)` for `r > 1`, Lipschitz in `x`), `L^r` velocities, and a Lipschitz terminal cost `g`. Because Tran's setting has only a superlinear Lagrangian (such as `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian`, which is bounded below by Lemma 2.20 via `lagrangianOfHamiltonian_uniform_superlinear`), `L¹` velocities, and a bounded-below initial cost `u₀`, `cauchyValue_dpp` cannot be reduced to `value_dpp` and is proved directly by Tran's path-concatenation argument.
- Mathlib: `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_symm`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.congr`, `IntervalIntegrable.trans`, `csInf_le`, `le_csInf`, `csInf_singleton`.

## Deviations from the book's proof

None in mathematical substance; `cauchyValue_dpp` follows Tran's proof (`chapter2-HJ.tex`, lines 774–814) directly:
- Direction `LHS ≤ RHS` (lines 775–798): concatenate any admissible `ω₁` on `[0, s]` ending at `path x t ω₂ s` with `ω₂` on `[s, t]`, apply `cauchyValue_le_action`, take the infimum over `ω₁`, and then over `ω₂`.
- Direction `RHS ≤ LHS` (lines 801–813): split any admissible `ω` on `[0, t]` at `s`, bound the `[0, s]` action below by `cauchyValue L u₀ (path x t ω s) s`, and take the infimum over `ω`.

Formalization note on integrability of `L(γ, γ')`:
- For a superlinear Lagrangian `L` and a general `ω ∈ L¹([0, t])`, `r ↦ L(γ(r), ω(r))` may fail to be integrable (extended integral `+∞`). In Lean, Bochner `∫` returns `0` for non-integrable integrands, which would corrupt the infimum. `CauchyAdmissible` therefore includes `IntervalIntegrable (fun r => L (path x t ω r) (ω r)) volume 0 t`, which matches the extended-real infimum over `γ' ∈ L¹([0, t])` because paths with infinite action do not affect `inf`.
- `cauchyValue_dpp` holds for all `0 ≤ s ≤ t` (including `t = 0`, where `s = 0`), slightly generalizing `t > 0` in the statement of Theorem 2.24.

## Misprints found

Two minor typographical misprints in the proof of Theorem 2.24 (`chapter2-HJ.tex`):
1. `chapter2-HJ.tex`, line 801: prints `$\gamma(\cdot)\in L^1([0,t])$`; meant `$\gamma'(\cdot)\in L^1([0,t])$` (the derivative is in `L¹`, as in Definition 2.22 and Theorem 2.24). Our formalization uses `IntervalIntegrable ω volume 0 t` (i.e. `γ' ∈ L¹([0, t])`).
2. `chapter2-HJ.tex`, line 806: prints `\int_0^s L(\gamma_1(r),\gamma_1'(r))\;r`; meant `dr` (missing `d` before `r`).

## What is left / uncertainties

Nothing is left unproved for this packet.

## Verification

- `lake build PDEBase.Control.CauchyValue check_axioms`: succeeded with zero errors and zero style warnings.
- `lake exe check_axioms PDEBase.Control.CauchyValue`: `check_axioms: OK (76 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (17065 declarations in 726 modules)`, `check_axioms: OK (13464 declarations)`, `coherence: 986 notes, 0 problems`; the pre-existing `status_edition` LaTeX Unicode warning in `Fokker-Planck-Mass-Conservation.tex` is unrelated to this packet).
