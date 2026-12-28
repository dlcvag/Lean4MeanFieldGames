# Task Report: `EVANS-EXPLICIT-SOLUTIONS`

## Summary of What Was Stated and Proved

Both explicit similarity/traveling-wave solutions from L. C. Evans, *Partial Differential Equations*, 2nd ed. (2010), Section 4.2, were stated, checked against the PDEs by hand and in Lean 4, and proved with zero `sorry`s and standard axioms only:

1. **`lean/PDEBase/Hyperbolic/KdVSoliton.lean`** (`namespace PDEBase.Hyperbolic`, Evans §4.2.1.b, printed pp. 178–180):
   - `kdvSoliton`: the traveling-wave soliton profile
     `u(x, t) = (σ / 2) * (Real.cosh (Real.sqrt σ / 2 * (x - σ * t - c)))⁻¹ ^ 2`.
   - `kdvSoliton_contDiff`: `ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => kdvSoliton σ c p.1 p.2)`, certifying $C^\infty$ smoothness on all of `ℝ × ℝ` and ensuring all spatial and temporal partial derivatives exist everywhere.
   - `kdvSoliton_kdv_eq`: for `σ > 0` and `c, x, t : ℝ`, `kdvSoliton σ c` solves the Korteweg–de Vries equation `u_t + 6 u u_x + u_{xxx} = 0` (`deriv` in `t` and `x`, `iteratedDeriv 3` in `x`) on all of `ℝ × ℝ`.

2. **`lean/PDEBase/Parabolic/Barenblatt.lean`** (`namespace PDEBase.Parabolic`, Evans §4.2.2, Example, printed pp. 185–187):
   - `barenblattAlpha`, `barenblattBeta`, `barenblatt`: the scaling exponents `α = n / (n * (γ - 1) + 2)` and `β = 1 / (n * (γ - 1) + 2)` (eq. (36)) and the Barenblatt–Kompaneetz–Zeldovich profile `u(x, t)` on `EuclideanSpace ℝ (Fin n) × ℝ` (eq. (35)).
   - `barenblatt_zero_pos` and `isOpen_barenblatt_pos`: openness of the spacetime positivity cone `{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2 ∧ 0 < barenblatt γ b p.1 p.2}` for `γ > 1`, and non-emptiness (`0 < barenblatt γ b 0 t`) whenever `b > 0` and `t > 0`.
   - `hasFDerivAt_barenblatt_rpow`: on the open positivity set, `y ↦ barenblatt γ b y t ^ γ` has spatial Fréchet derivative `(-barenblattBeta n γ / t * barenblatt γ b x t) • innerSL ℝ x` at `x`.
   - `barenblatt_porous_medium_eq`: at every `(x, t)` with `t > 0` and `0 < barenblatt γ b x t` (for `γ > 1`), `y ↦ barenblatt γ b y t ^ γ` is `ContDiffAt ℝ 2` at `x` (so Mathlib's Laplacian `Δ` is classical and non-vacuous), `z ↦ barenblatt γ b z.1 z.2` satisfies `HasFDerivAt` at `(x, t)` with spatial gradient `du` and time derivative `ut`, and `ut - Δ (fun y => barenblatt γ b y t ^ γ) x = 0`.
   - `hasCompactSupport_barenblatt`: for every `γ > 1`, `b : ℝ`, and `t > 0`, `HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) => barenblatt γ b x t)`.

3. **`docs/proposals/EVANS-EXPLICIT-SOLUTIONS.md`**:
   - Proposed note names, readable mathematical statements, verification of Evans's constants, representation notes (including non-classicality of Barenblatt's profile across the free boundary), and exact character-for-character Lean signatures.

---

## Check of Constants and Signs in Evans (2nd ed., 2010)

- **Section 4.2.1.b (KdV soliton, printed pp. 178–180):** All signs and numerical constants in Evans's 2nd edition (`u_t + 6 u u_x + u_{xxx} = 0` and `u(x, t) = (σ / 2) sech²((√σ / 2)(x - σ t - c))` for `σ > 0`) are exact and satisfy the PDE on all of `ℝ × ℝ`.
- **Section 4.2.2 (Porous medium equation & Barenblatt's solution, printed pp. 185–187):** All exponents and coefficients in Evans's 2nd edition eqs. (35)–(36) (`α = n / (n(γ - 1) + 2)`, `β = 1 / (n(γ - 1) + 2)`, and quadratic coefficient `((γ - 1) / (2γ)) * β = (γ - 1) / (2γ (n(γ - 1) + 2))`) are exact and satisfy `u_t - Δ(u^γ) = 0` on the open positivity region. Two scope points are documented in the docstrings and proposal:
  1. Across the free boundary `{x | b = ((γ - 1) / (2 * γ)) * β * ‖x‖² / t ^ (2 * β)}` (`b > 0`, `n ≥ 1`), Barenblatt's profile is **not** a classical solution in general (for `γ ≥ 2`, `u` is not differentiable and `u ^ γ` is not `C²`; globally on `ℝⁿ × (0, ∞)` it is a weak solution, as noted on printed p. 187).
  2. For `b ≤ 0`, the positive part vanishes identically so `{x | u(x, t) > 0} = ∅`; `barenblatt_zero_pos` explicitly witnesses non-emptiness of the positivity set for `b > 0`.

---

## What Mathlib and the Library Already Had

- **Searched in Mathlib and `lean/`:** Neither the KdV equation / soliton nor the porous medium equation / Barenblatt's solution existed in Mathlib or `lean/`.
- **Used from Mathlib:**
  - `Real.cosh`, `Real.sinh`, `Real.cosh_pos`, `Real.cosh_sq_sub_sinh_sq`, `Real.hasDerivAt_cosh`, `Real.hasDerivAt_sinh`, `Real.contDiff_cosh`, `iteratedDeriv` (`Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp`, `Mathlib.Analysis.Calculus.IteratedDeriv.Defs`), Note: Mathlib has no `Real.sech`, so `sech²` is written `(Real.cosh ·)⁻¹ ^ 2`.
  - `InnerProductSpace.instLaplacian` (`Δ`), `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis` (`Mathlib.Analysis.InnerProductSpace.Laplacian`), `EuclideanSpace`, `innerSL`, `hasStrictFDerivAt_norm_sq`, `contDiff_norm_sq`, `HasFDerivAt.rpow_const`, `ContDiffAt.rpow_const_of_ne`, `HasCompactSupport.of_support_subset_isCompact`, `isCompact_closedBall`.

---

## What Is Left Out

Nothing from the task scope is left out; all requested results are proved without `sorry`.

---

## New Public Definitions (Requiring Owner Approval)

1. `PDEBase.Hyperbolic.kdvSoliton` (`lean/PDEBase/Hyperbolic/KdVSoliton.lean`)
2. `PDEBase.Parabolic.barenblattAlpha` (`lean/PDEBase/Parabolic/Barenblatt.lean`)
3. `PDEBase.Parabolic.barenblattBeta` (`lean/PDEBase/Parabolic/Barenblatt.lean`)
4. `PDEBase.Parabolic.barenblatt` (`lean/PDEBase/Parabolic/Barenblatt.lean`)

---

## Uncertainties / Design Choices to Note

- **Dimension `n = 0` in `Barenblatt.lean`:** Following `HeatKernel.lean` and `HeatCauchy.lean`, all declarations in `Barenblatt.lean` allow arbitrary `n : ℕ` without requiring `0 < n`: for `n = 0`, `α = 0`, `β = 1 / 2`, `x = 0`, `u(0, t) = max b 0 ^ (1 / (γ - 1))` is constant in `(x, t)`, `Δ(u^γ) = 0` (empty basis sum), `u_t = 0`, and `EuclideanSpace ℝ (Fin 0)` is compact.
- **Explicit auxiliary definitions `barenblattAlpha` and `barenblattBeta`:** Defined publicly alongside `barenblatt` to mirror Evans's numbered display (36) on p. 186 and keep the types of `barenblatt` and `hasFDerivAt_barenblatt_rpow` concise; if preferred, they could be inlined or made `abbrev`.

---

## Verification

- `lake build PDEBase.Hyperbolic.KdVSoliton PDEBase.Parabolic.Barenblatt check_axioms`: passed with zero errors and zero linter warnings.
- `lake exe check_axioms PDEBase.Hyperbolic.KdVSoliton PDEBase.Parabolic.Barenblatt`: `check_axioms: OK (58 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (9800 declarations in 423 modules)`, `check_axioms: OK (8961 declarations)`, `coherence: 440 notes, 0 problems`).
- Character-for-character signature check between `docs/proposals/EVANS-EXPLICIT-SOLUTIONS.md` and the two Lean modules: passed for all 8 code blocks.
