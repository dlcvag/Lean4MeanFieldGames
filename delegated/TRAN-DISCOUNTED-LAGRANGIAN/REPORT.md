# Task Report: `TRAN-DISCOUNTED-LAGRANGIAN`

## 1. What was stated and proved

All six items requested in `TASK.md` were formalized with zero `sorry` and zero new axioms across two Lean files (and documented in [docs/proposals/TRAN-DISCOUNTED-LAGRANGIAN.md](docs/proposals/TRAN-DISCOUNTED-LAGRANGIAN.md)):

- `lean/PDEBase/Control/DiscountedLagrangianValue.lean` (namespace `PDEBase.Control`, 712 lines, under 1,000):
  - **Definitions (Item 1):**
    - `DiscountedLagrangianAdmissible`: locally `L¹` velocities `ω` on every `[0, T]` (`T ≥ 0`) such that `s ↦ Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)` is `IntegrableOn` on `Set.Ioi 0`.
    - `discountedLagrangianAction`: `∫ s in Set.Ioi 0, Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)`.
    - `discountedLagrangianValue`: `sInf` of `discountedLagrangianAction L lam x ω` over admissible `ω`.
  - **Non-vacuity and bounds (Item 1):** `discountedLagrangianAdmissible_zero`, `discountedLagrangianAction_ge`, `discountedLagrangianValue_bddBelow`, `discountedLagrangianValue_le_action`, `discountedLagrangianValue_bounds`.
  - **Dynamic Programming Principle (Item 2 — Lagrangian analogue of Tran Theorem 2.6, `DPP`):** `discountedLagrangianAction_split`, `discountedLagrangianValue_le_segment`, `discountedLagrangianValue_dpp` (with private `shift` and `glue` helpers for `L¹_loc` velocities on `path`).
  - **Boundedness and global Lipschitz regularity (Item 3 — analogue of Tran Theorem 2.9):** `exists_abs_le_discountedLagrangianValue`, `exists_lipschitzWith_discountedLagrangianValue`.
- `lean/PDEBase/HamiltonJacobi/DiscountedLagrangianViscosity.lean` (namespace `PDEBase.HamiltonJacobi`, 849 lines, under 1,000):
  - **Subsolution half (Item 4):** `discountedLagrangianValue_isStaticViscositySubsolution`.
  - **Supersolution half (Item 5):** `discountedLagrangianValue_isStaticViscositySupersolution` (kept in `DiscountedLagrangianViscosity.lean` since the file is under 1,000 lines; `DiscountedLagrangianSupersolution.lean` was not created).
  - **Theorem 2.18 (Item 6):** `discountedLagrangianValue_isStaticViscositySolution`.

## 2. Search findings and reused Mathlib / library definitions

Searches via `python3 tools/mfg.py search` (`discounted`, `lagrangianOfHamiltonian`, `staticViscosity`, `cauchyAction`) and file outlines confirmed:
- The control-based `discountedValue` (`PDEBase.Control.DiscountedValue`) assumes a compact control space `V` and was kept separate alongside this Lagrangian version.
- Reused from the library:
  - `PDEBase.Control.path` (`lean/PDEBase/Spec/Control/Path.lean:36`).
  - `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian` (`lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean:31`).
  - `lagrangianOfHamiltonian_eq_iSup` (line 78), `convexOn_lagrangianOfHamiltonian` (line 95), `superlinear_lagrangianOfHamiltonian` (line 105), `lagrangianOfHamiltonian_biconjugate` (line 115), `lagrangianOfHamiltonian_bounded_on_ball` (line 187), `lagrangianOfHamiltonian_uniformContinuousOn_ball` (line 223), `lagrangianOfHamiltonian_uniform_superlinear` (line 285), and `exists_conjugate_maximizer` (`lean/AnalysisBase/Convex/Biconjugation.lean`).
  - `PDEBase.Spec.HamiltonJacobi.IsStaticViscositySubsolution` / `IsStaticViscositySupersolution` / `IsStaticViscositySolution` (`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean`), and `isStaticViscositySubsolution_iff_contDiff`, `isStaticViscositySupersolution_iff_contDiff` (`lean/PDEBase/HamiltonJacobi/StaticViscosityTest.lean:126, 149`).
- Reused from Mathlib:
  - `integrableOn_exp_mul_Ioi`, `integral_exp_mul_Ioi` (`Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean`) for exponential normalization `∫_{Ioi 0} e^{-λ s} ds = 1 / λ`.
  - `MeasureTheory.Integrable.comp_add_right`, `MeasureTheory.Integrable.comp_sub_right`, `IntervalIntegrable.comp_add_right`, `IntervalIntegrable.comp_sub_right`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_comp_sub_right` for time-shift invariance.
  - `setIntegral_add_Ioi` / `Ioc`-`Ioi` splitting (`intervalIntegral.integral_add_integral` / `MeasureTheory.integral_union` or `Ioc ∪ Ioi` decomposition) and `Real.add_one_le_exp`.
- Private helpers from `CauchyValueViscosity.lean` (`continuous_of_uniformContinuousOn_balls`, `superlinear_of_uniform`, `fenchel_ineq_hamiltonian`, `exists_velocity_maximizer`, `lagrangianOfHamiltonian_lower_bound`, `norm_path_sub_le_integral`, `integral_fderiv_comp_path`) and `DiscountedViscosity.lean` (`discounted_test_ftc`) were adapted privately as required (specifically generalized from a compact `[0, h]` test function to the discounted `Φ(s, z) = e^{-λ s} φ(z)` FTC `discounted_test_ftc_of_L1` for `L¹` velocities `ω`, plus the `e^{λ}` bound converting `IntegrableOn` of `e^{-λ s} (L + |cL|)` on `(0, ∞)` into `IntervalIntegrable` and `∫₀^h (L + |cL|) ≤ B` on `[0, h] ⊆ [0, 1]`).

## 3. Left out

Nothing was left out. Every signature in `docs/proposals/TRAN-DISCOUNTED-LAGRANGIAN.md` matches the Lean declarations character for character.

## 4. New definitions needing owner approval

Three new public definitions were placed in `lean/PDEBase/Control/DiscountedLagrangianValue.lean` (not in `Spec/`, pending owner decision):
1. `PDEBase.Control.DiscountedLagrangianAdmissible`
2. `PDEBase.Control.discountedLagrangianAction`
3. `PDEBase.Control.discountedLagrangianValue`

No other public definitions or structures were added; all shift/glue/FTC/Fenchel helper lemmas are `private`, and `DiscountedLagrangianSupersolution.lean` was not needed or created.

## 5. Deviations from the book's proof and statement

- **Stronger Theorem 2.18 statement (no `H ∈ C²`):** Tran's display `(optimal control L)` (`chapter2-HJ.tex`, lines 653–660) assumes `H ∈ C²(ℝⁿ × ℝⁿ)`. Following `cauchyValue_isViscositySolution` (`CauchyValueViscosity.lean:896`), `H ∈ C²` is never used and is omitted, making all results strictly stronger.
- **Absolutely continuous trajectories (`TRAN-DEF-2-22-AC`):** Theorem 2.18 (`chapter2-HJ.tex`, lines 662–663) writes `γ(0) = x, γ'(·) ∈ L¹([0, T]) for any T > 0`, which is the same phrasing flagged for Definition 2.22 in `TRAN-DEF-2-22-AC` (`paper_registry/Tran2021.toml:33–39`): a literal a.e.-derivative reading without absolute continuity admits Cantor-type jumps. Using `γ = path x 0 ω` with `ω ∈ L¹([0, T])` matches the book's intended absolutely continuous reading.
- **Explicit integrability in `DiscountedLagrangianAdmissible`:** Because Lean's Bochner integral maps non-integrable functions to `0`, admissibility includes `IntegrableOn` of `s ↦ e^{-λ s} L(γ(s), -ω(s))` on `Set.Ioi 0`. Since `L` is bounded below (`L ≥ cL`) and `ω ≡ 0` has finite action when `0 < λ`, omitting paths with `+∞` integral gives the same infimum as the book's `(-∞, +∞]` infimum.
- **`L¹` chain rule and superlinear displacement estimate (Item 5):** Tran (`chapter2-HJ.tex`, lines 667–668) refers to the proof of Theorem 2.11 together with Theorem 2.6. As in `CauchyValueViscosity.lean`, unbounded velocities require deriving the discounted chain rule for `L¹` velocities via smooth approximation of `ω` by continuous functions (`discounted_test_ftc_of_L1`) and bounding `∫₀^h (L + |cL|) ≤ B` via `e^{λ}` and `lagrangianOfHamiltonian_uniform_superlinear` to keep `path x₀ 0 ω s` inside `B(x₀, δ)` on `[0, h]`.
- **`hL0` omitted from `discountedLagrangianValue_dpp`:** The proof of the DPP only requires `0 < lam` and the lower bound `∀ z v, cL ≤ L z v` (using `discountedLagrangianAdmissible_zero` for non-emptiness), so an unused `hL0` hypothesis is not needed in `discountedLagrangianValue_dpp` or `discountedLagrangianValue_le_segment`.

## 6. Route for the Lipschitz bound

The book does not include an explicit Lipschitz theorem for the discounted Lagrangian value function (Item 3 is the project's analogue of Theorem 2.9). Using Fenchel's inequality at `p = 0`, `L(z, v) ≥ -H(z, 0) ≥ -M₀`, and `lagrangianOfHamiltonian_bounded_on_ball` (`R = 1` for `‖v‖ < 1` at `v = 0` and `R = 2` for `‖v‖ < 2`), `u` is bounded globally by `|u x| ≤ C` (`exists_abs_le_discountedLagrangianValue`), and `Function.uncurry L` is continuous (via `lagrangianOfHamiltonian_uniformContinuousOn_ball`). For distinct `a, b ∈ ℝⁿ`, taking `δ = ‖a - b‖ > 0` and constant velocity `ω₁ ≡ (b - a) / δ` on `[0, δ]` (so `‖-ω₁‖ = 1 < 2`) connects `a` to `b` at time `δ`. Applying `discountedLagrangianValue_le_segment`, `e^{-λs} L ≤ M₁` (with `M₁ ≥ 0`), and `1 - e^{-λ δ} ≤ λ δ` yields `u(a) - u(b) ≤ (M₁ + λ C) ‖a - b‖`; symmetry gives `LipschitzWith (M₁ + λ C).toNNReal u`.

## 7. Misprint and sign-convention check

Checked Theorem 2.18 and Remark 2.19 (`literature/books/Tran2021/chapter2-HJ.tex`, lines 647–685):
- With `b(x, v) = v` and `f(x, v) = L(x, -v)` in Remark 2.19 (line 676), the control Hamiltonian `sup_v (-b(x, v) · p - f(x, v)) = sup_v (-v · p - L(x, -v)) = sup_w (w · p - L(x, w)) = L*(x, p) = H(x, p)` matches `λ u + H(x, Du) = 0` consistently. No sign misprint was found.
- As noted in Section 5 above, Theorem 2.18 (lines 662–663) uses the same `γ'(·) ∈ L¹([0, T])` phrasing already recorded under `TRAN-DEF-2-22-AC` for Definition 2.22; our formalization takes the AC `path x 0 ω` reading.

## 8. Uncertainties and notes for reviewers

- `docs/proposals/TRAN-DISCOUNTED-LAGRANGIAN.md` uses `PDEBase.Control.discountedLagrangianValue` qualified in `discountedLagrangianValue_isStaticViscositySolution` (matching the original signature in `TASK.md`) and unqualified `discountedLagrangianValue` in the subsolution/supersolution theorems; all 16 declarations match `DiscountedLagrangianValue.lean` and `DiscountedLagrangianViscosity.lean` character for character.
- The three Item 1 definitions sit in `PDEBase.Control.DiscountedLagrangianValue` rather than `PDEBase.Spec.*` until the owner decides whether to promote them to `Spec/`.

## 9. Verification

- `python3 tools/mfg.py fix`: `Nothing to fix.`
- `python3 tools/mfg.py preflight`: `Pre-flight: no problems found.` (exited 0)
- `python3 tools/mfg.py with-slot --purpose "build TRAN-DISCOUNTED-LAGRANGIAN and check axioms" -- sh -c 'lake build PDEBase.Control.DiscountedLagrangianValue PDEBase.HamiltonJacobi.DiscountedLagrangianViscosity check_axioms && lake exe check_axioms PDEBase.Control.DiscountedLagrangianValue PDEBase.HamiltonJacobi.DiscountedLagrangianViscosity'`:
  - `Build completed successfully (9074 jobs).`
  - `check_axioms: OK (381 declarations)` (zero errors, zero `sorry`, standard axioms only)
- Verbatim signature check against `docs/proposals/TRAN-DISCOUNTED-LAGRANGIAN.md`: `ALL 16/16 VERBATIM MATCHES CONFIRMED.`
- Line counts (`wc -l`):
  - `712 lean/PDEBase/Control/DiscountedLagrangianValue.lean`
  - `849 lean/PDEBase/HamiltonJacobi/DiscountedLagrangianViscosity.lean`
  - `1561 total` (both files strictly under 1,000 lines)
