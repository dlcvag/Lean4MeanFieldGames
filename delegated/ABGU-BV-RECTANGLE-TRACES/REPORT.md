# Report: `ABGU-BV-RECTANGLE-TRACES`

Date: 20 November 2026. Branch: `work/ABGU-BV-RECTANGLE-TRACES`.

## 1. What was stated and proved

Six public theorems were proved in namespace `AnalysisBase.BoundedVariation` across two new modules, with zero `sorry`, zero new axioms, zero lint warnings, and zero lines over 100 columns. Full statement contracts and exact character-for-character signatures are recorded in `docs/proposals/ABGU-BV-RECTANGLE-TRACES.md`.

### `lean/AnalysisBase/BoundedVariation/RectangleTrace.lean` (2,747 lines)
1. **`exists_rectangle_bv_traces`** (Task item 1 — Theorem 3.5 / Definition 3.6):
   For `a < b`, `c < d`, `f` in `BV(Ω)` (`MemBV` on `(a, b) × (c, d)`), and derivative signed measures `μ_t, μ_x` vanishing outside `Ω` and satisfying the interior `C_c¹(Ω)` integration-by-parts identities, proves the existence of integrable boundary traces `f_a, f_b ∈ L¹(Ioo c d)` and `f_c, f_d ∈ L¹(Ioo a b)` such that for every `ζ ∈ C¹(ℝ × ℝ)`, all bulk, signed-measure, and boundary terms are integrable and the two coordinate Gauss–Green identities hold.
2. **`rectangle_bv_traces_unique`** (Task item 2):
   Proves that any two quadruples of integrable traces `(f_a, f_b, f_c, f_d)` and `(f_a', f_b', f_c', f_d')` satisfying the Gauss–Green identities for the same `f` and `(μ_t, μ_x)` agree a.e. on each of the four sides.
3. **`rectangle_bv_traces_of_contDiffOn`** (Task item 5):
   For `ContDiffOn ℝ 1 f (Icc a b ×ˢ Icc c d)`, proves that `f` is `MemBV` on `Ω`, satisfies the Gauss–Green identities with its classical derivative measures `μ_t₀ = (∂_t f dz) ↾ Ω`, `μ_x₀ = (∂_x f dz) ↾ Ω` and classical boundary restrictions `f(a, ·), f(b, ·), f(·, c), f(·, d)`, and that any traces satisfying Gauss–Green for `f` agree a.e. with those boundary values.

### `lean/AnalysisBase/BoundedVariation/RectangleTraceSlices.lean` (1,663 lines)
4. **`rectangle_bv_traces_tendsto_strip_averages`** (Task item 3):
   For any `f ∈ L¹(Ω)` with derivative signed measures `μ_t, μ_x` vanishing outside `Ω` and integrable traces `(f_a, f_b, f_c, f_d)` satisfying Gauss–Green, proves `eLpNorm` convergence to `0` in `L¹` of the strip averages `(1 / h) ∫ t in a..a+h, f (t, ·) → f_a`, `(1 / h) ∫ t in b-h..b, f (t, ·) → f_b`, `(1 / h) ∫ x in c..c+h, f (·, x) → f_c`, and `(1 / h) ∫ x in d-h..d, f (·, x) → f_d` as `h → 0⁺`.
5. **`rectangle_bv_traces_ge_of_ae_ge_near_sides`** (Task item 4 — lower bound):
   For `g` continuous on `[a, b] × [c, d]`, if `g ≤ f` a.e. on an interior strip adjacent to any of the four sides, then `g ≤ trace` a.e. on that side.
6. **`rectangle_bv_traces_le_of_ae_le_near_sides`** (Task item 4 — upper bound):
   Symmetric counterpart: if `f ≤ g` a.e. on an interior strip adjacent to any of the four sides, then `trace ≤ g` a.e. on that side (directly covering both `ψ(t, 0) ≥ 0` and `ψ(t, 1) ≤ 0` in Proposition 3.21).

### Verification
- `lake build AnalysisBase.BoundedVariation.RectangleTrace AnalysisBase.BoundedVariation.RectangleTraceSlices check_axioms`: succeeded (`Build completed successfully (9058 jobs)`, zero errors, zero lint warnings).
- `lake exe check_axioms AnalysisBase.BoundedVariation.RectangleTrace AnalysisBase.BoundedVariation.RectangleTraceSlices`: `check_axioms: OK (392 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11008 declarations in 462 modules), in 89 s`, `check_axioms: OK (10169 declarations)`, `coherence: 456 notes, 0 problems`).
- Exact signature verification script: all 6 theorem blocks in `docs/proposals/ABGU-BV-RECTANGLE-TRACES.md` match the `.lean` declarations character-for-character.

## 2. What Mathlib and the library already had

- **Library (`AnalysisBase`):**
  - `AnalysisBase.Spec.BoundedVariation.Basic`: `E`, `MemBV`, `variation` (reused directly in statements).
  - `AnalysisBase.BoundedVariation.RectangleDerivative`: `rectangle_bv_derivatives_of_weakDeriv` (reused in `rectangle_bv_traces_of_contDiffOn`) and the exact signed-measure / Jordan-part integration-by-parts signature shape from `exists_rectangle_bv_derivatives`.
  - Checked `AnalysisBase.BoundedVariation.SignedDisintegration` and `AnalysisBase.Sobolev.CylinderTraceTheorem` as instructed. Rather than passing through measure disintegration + 1D BV right-continuous representatives (which requires matching distributional derivatives on a.e. slice), we used the direct `L¹`-Cauchy strip-average method from the interior `C_c¹(Ω)` integration-by-parts identity alone.
- **Mathlib:**
  - Completeness of `Lp` (`CompleteSpace (Lp ℝ 1 μ)`), `Integrable.exists_hasCompactSupport_integral_sub_le` and `ContDiffBump` (for 1D `L¹` duality against `C_c¹`), `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `tendsto_measure_iInter_atTop` (continuity from above of the finite total-variation measure `|μ_t|`), and `Measure.prod_restrict` / Fubini (`integral_prod`, `integral_prod_symm`).

## 3. What is left and why

- **Task item (6) (vanishing traces for `W^{1,2}_0(Ω)`):** Omitted because the `ABGU-RECTANGLE-SOBOLEV` module is not present on this branch (`ls lean/AnalysisBase/Sobolev/` has no rectangle Sobolev module). Once `ABGU-RECTANGLE-SOBOLEV` lands on `main`, item (6) follows cleanly from `rectangle_bv_traces_of_contDiffOn` (or `rectangle_bv_traces_tendsto_strip_averages`) by `W^{1,2}` approximation with `C_c¹(Ω)` functions.

## 4. New public definitions

**None.** There are zero new public definitions in either file; all helper functions and lemmas are `private`. Every public theorem signature uses only `Mathlib` and `AnalysisBase.Spec.BoundedVariation.Basic`.

## 5. Deviations and places where the paper's argument needed more than it says

1. **Proof route (deviation from Evans–Gariepy):** The paper cites Evans–Gariepy for Theorem 3.5 on bounded Lipschitz domains. On a rectangle `(a, b) × (c, d)`, we instead construct the four traces directly as `L¹` limits of strip averages using piecewise-linear continuous trapezoid kernels and their `C¹` antiderivatives, obtaining the quantitative Cauchy bound `‖A_{h₁} - A_{h₂}‖_{L¹} ≤ |μ_t|((a, a + h₂) × (c, d))` and passing to the limit in Gauss–Green by dominated convergence. This avoids general Lipschitz boundary straightening and measure disintegration while proving the exact same Gauss–Green theorem, uniqueness, strip-average characterization, order preservation, and `C¹` identification.
2. **Explicit non-degeneracy (`a < b`, `c < d`):** The paper assumes a non-degenerate rectangle `(0, T) × (0, 1)`. We make `a < b` and `c < d` explicit hypotheses because uniqueness of `f_a` and `f_b` fails when `a = b` (only `f_b - f_a` appears in Gauss–Green) and strip averages degenerate.
3. **Explicit integrability conclusions:** Because Lean's Bochner integral defaults to `0` on non-integrable functions, `exists_rectangle_bv_traces` explicitly includes integrability of all bulk, Jordan-part, and boundary integrands so the Gauss–Green identities are non-vacuous.
4. **Proposition 3.21 trace-sign step:** The paper writes "taking the spatial trace as `x → 0` and `x → 1`" to pass from interior sign bounds on `ψ` to boundary trace bounds. `rectangle_bv_traces_tendsto_strip_averages`, `rectangle_bv_traces_ge_of_ae_ge_near_sides`, and `rectangle_bv_traces_le_of_ae_le_near_sides` make this step completely rigorous via `L¹` strip-average convergence against any continuous comparison function `g` on `[a, b] × [c, d]`.

## 6. Uncertainties / notes for owner review

- **File length:** `RectangleTrace.lean` (2,747 lines) and `RectangleTraceSlices.lean` (1,663 lines) exceed the soft ~1,000-line guideline because the 1D `C¹` trapezoid cutoff machinery, 1D `L¹` duality against `C_c¹`, and symmetry reductions (reflection + coordinate swap) are kept self-contained as `private` helpers within the two allowed files (no other files were permitted in the packet). If desired in a later cleanup on `main`, the shared 1D trapezoid/duality helpers could be factored into a small private/internal helper module.
- **Confirmed:** Statement contracts in `docs/proposals/ABGU-BV-RECTANGLE-TRACES.md` are proposed only and await owner approval before creating `Challenges/` and `vault/` notes.
