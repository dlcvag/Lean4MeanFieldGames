# Report: HOLDER-INTERPOLATION-HIGHER-ORDER

Packet `work/HOLDER-INTERPOLATION-HIGHER-ORDER` (group `PARABOLIC-SCHAUDER`).

## 1. What Was Stated and Proved

All target results were proved in [HolderInterpolation.lean](../../lean/AnalysisBase/Holder/HolderInterpolation.lean) (1,497 lines, 28 public declarations, namespace `AnalysisBase.Holder`, zero `sorry`) and cataloged with byte-for-byte matching signatures in [HOLDER-INTERPOLATION-HIGHER-ORDER.md](../../docs/proposals/HOLDER-INTERPOLATION-HIGHER-ORDER.md):

- **Top seminorms and strict inclusions:** `topSeminorm`, `topSeminorm_zero`, `topSeminorm_of_pos`, `topSeminorm_nonneg`, `topSeminorm_zero_eq_norm_iteratedFDerivBCF`, `topSeminorm_le_norm`, `topSeminorm_one_eq_succ_zero` (`[D^m f]_1 = sup‖D^{m+1} f‖` for `m < k`), `CkHolderSpace.embedOfLt`, `CkHolderSpace.embedOfLt_apply`, `CkHolderSpace.norm_embedOfLt_le` (`≤ 3 * ‖f‖`).
- **Result 1 (elementary seminorm inequalities):**
  - **1(a):** `nnHolderNorm_iteratedFDeriv_le_rpow` and `topSeminorm_le_adjacent_sup` (`[D^m f]_β ≤ 2^{1-β} ‖D^m f‖_∞^{1-β} ‖D^{m+1} f‖_∞^β` for `0 ≤ β ≤ 1`).
  - **1(b) (Landau–Kolmogorov type):** `norm_fderiv_le_add_of_holderWith`, `norm_fderiv_le_rpow_of_holderWith` (`0 ≤ α < 1`, `0 < β`), `norm_fderiv_le_add_of_bound_holderWith`, `topSeminorm_succ_zero_le_holder` (`0 < β`), and `topSeminorm_succ_zero_le_sup` (integer case with constant `2 * Real.sqrt 2`).
- **Result 2 (multiplicative interpolation):** `topSeminorm_interpolation` (chaining Result 1 and `HolderWith.interpolate` over the finite sorted order grid `{s₀, s, s₁} ∪ (ℕ ∩ (s₀, s₁))` via an exponential discrete maximum principle in `logConvex_of_adjacent_triple`), `norm_interpolation`, and `norm_interpolation_sup` (`s₀ = (0, 0)` with `‖f.toBCF‖`). Constants `C > 0` depend only on the orders and are quantified before `f`.
- **Result 3 (`ε`-form via Young's inequality):** `rpow_mul_le_eps_add`, `norm_interpolation_eps_of_mul` (explicit conversion `C₀^{1/(1-θ)} ε^{-θ/(1-θ)}`), `norm_interpolation_eps`, and `norm_interpolation_eps_sup` (Schauder absorption form with `‖f.toBCF‖`).
- **Result 4 (finite-grid log-convexity and tame product form):** `norm_interpolation_grid` (uniform `C > 0` across every `i < j < l` on a finite strictly increasing order grid), `norm_mul_tame_interpolation` (four-order tame product interpolation handling carries past `α = 1`), `norm_mul_tame_interpolation_strict` (using `CkHolderSpace.embedOfLt`), and `norm_mul_tame_interpolation_add` (non-carrying additive corollary under `α₀ + βₐ + β_b ≤ 1`).

## 2. Generalizations and Design Choices

- **Arbitrary real normed spaces `E` and `F`:** No `[FiniteDimensional ℝ E]`, `[CompleteSpace F]`, or multilinear polarization is used; every constant is completely independent of dimension. Applying `Convex.norm_image_sub_le_of_norm_fderiv_le'` along segments directly to `iteratedFDeriv ℝ k f` and transporting derivatives via Mathlib's linear isometry `iteratedFDeriv_succ_eq_comp_left` (`rfl`) bounds full operator norms directly.
- **Order pairs `α ≤ 1`:** Every interpolation statement covers arbitrary `α₀, α, α₁ ≤ 1`, including both integer representatives `(m, 0)` and `(m - 1, 1)` (linked via `topSeminorm_one_eq_succ_zero` and `CkHolderSpace.embedOfLt`).
- **Form of `θ`:** Results 2 and 3 bind `θ` via `let θ : ℝ := (((k : ℝ) + α) - ((k₀ : ℝ) + α₀)) / (((k₁ : ℝ) + α₁) - ((k₀ : ℝ) + α₀))` directly in the statement rather than passing `(θ : ℝ)` as a separate hypothesis.
- **Carries past `α = 1`:** Handled in Result 4 by stating `norm_mul_tame_interpolation` and `norm_mul_tame_interpolation_strict` for four order pairs `(k₀, α₀)`, `(kₐ, αₐ)`, `(k_b, α_b)`, `(k₁, α₁)` satisfying `α• ≤ 1`, `s₀ ≤ sₐ, s_b`, and `(kₐ + αₐ) + (k_b + α_b) = (k₀ + α₀) + (k₁ + α₁)`, with `norm_mul_tame_interpolation_add` specializing to the non-carrying additive case.
- **Relation to `GilTru` §6.8:** `GilTru` Lemmas 6.32 (printed p. 130 / PDF p. 142) and 6.35 (printed p. 135 / PDF p. 147) prove interpolation on bounded `C^{k,α}` domains in `ℝⁿ`; on the entire normed space `E`, every line segment `x + t • v` remains in `E`, yielding global order-only constants.

## 3. What Mathlib, TauCeti, and the Library Already Had

- **Mathlib:** `HolderWith.interpolate` and `HolderOnWith.interpolate` (`Mathlib/Topology/MetricSpace/Holder.lean`, used directly inside `topSeminorm_interpolation` and not restated), `Convex.norm_image_sub_le_of_norm_fderiv_le'`, `Convex.norm_image_sub_le_of_norm_fderiv_le`, `iteratedFDeriv_succ_eq_comp_left`, and `Real.geom_mean_le_arith_mean2_weighted`.
- **TauCeti & Library (`lean/AnalysisBase/Holder/CkSpace.lean`, `lean/AnalysisBase/Interface/Holder.lean`):** `HolderSpace`, `MemCkHolder`, `CkHolderSpace`, `norm_def`, `embedOfLe`, `embed`, and `norm_embedOfLe_le` were reused directly.
- **`lean/AnalysisBase/Holder/TaylorJets.lean`:** `norm_sub_taylorPoly_le_of_holder` and `norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le` were inspected and intentionally not used, because they require `[CompleteSpace F]` (for Bochner integration) and bound only diagonal evaluations `Dʲf(x)[v]ʲ` (requiring polarization), whereas applying segment mean-value bounds directly to `iteratedFDeriv ℝ k f` with `iteratedFDeriv_succ_eq_comp_left` avoids both requirements.
- **`lean/PDEBase/Parabolic/ViscousHJStaticInterp.lean`:** `PDEBase.Parabolic.interp_fderiv_le` states `‖fderiv ℝ g x‖ ≤ 2 * a / τ + M * τ` for `g : E → ℝ` with `ContDiff ℝ 2 g`, `|g y| ≤ a`, and `‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M`. Because `AnalysisBase` cannot import `PDEBase`, `norm_fderiv_le_add_of_bound_holderWith` was proved directly in `AnalysisBase` for arbitrary `[NormedAddCommGroup G] [NormedSpace ℝ G]`, `Differentiable ℝ g`, and `HolderWith H β (fderiv ℝ g)`. `PDEBase.Parabolic.interp_fderiv_le` can later be derived directly from `norm_fderiv_le_add_of_bound_holderWith` (taking `β = 1`, `H = M.toNNReal` via `Convex.norm_image_sub_le_of_norm_fderiv_le`).
- **`docs/HOLDER_PLAN.md` Group 1 (`holderOnWith_interpolation_lipschitz`):** Not restated separately. Result 2 (`norm_interpolation`) covers the global whole-space inequality on a real normed space `E` (with an order-dependent constant `C`), whereas `holderOnWith_interpolation_lipschitz` covers arbitrary subsets `s ⊆ X` of a `PseudoMetricSpace X` with sharp constant `1` (whose Hölder seminorm inequality is already Mathlib's `HolderOnWith.interpolate`).

## 4. Bibliography and Unopenable Books

- Checked directly in `literature/`:
  - `GilTru` (`literature/books/foundations/GilbargTrudinger2001.pdf`): §6.8, Lemma 6.32 (printed p. 130 / PDF p. 142) and Lemma 6.35 (printed p. 135 / PDF p. 147).
  - `evansPartialDifferentialEquations2010` (`literature/books/foundations/Evans2010.pdf`): §5.1 (pp. 254–255) and §5.10, Problem 2 (printed p. 306 / PDF p. 321).
- Not present in `literature/` (not opened): Krylov (*Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, AMS, 1996) and Hörmander (*The boundary problems of physical geodesy*, ARMA 62, 1976). Proposed `krylovLecturesEllipticParabolicHolder1996` in [proposed.bib](../../bibliography/proposed.bib) with a comment noting the metadata is from memory and unverified against a copy; no unverified theorem or page numbers from either book are cited.

## 5. New Definitions Needing Owner Approval

Two new public definitions are added in namespace `AnalysisBase.Holder` (all auxiliary helpers are `private`):

- `AnalysisBase.Holder.topSeminorm`
- `AnalysisBase.Holder.CkHolderSpace.embedOfLt`

## 6. Remaining Work and Uncertainties

None: all requested results are proved without `sorry`, and no uncertainties remain.

## 7. Verification

- `wc -l lean/AnalysisBase/Holder/HolderInterpolation.lean` → `1497`.
- `python3 tools/mfg.py preflight` → exit `0` (`Pre-flight: no problems found`, with the single expected warning that the file has 1,497 lines over ~1,000).
- `python3 tools/mfg.py with-slot --light --purpose "Build and axiom-check HolderInterpolation" -- sh -c 'lake build AnalysisBase.Holder.HolderInterpolation check_axioms && lake exe check_axioms AnalysisBase.Holder.HolderInterpolation'` → exit `0` (`Build completed successfully (9062 jobs).`, `check_axioms: OK (541 declarations)`), with only the standard `mathlib` module-system import notice and zero other warnings.
- Read-only static checks (`mfg.source_problems`, `mfg.import_problems`, `mfg.structure_problems` and forbidden-token grep) → `source: []`, `import: []`, `structure: []`, `CLEAN`.
- Proposal check script → `VERIFIED ALL 28 PUBLIC DECLARATIONS & BYTE-FOR-BYTE SIGNATURES!`.
- Full `python3 tools/mfg.py check` was intentionally not run, per `TASK.md`.
