# Report: `TORUS-FOURIER-HS`

- **Branch:** `work/TORUS-FOURIER-HS`
- **Agent:** `antigravity`
- **Tasks completed:** `TORUS-FOURIER-HS`, `TORUS-HS-SMOOTH-EMBEDDING`, `TORUS-POLYHARMONIC-RESOLVENT`
- **Files created / modified:**
  1. `lean/AnalysisBase/Sobolev/TorusFourierHs.lean` (1,299 lines; 46 public declarations: 12 `def`, 1 `structure`, 33 `theorem`)
  2. `lean/AnalysisBase/Sobolev/TorusHsEmbedding.lean` (569 lines; 15 public declarations: 4 `def`, 11 `theorem`)
  3. `lean/PDEBase/Elliptic/TorusPolyharmonicResolvent.lean` (700 lines; 28 public declarations: 9 `def`, 19 `theorem`)
  4. `docs/proposals/TORUS-FOURIER-HS.md` (89 entries matching Lean signatures character-for-character)
  5. `delegated/TORUS-FOURIER-HS/REPORT.md` (this report)

---

## What was stated and proved

1. **`H^s(𝕋ᵈ)` (`lean/AnalysisBase/Sobolev/TorusFourierHs.lean`, namespace `AnalysisBase.Sobolev`)**
   - Defined `fourierWeight {d : ℕ} (s : ℝ) (k : Fin d → ℤ) : ℝ := (1 + ∑ i, (k i : ℝ) ^ 2) ^ s`,
     `torusFourierCoeff`, `MemTorusHs`, and the Hilbert carrier `TorusHs d s` equipped with
     `NormedAddCommGroup` and `InnerProductSpace ℝ`.
   - Proved Parseval identities (`hasSum_inner_torusFourierCoeff`, `hasSum_sq_torusFourierCoeff`),
     Fourier-coefficient characterization of the `H^s` norm (`torusHs_norm_sq_eq_tsum`) and inner
     product (`torusHs_inner_eq_tsum`), the linear isometry `torusHsToWeightedL2` onto the
     closed Hermitian subspace of `ℓ²(ℤᵈ; ℂ)` for `0 ≤ s` (`torusHsToWeightedL2_range`), and
     completeness `completeSpace_torusHs` for `0 ≤ s`.
   - Defined real trigonometric modes (`torusCosMode`, `torusSinMode`, `torusTrigPolySubmodule`)
     and proved norm-density (`torusTrigPolySubmodule_dense`) for all `s : ℝ`.
   - Defined the continuous inclusion `torusHsInclusion` (`t ≤ s`) with norm `≤ 1` and proved
     compactness `isCompactOperator_torusHsInclusion` (`IsCompactOperator`) for `0 ≤ t < s` by
     approximating in operator norm with finite-rank trigonometric projections on `freqBox d N`.
   - Proved the isometric equivalence `torusHsZeroEquivL2 : TorusHs d 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (torusMeasure d)`
     and the continuous linear equivalence `torusHsOneEquivW12 : TorusHs d 1 ≃L[ℝ] Torus.W1p d 2`
     via `torus_h1_fourier_characterization` and `torus_gradient_parseval`.

2. **`H^m ⊂ C^r` and `C^∞` embedding (`lean/AnalysisBase/Sobolev/TorusHsEmbedding.lean`, namespace `AnalysisBase.Sobolev`)**
   - Proved lattice summability `summable_inv_fourierWeight` for `(d : ℝ) / 2 < α`, weighted `ℓ¹`
     summability `summable_fourierWeight_half_mul_norm_coeff`, and the explicit Cauchy–Schwarz bound
     `tsum_fourierWeight_half_mul_norm_coeff_le`.
   - Defined the pointwise Fourier-series representatives `torusFourierSeriesRep` on `ℝᵈ` and
     `torusFourierSeriesRepOnTorus` on `UnitAddTorus (Fin d)`, proved `ℤᵈ`-periodicity
     (`isPeriodic_torusFourierSeriesRep`) and a.e. equality with `u.toL2` for `(d : ℝ) / 2 < s`
     (`torusFourierSeriesRepOnTorus_ae_eq`).
   - Proved `C^r` regularity (`contDiff_torusFourierSeriesRep`), termwise iterated Fréchet
     differentiation (`iteratedFDeriv_torusFourierSeriesRep_eq_tsum`), and uniform `C^r` sup-norm
     estimates (`norm_iteratedFDeriv_torusFourierSeriesRep_le`, bundled in `torusHs_cr_embedding`)
     under `d < 2 * (s - r)`.
   - Proved `torusHs_smooth_representative`: any `u ∈ L²(𝕋ᵈ)` lying in `H^m(𝕋ᵈ)` for all `m : ℕ`
     has a `SmoothPeriodic d` (`C^∞`) representative agreeing a.e. with `u`.

3. **Polyharmonic resolvent `σ(I + Δ^{2k})` (`lean/PDEBase/Elliptic/TorusPolyharmonicResolvent.lean`, namespace `PDEBase.Elliptic`)**
   - Defined `polyharmonicSymbol σ k ξ := σ * (1 + (4π² |ξ|²)^{2k})` and proved positivity,
     evenness, and two-sided equivalence with `fourierWeight (2 * k)` (`polyharmonicSymbol_lower_bound`,
     `polyharmonicSymbol_upper_bound` for `k ≥ 1`).
   - Constructed `polyharmonicOp : TorusHs d (s + 4k) →L[ℝ] TorusHs d s`, its inverse
     `polyharmonicResolvent : TorusHs d s →L[ℝ] TorusHs d (s + 4k)`, and the continuous linear
     isomorphism `polyharmonicOpEquiv : TorusHs d (s + 4k) ≃L[ℝ] TorusHs d s` for `σ > 0`, `k ≥ 1`,
     and `s ≥ 0`.
   - Proved compactness of the resolvent on `H^s(𝕋ᵈ)` (`isCompactOperator_polyharmonicResolventOnHs`)
     and on `L²(𝕋ᵈ)` (`isCompactOperator_polyharmonicResolventOnL2`).
   - Proved `L²`-inner-product coercivity against `‖u‖_{H^{2k}}²` with explicit constant
     `((2 : ℝ) ^ (2 * k))⁻¹` (`polyharmonicOp_coercive`).
   - Defined `smoothPeriodicPartial`, `smoothPeriodicLaplacian`, and `smoothPeriodicToTorusHs`,
     proved pointwise agreement with Mathlib's `Δ` via `PDEBase.laplacian_eq_sum_fderiv_euclidean`,
     proved `MemTorusHs s` for all `SmoothPeriodic d` and `s : ℝ`, and proved the `L²` and a.e.
     identifications `polyharmonicOp_smoothPeriodic` and `polyharmonicOp_smoothPeriodic_ae` with
     `σ * (φ + Δ^[2 * k] φ)`.

---

## Omissions and repository state notes

- **`W^{2,2}(𝕋ᵈ)` omission:** Second-order weak Sobolev spaces `W^{2,2}` on the torus do not yet
  exist in `lean/` (checked `lean/AnalysisBase/Spec/Sobolev/Torus.lean` and
  `lean/AnalysisBase/Sobolev/Torus.lean`, which define first-order `Torus.W1p d p` and
  `Torus.value`/`Torus.gradient`). Accordingly, no `H^2(𝕋ᵈ) ≃ W^{2,2}(𝕋ᵈ)` identification was
  formalized, while `H^0(𝕋ᵈ) ≃ₗᵢ[ℝ] L²(𝕋ᵈ)` (`torusHsZeroEquivL2`) and
  `H^1(𝕋ᵈ) ≃L[ℝ] Torus.W1p d 2` (`torusHsOneEquivW12`) are proved.
- **`preflight` advisory warning:** `lean/AnalysisBase/Sobolev/TorusFourierHs.lean` has 1,299 lines
  (between 1,000 and 1,500), triggering `preflight`'s non-failing advisory warning to consider
  splitting; it is well under the 1,500-line hard cap and passes `preflight`.

---

## Generalizations and hypotheses kept

- **Real Sobolev exponent `s : ℝ`:** `TorusHs d s`, `torusHs_norm_sq_eq_tsum`,
  `torusHs_inner_eq_tsum`, `torusTrigPolySubmodule_dense`, and `torusHsInclusion` work for all
  `s : ℝ`; completeness (`completeSpace_torusHs`, `torusHsOfHermitian`) is stated for `0 ≤ s`
  (where the inverse weight `w_{-s/2}(k) ≤ 1` ensures arbitrary `ℓ²` sequences induce `L²`
  functions), and compact embedding (`isCompactOperator_torusHsInclusion`) is stated for `0 ≤ t < s`.
- **Real regularity in the embedding:** `TorusHsEmbedding` states `summable_inv_fourierWeight` for
  real `(d : ℝ) / 2 < α` and the `C^r` embedding for real `(d : ℝ) < 2 * (s - r)`, strictly
  generalizing integer Sobolev order `m : ℕ`.
- **`1 ≤ k` hypothesis in `TorusPolyharmonicResolvent`:** The upper bound
  `polyharmonicSymbol_upper_bound` and resulting boundedness/compactness of `σ(I + Δ^{2k})` keep
  `hk : 1 ≤ k` (as required by the task). At `k = 0`, `polyharmonicSymbol σ 0 ξ = 2 * σ`
  exceeds `σ * (4π²)^0 * fourierWeight 0 ξ = σ`, and `s + 4 * 0 = s` yields no strict regularity
  gain for compactness.

---

## Mathlib, TauCeti, and library search comparison

- **Mathlib / TauCeti search:** Searched Mathlib and TauCeti for Fourier series on `UnitAddTorus`,
  `Lp` continuous-function embeddings, termwise differentiation (`SmoothSeries`), compact operator
  limits, and Hilbert isometries. Reused `UnitAddTorus.mFourier`, `UnitAddTorus.mFourierLp`,
  `UnitAddTorus.mFourierBasis`, `UnitAddTorus.mFourierCoeff`,
  `UnitAddTorus.hasSum_prod_mFourierCoeff`, `UnitAddTorus.hasSum_mFourier_series_L2`,
  `ContinuousMap.toLp`, `contDiff_tsum`, `iteratedFDeriv_tsum_apply`,
  `isCompactOperator_of_tendsto`, `IsCompactOperator.comp_clm`, `IsCompactOperator.clm_comp`,
  `Real.summable_nat_rpow_inv`, and `Real.sum_mul_le_sqrt_mul_sqrt`. Neither Mathlib nor TauCeti
  already defines `H^s(𝕋ᵈ)`, proves its `C^r`/`C^∞` Fourier-series embedding, or builds the
  periodic polyharmonic resolvent.
- **Library search:** Reused `AnalysisBase.Domains.{torusMeasure, IsPeriodic, partialDeriv,
  cellEquiv, torusQuotient, torusSection, SmoothPeriodic, torusQuotient_integer}`,
  `AnalysisBase.Sobolev.Torus.{W1p, value, gradient, ofSmooth, value_ofSmooth, gradient_ofSmooth}`,
  `AnalysisBase.Sobolev.{torus_mFourierCoeff_gradient, torus_h1_fourier_characterization,
  torus_gradient_parseval}`, `AnalysisBase.FunctionalAnalysis.isCompactOperator_of_finiteDimensional_range`,
  and `PDEBase.laplacian_eq_sum_fderiv_euclidean`.
- **Implementation note:** `Mathlib/Analysis/Fourier/AddCircleMulti.lean` uses a file-local
  `MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩`, which matches `torusMeasure d`
  definitionally (`rfl`) on `UnitAddTorus (Fin d)` whenever `∂torusMeasure d` is kept explicit.

---

## New public definitions requiring owner approval

All **26 new public `def`/`structure` declarations** introduced across the three files (also
highlighted in `docs/proposals/TORUS-FOURIER-HS.md`):

- **`AnalysisBase.Sobolev.TorusFourierHs` (13):** `fourierWeight`, `torusFourierCoeff`,
  `MemTorusHs`, `TorusHs` (`toL2`, `mem`), `torusHsToWeightedL2`, `torusHsOfHermitian`,
  `torusCosMode`, `torusSinMode`, `torusTrigPolySubmodule`, `torusHsInclusion`,
  `torusHsZeroEquivL2`, `torusHsToL2`, `torusHsOneEquivW12`.
- **`AnalysisBase.Sobolev.TorusHsEmbedding` (4):** `torusModeComplex`, `torusFourierSeriesRep`,
  `torusFourierSeriesRepOnTorus`, `torusHsEmbeddingConst`.
- **`PDEBase.Elliptic.TorusPolyharmonicResolvent` (9):** `polyharmonicSymbol`, `polyharmonicOp`,
  `polyharmonicResolvent`, `polyharmonicOpEquiv`, `polyharmonicResolventOnHs`,
  `polyharmonicResolventOnL2`, `smoothPeriodicPartial`, `smoothPeriodicLaplacian`,
  `smoothPeriodicToTorusHs`.

---

## Verifications run

1. **`python3 tools/mfg.py preflight`:** exited `0`
   - Output: `Pre-flight: no problems found. This doesn't compile anything: mfg.py check does.`
   - Advisory warning only: `lean/AnalysisBase/Sobolev/TorusFourierHs.lean: the file has 1299 lines, over about 1000: consider splitting it`.
2. **`python3 tools/mfg.py with-slot --light --purpose "verify TORUS-FOURIER-HS" -- sh -c 'lake build AnalysisBase.Sobolev.TorusFourierHs AnalysisBase.Sobolev.TorusHsEmbedding PDEBase.Elliptic.TorusPolyharmonicResolvent check_axioms && lake exe check_axioms AnalysisBase.Sobolev.TorusFourierHs AnalysisBase.Sobolev.TorusHsEmbedding PDEBase.Elliptic.TorusPolyharmonicResolvent'`:** exited `0`
   - Output: `Build completed successfully (9070 jobs).`
   - Output: `check_axioms: OK (795 declarations)` (0 `sorry`, only `[propext, Classical.choice, Quot.sound]`).
3. **Proposal verbatim & uniqueness verification (`python3 -c ...`):** exited `0`
   - `Total Lean public decls: 89`
   - `Listed in proposal: 89`
   - `Proposed note names: 89 (duplicates=[])`
   - `Mismatched=0, Unlisted=0, Collisions=[]`
