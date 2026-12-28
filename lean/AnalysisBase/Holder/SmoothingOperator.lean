/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Holder.SmoothingKernel
import AnalysisBase.Holder.CkSpace
import AnalysisBase.Holder.TaylorJets
import AnalysisBase.Holder.HolderInterpolation
import AnalysisBase.Holder.MultiIndexTaylor

/-! # Smoothing operators with vanishing moments and Hölder estimates

Convolution smoothing operators `S_θ u = u ⋆ (θ^n χ(θ • ·))` on `EuclideanSpace ℝ (Fin n)` with
values in a real Banach space `F`, together with their commutator with `iteratedFDeriv`, bundled
`C^{j,β}` mapping `smoothingCLM`, and the uniform, regularity-gain, and high-order approximation
estimates in `CkHolderSpace`:

* `smoothingOperator`, `smoothingOperator_eq_integral`, `smoothingOperator_eq_integral_rescaled`:
  definition and integral representations.
* `iteratedFDeriv_smoothingOperator`: derivatives commute with `S_θ` for `C^k` functions with
  globally bounded derivatives up to order `k`.
* `contDiff_smoothingOperator`, `norm_iteratedFDeriv_smoothingOperator_le`,
  `memCkHolder_smoothingOperator`, `smoothingCLM`: smoothness and boundedness of `S_θ` into
  `CkHolderSpace j β` for any `j : ℕ`, `β ≤ 1`, when `χ ∈ C_c^∞(ℝⁿ)`.
* `norm_smoothingCLM_le`: uniform bound `‖S_θ u‖_{k,α} ≤ (∫ |χ|) * ‖u‖_{k,α}` for all `θ > 0`.
* `exists_norm_smoothingCLM_le_rpow`: regularity gain `‖S_θ u‖_{j,β} ≤ C * θ^{b - a} * ‖u‖_{k,α}`
  for `a = k + α ≤ j + β = b` and `θ ≥ 1`.
* `exists_norm_sub_smoothingCLM_le_rpow`: high-order approximation
  `‖u - S_θ u‖_{k,α} ≤ C * θ^{a - b} * ‖u‖_{j,β}` when `χ` has vanishing moments of order `N`
  and `a ≤ b ≤ k + N + 1`, `θ ≥ 1`.
* `smoothingOperator_translate`, `smoothingOperator_periodic`: translation and periodicity
  invariance.
-/

open Filter Metric MeasureTheory Set Topology

open scoped BoundedContinuousFunction ContDiff Convolution Nat NNReal

namespace AnalysisBase.Holder

noncomputable section

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma integrable_smul_rescaled {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {χ : Eu n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (θ : ℝ) {g : Eu n → G} (hg : Continuous g) (x : Eu n) :
    Integrable (fun z : Eu n => χ z • g (x - θ⁻¹ • z)) volume :=
  (hχ.continuous.smul (hg.comp (continuous_const.sub
    (continuous_id.const_smul θ⁻¹)))).integrable_of_hasCompactSupport hχc.smul_right

private lemma integrable_abs_mul_rpow {n : ℕ}
    {χ : Eu n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun z : Eu n => |χ z| * ‖z‖ ^ q) volume :=
  (hχ.continuous.abs.mul
    (continuous_norm.rpow_const fun _ => Or.inr hq)).integrable_of_hasCompactSupport
    hχc.abs.mul_right

/-! ### Definition and integral forms -/

/-- Smoothing operator `S_θ u = (y ↦ θ^n χ(θ • y)) ⋆ u` for `χ : EuclideanSpace ℝ (Fin n) → ℝ`
and `θ : ℝ`. -/
noncomputable def smoothingOperator {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) (u : EuclideanSpace ℝ (Fin n) → F) :
    EuclideanSpace ℝ (Fin n) → F :=
  (fun y => θ ^ n * χ (θ • y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u

/-- Direct integral representation `smoothingOperator χ θ u x = ∫ y, (θ^n χ(θ y)) • u (x - y)`. -/
theorem smoothingOperator_eq_integral {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) (u : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothingOperator χ θ u x = ∫ y, (θ ^ n * χ (θ • y)) • u (x - y) := by
  simp [smoothingOperator, MeasureTheory.convolution_def]

/-- Rescaled integral form `smoothingOperator χ θ u x = ∫ z, χ z • u (x - θ⁻¹ z)` for `0 < θ`. -/
theorem smoothingOperator_eq_integral_rescaled {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) {θ : ℝ} (hθ : 0 < θ) (u : EuclideanSpace ℝ (Fin n) → F)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothingOperator χ θ u x = ∫ z, χ z • u (x - θ⁻¹ • z) := by
  rw [smoothingOperator_eq_integral]
  have hpt : ∀ y : Eu n,
      (θ ^ n * χ (θ • y)) • u (x - y) = θ ^ n • (χ (θ • y) • u (x - θ⁻¹ • (θ • y))) :=
    fun y => by rw [inv_smul_smul₀ hθ.ne', smul_smul]
  simp_rw [hpt, integral_smul]
  rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun z : Eu n => χ z • u (x - θ⁻¹ • z)) θ (hR := hθ.le),
    finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ (pow_pos hθ n).ne', one_smul]

/-! ### Moments kill Taylor polynomials and derivatives commute with `S_θ` -/

private lemma integral_smul_taylorPoly_eq {n N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : Eu n → ℝ} (hχ : IsSmoothingKernel N χ)
    {u : Eu n → F} {x : Eu n} (hu : ContDiffAt ℝ N u x) (c : ℝ) :
    ∫ y, χ y • taylorPoly N u x (x + c • y) = u x := by
  let s : Finset (Fin n →₀ ℕ) :=
    (Finset.range (N + 1)).biUnion fun j => (Finset.univ : Finset (Fin n)).finsuppAntidiag j
  let w : (Fin n →₀ ℕ) → Eu n → F := fun α y =>
    (c ^ α.degree * ((α.prod fun _ m => m ! : ℝ))⁻¹ * ((∏ j : Fin n, y j ^ α j) * χ y)) •
      multiIndexDeriv α u x
  have htexp : ∀ y : Eu n, χ y • taylorPoly N u x (x + c • y) = ∑ α ∈ s, w α y := fun y => by
    rw [taylorPoly_add_eq_sum_multiIndexDeriv hu (le_refl _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hprod : (∏ j : Fin n, (c • y) j ^ α j) = c ^ α.degree * ∏ j : Fin n, y j ^ α j := by
      have h1 : ∀ j : Fin n, (c • y) j ^ α j = c ^ α j * y j ^ α j := fun j => by
        rw [PiLp.smul_apply, smul_eq_mul, mul_pow]
      have hdeg : ∑ j : Fin n, α j = α.degree := (Finsupp.degree_eq_sum α).symm
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    dsimp only [w]
    rw [hprod, smul_smul, smul_smul]; congr 1; ring
  have hint : ∀ α ∈ s, Integrable (w α) := fun α _ =>
    ((continuous_const.mul ((continuous_finsetProd _ fun j _ =>
      (PiLp.continuous_apply 2 _ j).pow (α j)).mul
      hχ.contDiff.continuous)).smul continuous_const).integrable_of_hasCompactSupport
      ((hχ.hasCompactSupport.mul_left).mul_left).smul_right
  simp_rw [htexp]
  rw [integral_finsetSum _ hint]
  have hterm : ∀ α ∈ s, (∫ y : Eu n, w α y) = if α = 0 then u x else 0 := fun α hα => by
    dsimp only [w]
    rw [integral_smul_const, integral_const_mul]
    by_cases h0 : α = 0
    · subst h0
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul,
        map_zero, mul_one, hχ.integral_eq_one, multiIndexDeriv_zero, ↓reduceIte]
      simp [Finsupp.prod]
    · have h1 : 1 ≤ α.degree := Nat.succ_le_of_lt
        (Nat.pos_of_ne_zero fun hd => h0 ((Finsupp.degree_eq_zero_iff α).mp hd))
      have hle : α.degree ≤ N := by
        rcases Finset.mem_biUnion.mp hα with ⟨j, hj, hmem⟩
        have hdj : α.degree = j := by
          rw [Finsupp.degree_eq_sum]
          exact (Finset.mem_finsuppAntidiag.mp hmem).1
        have hjlt : j < N + 1 := Finset.mem_range.mp hj
        omega
      rw [ite_eq_right_iff.mpr fun h => (h0 h).elim, hχ.moment_eq_zero α h1 hle, mul_zero,
        zero_smul]
  have hmem0 : (0 : Fin n →₀ ℕ) ∈ s := Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr
    (Nat.succ_pos N), Finset.mem_finsuppAntidiag.mpr ⟨by simp, fun _ _ => Finset.mem_univ _⟩⟩
  simp [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', hmem0]

private lemma hasFDerivAt_smoothingOperator {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {χ : Eu n → ℝ} (hχ : Integrable χ) {θ : ℝ} (hθ : 0 < θ)
    {g : Eu n → G} (hg : ContDiff ℝ 1 g)
    (hbdd0 : ∃ M₀ : ℝ, ∀ x : Eu n, ‖g x‖ ≤ M₀)
    (hbdd1 : ∃ M₁ : ℝ, ∀ x : Eu n, ‖fderiv ℝ g x‖ ≤ M₁) (x₀ : Eu n) :
    HasFDerivAt (smoothingOperator χ θ g) (smoothingOperator χ θ (fderiv ℝ g) x₀) x₀ := by
  have heq : smoothingOperator χ θ g = fun x => ∫ z, χ z • g (x - θ⁻¹ • z) :=
    funext (smoothingOperator_eq_integral_rescaled χ hθ g)
  rw [heq, smoothingOperator_eq_integral_rescaled χ hθ (fderiv ℝ g) x₀]
  obtain ⟨M₀, hM₀⟩ := hbdd0
  obtain ⟨M₁, hM₁⟩ := hbdd1
  let F : Eu n → Eu n → G := fun x z => χ z • g (x - θ⁻¹ • z)
  let F' : Eu n → Eu n → (Eu n →L[ℝ] G) := fun x z => χ z • fderiv ℝ g (x - θ⁻¹ • z)
  have hF_meas : ∀ x : Eu n, AEStronglyMeasurable (F x) volume := fun x =>
    hχ.aestronglyMeasurable.smul (hg.continuous.comp
      (continuous_const.sub (continuous_id.const_smul θ⁻¹))).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume :=
    (hχ.norm.const_mul (max M₀ 0)).mono' (hF_meas x₀) (Eventually.of_forall fun z => by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM₀ _).trans (le_max_left _ _)) (abs_nonneg _))
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    hχ.aestronglyMeasurable.smul ((hg.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub (continuous_id.const_smul θ⁻¹))).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, ∀ x ∈ (univ : Set (Eu n)), ‖F' x z‖ ≤ max M₁ 0 * ‖χ z‖ :=
    Eventually.of_forall fun z x _ => by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM₁ _).trans (le_max_left _ _))
        (Real.norm_eq_abs _ ▸ abs_nonneg _)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbound (hχ.norm.const_mul (max M₁ 0))
    (Eventually.of_forall fun z x _ => ?_)
  have h1 := ((hg.differentiable one_ne_zero (x - θ⁻¹ • z)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (θ⁻¹ • z))).const_smul (χ z)
  rw [ContinuousLinearMap.comp_id] at h1
  exact h1

/-- Derivatives commute with `smoothingOperator` for `C^k` functions whose derivatives up to order
`k` are globally bounded (requiring only `Integrable χ` and `0 < θ`). -/
theorem iteratedFDeriv_smoothingOperator {n k m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : Integrable χ) {θ : ℝ} (hθ : 0 < θ)
    {u : EuclideanSpace ℝ (Fin n) → F} (hu : ContDiff ℝ k u)
    (hbdd : ∀ r ≤ k, ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ r u x‖ ≤ M)
    (hm : m ≤ k) (x : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ m (smoothingOperator χ θ u) x =
      smoothingOperator χ θ (iteratedFDeriv ℝ m u) x := by
  induction m generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    dsimp only [Function.comp_def]
    let e0 := (continuousMultilinearCurryFin0 ℝ (Eu n) F).symm
    let e := e0.toContinuousLinearEquiv
    rw [smoothingOperator_eq_integral_rescaled χ hθ u x,
      smoothingOperator_eq_integral_rescaled χ hθ (fun y => e0 (u y)) x]
    change e (∫ z : Eu n, χ z • u (x - θ⁻¹ • z)) =
      ∫ z : Eu n, χ z • e (u (x - θ⁻¹ • z))
    rw [← e.integral_comp_comm
      (fun z : Eu n => χ z • u (x - θ⁻¹ • z)) (μ := volume)]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp [e])
  | succ m ih =>
    have hmk : m ≤ k := Nat.le_of_succ_le hm
    have ihfun : iteratedFDeriv ℝ m (smoothingOperator χ θ u) =
        smoothingOperator χ θ (iteratedFDeriv ℝ m u) := funext fun y => ih hmk y
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    dsimp only [Function.comp_def]
    rw [ihfun]
    have hcd1 : ContDiff ℝ 1 (iteratedFDeriv ℝ m u) :=
      hu.iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + m ≤ k))
    have hbd1 : ∃ M₁ : ℝ, ∀ y : Eu n, ‖fderiv ℝ (iteratedFDeriv ℝ m u) y‖ ≤ M₁ := by
      obtain ⟨M₁, hM₁⟩ := hbdd (m + 1) hm
      exact ⟨M₁, fun y => by simpa only [norm_fderiv_iteratedFDeriv] using hM₁ y⟩
    rw [(hasFDerivAt_smoothingOperator hχ hθ hcd1 (hbdd m hmk) hbd1 x).fderiv]
    let e0 := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Eu n) F).symm
    let e := e0.toContinuousLinearEquiv
    rw [smoothingOperator_eq_integral_rescaled χ hθ (fderiv ℝ (iteratedFDeriv ℝ m u)) x,
      smoothingOperator_eq_integral_rescaled χ hθ
        (fun y => e0 (fderiv ℝ (iteratedFDeriv ℝ m u) y)) x]
    change e (∫ z : Eu n, χ z • fderiv ℝ (iteratedFDeriv ℝ m u) (x - θ⁻¹ • z)) =
      ∫ z : Eu n, χ z • e (fderiv ℝ (iteratedFDeriv ℝ m u) (x - θ⁻¹ • z))
    rw [← e.integral_comp_comm
      (fun z : Eu n => χ z • fderiv ℝ (iteratedFDeriv ℝ m u) (x - θ⁻¹ • z)) (μ := volume)]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp [e])

/-! ### Derivatives on the kernel and the bundled operator `smoothingCLM` -/

private lemma fderiv_conv_lsmul_apply {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : Eu n → ℝ} (hf : ContDiff ℝ 1 f) (hcf : HasCompactSupport f)
    {u : Eu n → G} (hu : LocallyIntegrable u volume) (x v : Eu n) :
    fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x v =
      ∫ y, (fderiv ℝ f y v) • u (x - y) := by
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := G)
  rw [(hcf.hasFDerivAt_convolution_left L hf hu x).fderiv, convolution_def]
  have hint : ConvolutionExistsAt (fderiv ℝ f) u x (L.precompL (Eu n)) volume :=
    ((hcf.fderiv ℝ).convolutionExists_left (L.precompL (Eu n))
      (hf.continuous_fderiv one_ne_zero) hu) x
  rw [ContinuousLinearMap.integral_apply hint v]
  rfl

private lemma iteratedFDeriv_conv_lsmul {n m : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : Eu n → ℝ} (hf : ContDiff ℝ m f) (hcf : HasCompactSupport f)
    {u : Eu n → G} (hu : LocallyIntegrable u volume)
    (x : Eu n) (v : Fin m → Eu n) :
    iteratedFDeriv ℝ m (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x v =
      ∫ y, (iteratedFDeriv ℝ m f y v) • u (x - y) := by
  induction m generalizing f x with
  | zero =>
    simp [iteratedFDeriv_zero_apply, convolution_def]
  | succ m ih =>
    have hF : ContDiff ℝ (m + 1 : ℕ) (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) := by
      exact_mod_cast hcf.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (by exact_mod_cast hf : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) f) hu
    have hdiff : Differentiable ℝ
        (iteratedFDeriv ℝ m (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)) :=
      hF.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)
    let fm : Eu n → ℝ := fun z => iteratedFDeriv ℝ m f z (Fin.tail v)
    have hfm1 : ContDiff ℝ 1 fm :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Eu n) ℝ
        (Fin.tail v)).contDiff.comp (hf.iteratedFDeriv_right
          (by exact_mod_cast (Nat.add_comm 1 m).le))
    have hfmc : HasCompactSupport fm :=
      (hcf.iteratedFDeriv m).comp_left (g := ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin m => Eu n) ℝ (Fin.tail v)) (map_zero _)
    have hih : (fun y => iteratedFDeriv ℝ m
        (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) y (Fin.tail v)) =
        fm ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
      ext y; rw [ih (hf.of_le (by exact_mod_cast Nat.le_succ m)) hcf y (Fin.tail v)]; rfl
    have hdf : Differentiable ℝ (iteratedFDeriv ℝ m f) :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m)
    rw [(hdiff x).iteratedFDeriv_succ_apply_left', hih,
      fderiv_conv_lsmul_apply hfm1 hfmc hu x (v 0)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [fm]
    rw [← (hdf y).iteratedFDeriv_succ_apply_left']

private lemma integral_iteratedFDeriv_eq_zero {n r : ℕ} (hr : 1 ≤ r)
    {f : Eu n → ℝ} (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (v : Fin r → Eu n) :
    ∫ y, iteratedFDeriv ℝ r f y v = 0 := by
  let u1 : Eu n → ℝ := fun _ => 1
  have hconst : (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u1) = fun _ => ∫ y, f y := by
    ext x; simp [convolution_def, u1]
  have h1 := iteratedFDeriv_conv_lsmul (hf.of_le (WithTop.coe_le_coe.mpr le_top)) hcf
    (continuous_const : Continuous u1).locallyIntegrable 0 v
  rw [hconst, iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hr)] at h1
  simpa [u1] using h1.symm

/-- For `χ ∈ C_c^∞(ℝⁿ)`, `0 < θ`, and `u : EuclideanSpace ℝ (Fin n) →ᵇ F`,
`smoothingOperator χ θ u` is infinitely differentiable. -/
theorem contDiff_smoothingOperator {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {θ : ℝ} (hθ : 0 < θ) (u : EuclideanSpace ℝ (Fin n) →ᵇ F) :
    ContDiff ℝ ∞ (smoothingOperator χ θ u) :=
  ((hχc.comp_smul hθ.ne').mul_left).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (contDiff_const.mul (hχ.comp (contDiff_id.const_smul θ))) u.continuous.locallyIntegrable

/-- Explicit derivative sup-norm bound `‖D^m (S_θ u)(x)‖ ≤ (∫ ‖D^m(θⁿ χ(θ·))‖) ‖u‖` for
`u : EuclideanSpace ℝ (Fin n) →ᵇ F`. -/
theorem norm_iteratedFDeriv_smoothingOperator_le {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {θ : ℝ} (hθ : 0 < θ) (u : EuclideanSpace ℝ (Fin n) →ᵇ F) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ m (smoothingOperator χ θ u) x‖ ≤
      (∫ y, ‖iteratedFDeriv ℝ m (fun z => θ ^ n * χ (θ • z)) y‖) * ‖u‖ := by
  let χθ : Eu n → ℝ := fun z => θ ^ n * χ (θ • z)
  have hcd_sc : ContDiff ℝ m χθ :=
    (contDiff_const.mul (hχ.comp (contDiff_id.const_smul θ))).of_le (WithTop.coe_le_coe.mpr le_top)
  have hsupp_sc : HasCompactSupport χθ := (hχc.comp_smul hθ.ne').mul_left
  have hint_norm : Integrable (fun y => ‖iteratedFDeriv ℝ m χθ y‖) volume :=
    (hcd_sc.continuous_iteratedFDeriv le_rfl).norm.integrable_of_hasCompactSupport
      (hsupp_sc.iteratedFDeriv m).norm
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg u)) fun v => ?_
  rw [smoothingOperator, iteratedFDeriv_conv_lsmul hcd_sc hsupp_sc u.continuous.locallyIntegrable x
      v]
  have hpt : ∀ y : Eu n,
      ‖(iteratedFDeriv ℝ m χθ y v) • u (x - y)‖ ≤
        ‖iteratedFDeriv ℝ m χθ y‖ * (‖u‖ * ∏ i : Fin m, ‖v i‖) := fun y => by
    rw [norm_smul, Real.norm_eq_abs]
    calc |iteratedFDeriv ℝ m χθ y v| * ‖u (x - y)‖
        ≤ (‖iteratedFDeriv ℝ m χθ y‖ * ∏ i : Fin m, ‖v i‖) * ‖u‖ :=
          mul_le_mul ((iteratedFDeriv ℝ m χθ y).le_opNorm v) (u.norm_coe_le_norm _)
            (norm_nonneg _) (mul_nonneg (norm_nonneg _)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      _ = ‖iteratedFDeriv ℝ m χθ y‖ * (‖u‖ * ∏ i : Fin m, ‖v i‖) := by ring
  have hint_fn : Integrable (fun y => (iteratedFDeriv ℝ m χθ y v) • u (x - y)) volume := by
    refine (hint_norm.mul_const (‖u‖ * ∏ i : Fin m, ‖v i‖)).mono' ?_ (Eventually.of_forall hpt)
    have hcont : Continuous fun y => (iteratedFDeriv ℝ m χθ y v) • u (x - y) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Eu n) ℝ v).continuous.comp
        (hcd_sc.continuous_iteratedFDeriv le_rfl)).smul
        (u.continuous.comp (continuous_const.sub continuous_id))
    exact hcont.aestronglyMeasurable
  calc ‖∫ y, (iteratedFDeriv ℝ m χθ y v) • u (x - y)‖
      ≤ ∫ y, ‖(iteratedFDeriv ℝ m χθ y v) • u (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖iteratedFDeriv ℝ m χθ y‖ * (‖u‖ * ∏ i : Fin m, ‖v i‖) :=
        integral_mono hint_fn.norm (hint_norm.mul_const _) hpt
    _ = (∫ y, ‖iteratedFDeriv ℝ m χθ y‖) * ‖u‖ * ∏ i : Fin m, ‖v i‖ := by
        rw [integral_mul_const, mul_assoc]

/-- For `χ ∈ C_c^∞(ℝⁿ)`, `0 < θ`, and `u : EuclideanSpace ℝ (Fin n) →ᵇ F`, `S_θ u` lies in
`MemCkHolder j β` for every `j : ℕ` and every `β ≤ 1`. -/
theorem memCkHolder_smoothingOperator {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {θ : ℝ} (hθ : 0 < θ) (u : EuclideanSpace ℝ (Fin n) →ᵇ F) (j : ℕ) {β : ℝ≥0} (hβ : β ≤ 1) :
    MemCkHolder j β (smoothingOperator χ θ u) := by
  have hcd : ContDiff ℝ (j + 1 : ℕ) (smoothingOperator χ θ u) :=
    (contDiff_smoothingOperator hχ hχc hθ u).of_le (WithTop.coe_le_coe.mpr le_top)
  let M : ℕ → ℝ := fun m => (∫ y, ‖iteratedFDeriv ℝ m (fun z => θ ^ n * χ (θ • z)) y‖) * ‖u‖
  have hbd : ∀ m ≤ j + 1, ∀ x : Eu n, ‖iteratedFDeriv ℝ m (smoothingOperator χ θ u) x‖ ≤ M m :=
    fun m _ x => norm_iteratedFDeriv_smoothingOperator_le hχ hχc hθ u m x
  exact MemCkHolder.of_bounds (hcd.of_le (by exact_mod_cast Nat.le_succ j)) M
    (fun m hm => hbd m (hm.trans (Nat.le_succ j)))
    (holderWith_iteratedFDeriv_of_lt hβ hcd (Nat.lt_succ_self j)
      (hbd j (Nat.le_succ j)) (hbd (j + 1) le_rfl))

/-- Bundled smoothing operator as a continuous linear map
`(EuclideanSpace ℝ (Fin n) →ᵇ F) →L[ℝ] CkHolderSpace j β (EuclideanSpace ℝ (Fin n)) F`
for `χ ∈ C_c^∞(ℝⁿ)`, `0 < θ`, and `β ≤ 1`. -/
noncomputable def smoothingCLM {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {θ : ℝ} (hθ : 0 < θ) (j : ℕ) {β : ℝ≥0} (hβ : β ≤ 1) :
    (EuclideanSpace ℝ (Fin n) →ᵇ F) →L[ℝ] CkHolderSpace j β (EuclideanSpace ℝ (Fin n)) F :=
  let I : ℕ → ℝ := fun m => ∫ y, ‖iteratedFDeriv ℝ m (fun z => θ ^ n * χ (θ • z)) y‖
  let K : ℝ := (∑ m : Fin (j + 1), I m.1) + max (I (j + 1)) (2 * I j)
  LinearMap.mkContinuous
    { toFun := fun u => ⟨smoothingOperator χ θ u, memCkHolder_smoothingOperator hχ hχc hθ u j hβ⟩
      map_add' := fun u v => CkHolderSpace.ext fun x => by
        change smoothingOperator χ θ ⇑(u + v) x =
          smoothingOperator χ θ u x + smoothingOperator χ θ v x
        rw [smoothingOperator_eq_integral, smoothingOperator_eq_integral,
          smoothingOperator_eq_integral]
        have hconv : ∀ w : Eu n →ᵇ F, Integrable
            (fun y : Eu n => (θ ^ n * χ (θ • y)) • w (x - y)) volume := fun w =>
          ((hχc.comp_smul hθ.ne').mul_left).convolutionExists_left
            (ContinuousLinearMap.lsmul ℝ ℝ)
            (contDiff_const.mul (hχ.comp (contDiff_id.const_smul θ))).continuous
            w.continuous.locallyIntegrable x
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, smul_add]
        exact integral_add (hconv u) (hconv v)
      map_smul' := fun c u => CkHolderSpace.ext fun x => by
        change smoothingOperator χ θ ⇑(c • u) x = c • smoothingOperator χ θ u x
        rw [smoothingOperator_eq_integral, smoothingOperator_eq_integral]
        simp only [BoundedContinuousFunction.coe_smul]
        simp_rw [smul_comm (θ ^ n * χ (θ • _)) c]
        rw [integral_smul] }
    K fun u => by
      have hcd : ContDiff ℝ (j + 1 : ℕ) (smoothingOperator χ θ u) :=
        (contDiff_smoothingOperator hχ hχc hθ u).of_le (WithTop.coe_le_coe.mpr le_top)
      have hbd : ∀ m ≤ j + 1, ∀ x : Eu n,
          ‖iteratedFDeriv ℝ m (smoothingOperator χ θ u) x‖ ≤ I m * ‖u‖ := fun m _ x =>
        norm_iteratedFDeriv_smoothingOperator_le hχ hχc hθ u m x
      have hhol := holderWith_iteratedFDeriv_of_lt hβ hcd (Nat.lt_succ_self j)
        (hbd j (Nat.le_succ j)) (hbd (j + 1) le_rfl)
      change ‖CkHolderSpace.ofBounds (smoothingOperator χ θ u)
        (hcd.of_le (by exact_mod_cast Nat.le_succ j)) (fun m => I m * ‖u‖)
        (fun m hm => hbd m (hm.trans (Nat.le_succ j))) hhol‖ ≤ K * ‖u‖
      refine (CkHolderSpace.norm_ofBounds_le _ _ _ _ _).trans ?_
      have hI : ∀ m, 0 ≤ I m := fun m => integral_nonneg fun _ => norm_nonneg _
      have hmax : max (I (j + 1) * ‖u‖) (2 * (I j * ‖u‖)) =
          max (I (j + 1)) (2 * I j) * ‖u‖ := by
        rw [← mul_assoc 2, ← max_mul_of_nonneg _ _ (norm_nonneg u)]
      have hcoe : (Real.toNNReal (max (I (j + 1) * ‖u‖) (2 * (I j * ‖u‖))) : ℝ) =
          max (I (j + 1)) (2 * I j) * ‖u‖ := by
        rw [hmax, Real.coe_toNNReal _ (mul_nonneg (le_max_of_le_left (hI _)) (norm_nonneg u))]
      rw [hcoe, ← Finset.sum_mul, ← add_mul]

/-- Pointwise application of `smoothingCLM`. -/
@[simp]
theorem smoothingCLM_apply {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {θ : ℝ} (hθ : 0 < θ) (j : ℕ) {β : ℝ≥0} (hβ : β ≤ 1)
    (u : EuclideanSpace ℝ (Fin n) →ᵇ F) (x : EuclideanSpace ℝ (Fin n)) :
    smoothingCLM hχ hχc hθ j hβ u x = smoothingOperator χ θ u x := rfl

/-! ### Higher derivative identities and kernel scaling helpers -/

private lemma norm_iteratedFDeriv_iteratedFDeriv {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (k r : ℕ) (f : Eu n → F) (x : Eu n),
      ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ k f) x‖ = ‖iteratedFDeriv ℝ (k + r) f x‖
  | 0, r, f, x => by
    rw [Nat.zero_add, iteratedFDeriv_zero_eq_comp,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
  | k + 1, r, f, x => by
    have h1 : iteratedFDeriv ℝ (k + 1) f =
        (continuousMultilinearCurryRightEquiv' ℝ k (Eu n) F).symm ∘
          iteratedFDeriv ℝ k (fderiv ℝ f) := funext fun _ => iteratedFDeriv_succ_eq_comp_right
    rw [h1, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      norm_iteratedFDeriv_iteratedFDeriv k r (fderiv ℝ f) x, norm_iteratedFDeriv_fderiv,
      Nat.add_right_comm]

private lemma norm_iteratedFDeriv_comp_lie_sub {n : ℕ} {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : G ≃ₗᵢ[ℝ] H) (r : ℕ) (f : Eu n → G) (x y : Eu n) :
    ‖iteratedFDeriv ℝ r (e ∘ f) x - iteratedFDeriv ℝ r (e ∘ f) y‖ =
      ‖iteratedFDeriv ℝ r f x - iteratedFDeriv ℝ r f y‖ := by
  have he : ∀ z, iteratedFDeriv ℝ r (e ∘ f) z =
      (e : G →L[ℝ] H).compContinuousMultilinearMap (iteratedFDeriv ℝ r f z) :=
    fun z => e.toContinuousLinearEquiv.iteratedFDeriv_comp_left
  rw [he x, he y]
  have hsub :
      (e : G →L[ℝ] H).compContinuousMultilinearMap (iteratedFDeriv ℝ r f x) -
        (e : G →L[ℝ] H).compContinuousMultilinearMap (iteratedFDeriv ℝ r f y) =
        (e : G →L[ℝ] H).compContinuousMultilinearMap
          (iteratedFDeriv ℝ r f x - iteratedFDeriv ℝ r f y) := by
    ext v; simp [map_sub]
  rw [hsub]
  exact LinearIsometry.norm_compContinuousMultilinearMap e.toLinearIsometry _

private lemma norm_iteratedFDeriv_iteratedFDeriv_sub {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (k r : ℕ) (f : Eu n → F) (x y : Eu n),
      ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ k f) x -
          iteratedFDeriv ℝ r (iteratedFDeriv ℝ k f) y‖ =
        ‖iteratedFDeriv ℝ (k + r) f x - iteratedFDeriv ℝ (k + r) f y‖
  | 0, r, f, x, y => by
    rw [Nat.zero_add, iteratedFDeriv_zero_eq_comp, norm_iteratedFDeriv_comp_lie_sub]
  | k + 1, r, f, x, y => by
    have h1 : iteratedFDeriv ℝ (k + 1) f =
        (continuousMultilinearCurryRightEquiv' ℝ k (Eu n) F).symm ∘
          iteratedFDeriv ℝ k (fderiv ℝ f) := funext fun _ => iteratedFDeriv_succ_eq_comp_right
    rw [h1, norm_iteratedFDeriv_comp_lie_sub,
      norm_iteratedFDeriv_iteratedFDeriv_sub k r (fderiv ℝ f) x y, Nat.add_right_comm]
    let e' := (continuousMultilinearCurryRightEquiv' ℝ (k + r) (Eu n) F).symm
    have hx : iteratedFDeriv ℝ (k + r + 1) f x = e' (iteratedFDeriv ℝ (k + r) (fderiv ℝ f) x) :=
      iteratedFDeriv_succ_eq_comp_right
    have hy : iteratedFDeriv ℝ (k + r + 1) f y = e' (iteratedFDeriv ℝ (k + r) (fderiv ℝ f) y) :=
      iteratedFDeriv_succ_eq_comp_right
    rw [hx, hy, ← map_sub, e'.norm_map]

private lemma integrable_norm_iteratedFDeriv_mul_rpow {n m : ℕ}
    {χ : Eu n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun z : Eu n => ‖iteratedFDeriv ℝ m χ z‖ * ‖z‖ ^ r) volume :=
  (((hχ.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedFDeriv le_rfl).norm.mul
    (continuous_norm.rpow_const fun _ => Or.inr hr)).integrable_of_hasCompactSupport
    (hχc.iteratedFDeriv m).norm.mul_right

private lemma integral_norm_iteratedFDeriv_mul_rpow_scale {n m : ℕ}
    {χ : Eu n → ℝ} (hχ : ContDiff ℝ ∞ χ) {θ : ℝ} (hθ : 0 < θ) {r : ℝ} :
    ∫ y : Eu n, ‖iteratedFDeriv ℝ m (fun z => θ ^ n * χ (θ • z)) y‖ * ‖y‖ ^ r =
      θ ^ ((m : ℝ) - r) * ∫ z : Eu n, ‖iteratedFDeriv ℝ m χ z‖ * ‖z‖ ^ r := by
  have hcd_sc : ContDiff ℝ ∞ (fun z : Eu n => χ (θ • z)) :=
    hχ.comp (contDiff_id.const_smul θ)
  have hpt : ∀ y : Eu n,
      ‖iteratedFDeriv ℝ m (fun z => θ ^ n * χ (θ • z)) y‖ * ‖y‖ ^ r =
        (θ ^ m * (θ⁻¹) ^ r) * (θ ^ n * (‖iteratedFDeriv ℝ m χ (θ • y)‖ * ‖θ • y‖ ^ r)) := by
    intro y
    have hfd1 : iteratedFDeriv ℝ m (fun z => θ ^ n * χ (θ • z)) y =
        θ ^ n • iteratedFDeriv ℝ m (fun z => χ (θ • z)) y := by
      change iteratedFDeriv ℝ m (fun z => θ ^ n • χ (θ • z)) y = _
      exact iteratedFDeriv_const_smul_apply'
          (hcd_sc.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    have hfd2 : iteratedFDeriv ℝ m (fun z => χ (θ • z)) y =
        θ ^ m • iteratedFDeriv ℝ m χ (θ • y) :=
      congrFun (iteratedFDeriv_comp_const_smul (i := m) (f := χ) θ
        (hχ.of_le (WithTop.coe_le_coe.mpr le_top))) y
    have hy : ‖y‖ ^ r = (θ⁻¹) ^ r * ‖θ • y‖ ^ r := by
      have hnorm : ‖y‖ = θ⁻¹ * ‖θ • y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hθ.le, ← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]
      rw [hnorm, Real.mul_rpow (inv_nonneg.mpr hθ.le) (norm_nonneg _)]
    rw [hfd1, hfd2, norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hθ.le _),
      Real.norm_of_nonneg (pow_nonneg hθ.le _), hy]
    ring
  simp_rw [hpt, integral_const_mul]
  rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun z : Eu n => ‖iteratedFDeriv ℝ m χ z‖ * ‖z‖ ^ r) θ (hR := hθ.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc (θ ^ n),
    mul_inv_cancel₀ (pow_pos hθ n).ne', one_mul]
  congr 1
  rw [← Real.rpow_natCast θ m, ← Real.rpow_neg_eq_inv_rpow θ r, ← Real.rpow_add hθ, sub_eq_add_neg]

private lemma nnHolderNorm_le_rpow_scaled {n k : ℕ} {α : ℝ≥0} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Eu n → F} (hα : α ≤ 1)
    (hf : ContDiff ℝ (k + 1) f) {θ M C₀ C₁ p q : ℝ} (hθ : 0 < θ) (hM : 0 < M)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (h0 : ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ (C₀ + 1) * θ ^ p * M)
    (h1 : ∀ x, ‖iteratedFDeriv ℝ (k + 1) f x‖ ≤ (C₁ + 1) * θ ^ q * M) :
    (nnHolderNorm α (iteratedFDeriv ℝ k f) : ℝ) ≤
      (2 ^ (1 - (α : ℝ)) * (C₀ + 1) ^ (1 - (α : ℝ)) * (C₁ + 1) ^ (α : ℝ)) *
        θ ^ (p * (1 - (α : ℝ)) + q * (α : ℝ)) * M := by
  have hrp := nnHolderNorm_iteratedFDeriv_le_rpow hα hf h0 h1
  have hp1 : 0 < θ ^ p := Real.rpow_pos_of_pos hθ p
  have hp2 : 0 < θ ^ q := Real.rpow_pos_of_pos hθ q
  rw [Real.mul_rpow (mul_pos (by linarith) hp1).le hM.le,
    Real.mul_rpow (by linarith) hp1.le,
    Real.mul_rpow (mul_pos (by linarith) hp2).le hM.le,
    Real.mul_rpow (by linarith) hp2.le,
    ← Real.rpow_mul hθ.le, ← Real.rpow_mul hθ.le] at hrp
  have hMrp : M ^ (1 - (α : ℝ)) * M ^ (α : ℝ) = M := by
    rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_one]
  have hθrp : θ ^ (p * (1 - (α : ℝ))) * θ ^ (q * (α : ℝ)) =
      θ ^ (p * (1 - (α : ℝ)) + q * (α : ℝ)) := by rw [← Real.rpow_add hθ]
  calc (nnHolderNorm α (iteratedFDeriv ℝ k f) : ℝ)
      ≤ (2 ^ (1 - (α : ℝ)) * (C₀ + 1) ^ (1 - (α : ℝ)) * (C₁ + 1) ^ (α : ℝ)) *
          (θ ^ (p * (1 - (α : ℝ))) * θ ^ (q * (α : ℝ))) *
          (M ^ (1 - (α : ℝ)) * M ^ (α : ℝ)) := by linarith
    _ = _ := by rw [hθrp, hMrp]

private lemma norm_iteratedFDeriv_sub_le_of_succ_bound {n k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Eu n → F}
    (hf : ContDiff ℝ (k + 1 : ℕ) f) {M : ℝ}
    (hM : ∀ z : Eu n, ‖iteratedFDeriv ℝ (k + 1) f z‖ ≤ M) (x y : Eu n) :
    ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ M * dist x y := by
  have hdiff : ∀ z ∈ (univ : Set (Eu n)), DifferentiableAt ℝ (iteratedFDeriv ℝ k f) z :=
    fun z _ => hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k) z
  have hbd : ∀ z ∈ (univ : Set (Eu n)), ‖fderiv ℝ (iteratedFDeriv ℝ k f) z‖ ≤ M :=
    fun z _ => by simpa only [norm_fderiv_iteratedFDeriv] using hM z
  rw [dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbd trivial trivial

/-! ### Uniform bound (3(a)), regularity gain (3(b)), and approximation (3(c)) -/

private lemma norm_smoothingOperator_le_of_bound {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {χ : Eu n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {θ : ℝ} (hθ : 0 < θ) {g : Eu n → G} (hg_cont : Continuous g)
    {M : ℝ} (hgM : ∀ y : Eu n, ‖g y‖ ≤ M) (x : Eu n) :
    ‖smoothingOperator χ θ g x‖ ≤ (∫ z, |χ z|) * M := by
  rw [smoothingOperator_eq_integral_rescaled χ hθ g x]
  have hintχ := integrable_abs_mul_rpow hχ hχc (le_refl 0)
  simp only [Real.rpow_zero, mul_one] at hintχ
  have hint_fn := integrable_smul_rescaled hχ hχc θ hg_cont x
  calc ‖∫ z, χ z • g (x - θ⁻¹ • z)‖
      ≤ ∫ z, ‖χ z • g (x - θ⁻¹ • z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, |χ z| * M := integral_mono hint_fn.norm (hintχ.mul_const M) fun z => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hgM _) (abs_nonneg _)
    _ = (∫ z, |χ z|) * M := integral_mul_const M _

private lemma norm_smoothingOperator_sub_le_of_holder {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {χ : Eu n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {θ : ℝ} (hθ : 0 < θ) {g : Eu n → G} (hg_cont : Continuous g)
    {C β : ℝ≥0} (hg_hol : HolderWith C β g) (x y : Eu n) :
    ‖smoothingOperator χ θ g x - smoothingOperator χ θ g y‖ ≤
      (∫ z, |χ z|) * (C : ℝ) * dist x y ^ (β : ℝ) := by
  rw [smoothingOperator_eq_integral_rescaled χ hθ g x,
    smoothingOperator_eq_integral_rescaled χ hθ g y]
  have hintχ := integrable_abs_mul_rpow hχ hχc (le_refl 0)
  simp only [Real.rpow_zero, mul_one] at hintχ
  have hint_pt : ∀ w : Eu n, Integrable (fun z : Eu n => χ z • g (w - θ⁻¹ • z)) volume :=
    integrable_smul_rescaled hχ hχc θ hg_cont
  have hint_diff : Integrable (fun z : Eu n => χ z • (g (x - θ⁻¹ • z) - g (y - θ⁻¹ • z)))
      volume := by
    simp_rw [smul_sub]; exact (hint_pt x).sub (hint_pt y)
  rw [← integral_sub (hint_pt x) (hint_pt y)]
  simp_rw [← smul_sub]
  calc ‖∫ z, χ z • (g (x - θ⁻¹ • z) - g (y - θ⁻¹ • z))‖
      ≤ ∫ z, ‖χ z • (g (x - θ⁻¹ • z) - g (y - θ⁻¹ • z))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, |χ z| * ((C : ℝ) * dist x y ^ (β : ℝ)) :=
        integral_mono hint_diff.norm (hintχ.mul_const _) fun z => by
          rw [norm_smul, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [← dist_eq_norm]
          have hdist : dist (x - θ⁻¹ • z) (y - θ⁻¹ • z) = dist x y := dist_sub_right x y (θ⁻¹ • z)
          simpa only [hdist] using hg_hol.dist_le (x - θ⁻¹ • z) (y - θ⁻¹ • z)
    _ = (∫ z, |χ z|) * (C : ℝ) * dist x y ^ (β : ℝ) := by rw [integral_mul_const, mul_assoc]

/-- **Uniform `C^{k,α}` bound (3(a))**: for `χ ∈ C_c^∞(ℝⁿ)`, `0 < θ`, `α ≤ 1`, and
`u : CkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F`,
`‖S_θ u‖_{k,α} ≤ (∫ x, |χ x|) * ‖u‖`. Requires no vanishing moments and no `∫ χ = 1`. -/
theorem norm_smoothingCLM_le {n k : ℕ} {α : ℝ≥0} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {θ : ℝ} (hθ : 0 < θ) (hα : α ≤ 1) (u : CkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F) :
    ‖smoothingCLM hχ hχc hθ k hα u.toBCF‖ ≤ (∫ x, |χ x|) * ‖u‖ := by
  let S := smoothingCLM hχ hχc hθ k hα u.toBCF
  let I₀ : ℝ := ∫ x, |χ x|
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ => abs_nonneg _
  have hu_cd : ContDiff ℝ k (u : Eu n → F) := u.memCkHolder.contDiff
  have hu_bd : ∀ r ≤ k, ∃ M : ℝ, ∀ x : Eu n, ‖iteratedFDeriv ℝ r (u : Eu n → F) x‖ ≤ M :=
    u.memCkHolder.bounded
  have hhol_u : HolderWith (nnHolderNorm α (iteratedFDeriv ℝ k (u : Eu n → F))) α
      (iteratedFDeriv ℝ k (u : Eu n → F)) := u.memCkHolder.holder.holderWith
  have hcomm : ∀ m ≤ k, ∀ x : Eu n,
      iteratedFDeriv ℝ m (S : Eu n → F) x =
        smoothingOperator χ θ (iteratedFDeriv ℝ m (u : Eu n → F)) x := fun m hm x =>
    iteratedFDeriv_smoothingOperator (hχ.continuous.integrable_of_hasCompactSupport hχc)
      hθ hu_cd hu_bd hm x
  have hbcf : ∀ m : Fin (k + 1),
      ‖S.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ ≤
        I₀ * ‖u.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ := fun m => by
    have hm : m.1 ≤ k := Nat.lt_succ_iff.mp m.2
    refine BoundedContinuousFunction.norm_le (mul_nonneg hI₀ (norm_nonneg _)) |>.mpr fun x => ?_
    rw [CkHolderSpace.iteratedFDerivBCF_apply, hcomm m.1 hm x]
    have hbd_y : ∀ y : Eu n,
        ‖iteratedFDeriv ℝ m.1 (u : Eu n → F) y‖ ≤ ‖u.iteratedFDerivBCF m.1 hm‖ := fun y => by
      simpa only [CkHolderSpace.iteratedFDerivBCF_apply] using
        (u.iteratedFDerivBCF m.1 hm).norm_coe_le_norm y
    exact norm_smoothingOperator_le_of_bound hχ hχc hθ
      (hu_cd.continuous_iteratedFDeriv (by exact_mod_cast hm)) hbd_y x
  have hhol : (nnHolderNorm α (iteratedFDeriv ℝ k (S : Eu n → F)) : ℝ) ≤
      I₀ * (nnHolderNorm α (iteratedFDeriv ℝ k (u : Eu n → F)) : ℝ) := by
    have hhw : HolderWith (Real.toNNReal I₀ *
          nnHolderNorm α (iteratedFDeriv ℝ k (u : Eu n → F))) α
        (iteratedFDeriv ℝ k (S : Eu n → F)) := by
      refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
      rw [hcomm k le_rfl x, hcomm k le_rfl y, dist_eq_norm]
      simpa only [NNReal.coe_mul, Real.coe_toNNReal _ hI₀] using
        norm_smoothingOperator_sub_le_of_holder hχ hχc hθ
          (hu_cd.continuous_iteratedFDeriv le_rfl) hhol_u x y
    have hn := hhw.nnholderNorm_le
    rwa [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hI₀] at hn
  rw [CkHolderSpace.norm_def S, CkHolderSpace.norm_def u, mul_add, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun m _ => hbcf m) hhol

private lemma norm_iteratedFDeriv_smoothingOperator_of_gt {n k m : ℕ} {α : ℝ≥0} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : Eu n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {θ : ℝ} (hθ : 0 < θ) (u : CkHolderSpace k α (Eu n) F) (hkm : k < m) (x : Eu n) :
    ‖iteratedFDeriv ℝ m (smoothingOperator χ θ u) x‖ ≤
      (∫ z : Eu n, ‖iteratedFDeriv ℝ (m - k) χ z‖ * ‖z‖ ^ (α : ℝ)) *
        θ ^ ((m : ℝ) - ((k : ℝ) + α)) * ‖u‖ := by
  let r : ℕ := m - k
  have hr1 : 1 ≤ r := Nat.sub_pos_of_lt hkm
  have hmk : k + r = m := Nat.add_sub_of_le hkm.le
  conv_lhs => rw [← hmk, ← norm_iteratedFDeriv_iteratedFDeriv]
  have hu_cd : ContDiff ℝ k (u : Eu n → F) := u.memCkHolder.contDiff
  have hu_bd : ∀ s ≤ k, ∃ M : ℝ, ∀ y : Eu n, ‖iteratedFDeriv ℝ s (u : Eu n → F) y‖ ≤ M :=
    u.memCkHolder.bounded
  have hcomm : iteratedFDeriv ℝ k (smoothingOperator χ θ (u : Eu n → F)) =
      smoothingOperator χ θ (iteratedFDeriv ℝ k (u : Eu n → F)) := funext fun y =>
    iteratedFDeriv_smoothingOperator (hχ.continuous.integrable_of_hasCompactSupport hχc)
      hθ hu_cd hu_bd le_rfl y
  rw [hcomm]
  let χθ : Eu n → ℝ := fun z => θ ^ n * χ (θ • z)
  have hcd_sc : ContDiff ℝ ∞ χθ := contDiff_const.mul (hχ.comp (contDiff_id.const_smul θ))
  have hsupp_sc : HasCompactSupport χθ := (hχc.comp_smul hθ.ne').mul_left
  let Dku := iteratedFDeriv ℝ k (u : Eu n → F)
  have hDku_cont : Continuous Dku := hu_cd.continuous_iteratedFDeriv le_rfl
  have hint_sc := integrable_norm_iteratedFDeriv_mul_rpow hcd_sc hsupp_sc α.coe_nonneg (m := r)
  have hr_eq : (r : ℝ) - α = (m : ℝ) - ((k : ℝ) + α) := by
    have h1 : (k : ℝ) + r = m := by exact_mod_cast hmk
    linarith
  have hI_eq : ∫ y : Eu n, ‖iteratedFDeriv ℝ r χθ y‖ * ‖y‖ ^ (α : ℝ) =
      θ ^ ((m : ℝ) - ((k : ℝ) + α)) * ∫ z : Eu n, ‖iteratedFDeriv ℝ r χ z‖ * ‖z‖ ^ (α : ℝ) := by
    rw [integral_norm_iteratedFDeriv_mul_rpow_scale hχ hθ, hr_eq]
  have hrhs_nn : 0 ≤ (∫ z : Eu n, ‖iteratedFDeriv ℝ r χ z‖ * ‖z‖ ^ (α : ℝ)) *
      θ ^ ((m : ℝ) - ((k : ℝ) + α)) * ‖u‖ :=
    mul_nonneg (mul_nonneg (integral_nonneg fun _ => mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg hθ.le _)) (norm_nonneg u)
  refine ContinuousMultilinearMap.opNorm_le_bound hrhs_nn fun v => ?_
  rw [smoothingOperator, iteratedFDeriv_conv_lsmul
    (hcd_sc.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp_sc hDku_cont.locallyIntegrable x v]
  have hzero : ∫ y : Eu n, (iteratedFDeriv ℝ r χθ y v) • Dku x = 0 := by
    rw [integral_smul_const, integral_iteratedFDeriv_eq_zero hr1 hcd_sc hsupp_sc v, zero_smul]
  have hsupp_v : HasCompactSupport fun y => iteratedFDeriv ℝ r χθ y v :=
    (hsupp_sc.iteratedFDeriv r).comp_left (g := ContinuousMultilinearMap.apply ℝ _ ℝ v) (map_zero _)
  have hcont_v : Continuous fun y => iteratedFDeriv ℝ r χθ y v :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Eu n) ℝ v).continuous.comp
      ((hcd_sc.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_iteratedFDeriv le_rfl)
  have hint1 : Integrable (fun y => (iteratedFDeriv ℝ r χθ y v) • Dku (x - y)) volume :=
    (hcont_v.smul (hDku_cont.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hsupp_v.smul_right
  have hint2 : Integrable (fun y => (iteratedFDeriv ℝ r χθ y v) • Dku x) volume :=
    (hcont_v.smul continuous_const).integrable_of_hasCompactSupport hsupp_v.smul_right
  have hint_diff : Integrable (fun y => (iteratedFDeriv ℝ r χθ y v) • (Dku (x - y) - Dku x))
      volume := by
    simp_rw [smul_sub]; exact hint1.sub hint2
  rw [← sub_zero (∫ y, (iteratedFDeriv ℝ r χθ y v) • Dku (x - y)), ← hzero,
    ← integral_sub hint1 hint2]
  simp_rw [← smul_sub]
  calc ‖∫ y, (iteratedFDeriv ℝ r χθ y v) • (Dku (x - y) - Dku x)‖
      ≤ ∫ y, ‖(iteratedFDeriv ℝ r χθ y v) • (Dku (x - y) - Dku x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, (‖iteratedFDeriv ℝ r χθ y‖ * ‖y‖ ^ (α : ℝ)) * (‖u‖ * ∏ i : Fin r, ‖v i‖) :=
        integral_mono hint_diff.norm (hint_sc.mul_const _) fun y => by
          rw [norm_smul, Real.norm_eq_abs]
          have hdiff_y : ‖Dku (x - y) - Dku x‖ ≤ ‖u‖ * ‖y‖ ^ (α : ℝ) := by
            have hd := u.norm_iteratedFDeriv_sub_le (x - y) x
            rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg] at hd
          calc |iteratedFDeriv ℝ r χθ y v| * ‖Dku (x - y) - Dku x‖
              ≤ (‖iteratedFDeriv ℝ r χθ y‖ * ∏ i : Fin r, ‖v i‖) * (‖u‖ * ‖y‖ ^ (α : ℝ)) :=
                mul_le_mul ((iteratedFDeriv ℝ r χθ y).le_opNorm v) hdiff_y (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
            _ = (‖iteratedFDeriv ℝ r χθ y‖ * ‖y‖ ^ (α : ℝ)) * (‖u‖ * ∏ i : Fin r, ‖v i‖) := by
                ring
    _ = (∫ y, ‖iteratedFDeriv ℝ r χθ y‖ * ‖y‖ ^ (α : ℝ)) * (‖u‖ * ∏ i : Fin r, ‖v i‖) :=
        integral_mul_const _ _
    _ = (∫ z, ‖iteratedFDeriv ℝ r χ z‖ * ‖z‖ ^ (α : ℝ)) * θ ^ ((m : ℝ) - ((k : ℝ) + α)) * ‖u‖ *
          ∏ i : Fin r, ‖v i‖ := by rw [hI_eq]; ring

private lemma rpow_dist_le_of_le_inv {n : ℕ} {x y : Eu n} {θ α γ₁ : ℝ}
    (hθ : 0 < θ) (hα : 0 ≤ α) (hαγ : α ≤ γ₁) (hle : dist x y ≤ θ⁻¹) :
    dist x y ^ γ₁ ≤ θ ^ (α - γ₁) * dist x y ^ α := by
  by_cases h0 : dist x y = 0
  · rw [h0]
    rcases hα.eq_or_lt with rfl | hαp
    · by_cases hγ0 : γ₁ = 0
      · subst hγ0; simp
      · rw [Real.zero_rpow hγ0, Real.rpow_zero]; positivity
    · rw [Real.zero_rpow (by linarith), Real.zero_rpow hαp.ne']; positivity
  have hp : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
  have h2 : dist x y ^ (γ₁ - α) ≤ θ ^ (α - γ₁) := by
    calc dist x y ^ (γ₁ - α) ≤ (θ⁻¹) ^ (γ₁ - α) :=
          Real.rpow_le_rpow dist_nonneg hle (sub_nonneg.mpr hαγ)
      _ = θ ^ (-(γ₁ - α)) := (Real.rpow_neg_eq_inv_rpow θ _).symm
      _ = θ ^ (α - γ₁) := by ring_nf
  rw [show dist x y ^ γ₁ = dist x y ^ (γ₁ - α) * dist x y ^ α by
    rw [← Real.rpow_add hp, sub_add_cancel]]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg dist_nonneg _)

private lemma rpow_dist_le_of_inv_lt {n : ℕ} {x y : Eu n} {θ γ₀ α : ℝ}
    (hθ : 0 < θ) (hγα : γ₀ ≤ α) (hgt : θ⁻¹ < dist x y) :
    dist x y ^ γ₀ ≤ θ ^ (α - γ₀) * dist x y ^ α := by
  have hp : 0 < dist x y := lt_trans (inv_pos.mpr hθ) hgt
  have h1 : 1 ≤ θ * dist x y := by
    have := mul_le_mul_of_nonneg_left hgt.le hθ.le
    rwa [mul_inv_cancel₀ hθ.ne'] at this
  have hpow : (1 : ℝ) ≤ (θ * dist x y) ^ (α - γ₀) := Real.one_le_rpow h1 (sub_nonneg.mpr hγα)
  rw [Real.mul_rpow hθ.le dist_nonneg] at hpow
  calc dist x y ^ γ₀ = 1 * dist x y ^ γ₀ := (one_mul _).symm
    _ ≤ (θ ^ (α - γ₀) * dist x y ^ (α - γ₀)) * dist x y ^ γ₀ :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg dist_nonneg _)
    _ = θ ^ (α - γ₀) * dist x y ^ α := by rw [mul_assoc, ← Real.rpow_add hp, sub_add_cancel]

private lemma norm_sub_smoothingOperator_of_taylor_bound {n N p : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {χ : Eu n → ℝ} (hχ : IsSmoothingKernel N χ) (hpN : p ≤ N)
    {θ : ℝ} (hθ : 0 < θ) {w : Eu n → G} (hw_cd : ContDiff ℝ p w)
    {q K : ℝ} (hq : 0 ≤ q)
    (hrem : ∀ x z : Eu n,
      ‖w (x - θ⁻¹ • z) - taylorPoly p w x (x - θ⁻¹ • z)‖ ≤ K * ‖z‖ ^ q * θ ^ (-q))
    (x : Eu n) :
    ‖w x - smoothingOperator χ θ w x‖ ≤ (∫ z : Eu n, |χ z| * ‖z‖ ^ q) * K * θ ^ (-q) := by
  have hw_tp : ∫ z : Eu n, χ z • taylorPoly p w x (x - θ⁻¹ • z) = w x := by
    simpa only [neg_smul, ← sub_eq_add_neg] using
      integral_smul_taylorPoly_eq (hχ.of_le hpN) hw_cd.contDiffAt (-θ⁻¹)
  have hcont_tp : Continuous fun z : Eu n => taylorPoly p w x (x - θ⁻¹ • z) := by
    have hfn : (fun z : Eu n => taylorPoly p w x (x - θ⁻¹ • z)) =
        fun z => ∑ s ∈ Finset.range (p + 1),
          (s ! : ℝ)⁻¹ • iteratedFDeriv ℝ s w x (fun _ => (-θ⁻¹) • z) := by
      ext z; simpa only [neg_smul, ← sub_eq_add_neg] using taylorPoly_add p w x ((-θ⁻¹) • z)
    rw [hfn]
    refine continuous_finsetSum _ fun s _ => Continuous.const_smul ?_ _
    exact (iteratedFDeriv ℝ s w x).cont.comp
      (continuous_pi fun _
          => (continuous_const : Continuous fun _ : Eu n => (-θ⁻¹)).smul continuous_id)
  have hint1 : Integrable (fun z : Eu n => χ z • taylorPoly p w x (x - θ⁻¹ • z)) volume :=
    (hχ.contDiff.continuous.smul hcont_tp).integrable_of_hasCompactSupport
      hχ.hasCompactSupport.smul_right
  have hint2 := integrable_smul_rescaled hχ.contDiff hχ.hasCompactSupport θ hw_cd.continuous x
  have hint_diff : Integrable (fun z : Eu n =>
      χ z • (taylorPoly p w x (x - θ⁻¹ • z) - w (x - θ⁻¹ • z))) volume := by
    simp_rw [smul_sub]; exact hint1.sub hint2
  have hint_maj := integrable_abs_mul_rpow hχ.contDiff hχ.hasCompactSupport hq
  rw [smoothingOperator_eq_integral_rescaled χ hθ w x, ← hw_tp, ← integral_sub hint1 hint2]
  simp_rw [← smul_sub]
  calc ‖∫ z, χ z • (taylorPoly p w x (x - θ⁻¹ • z) - w (x - θ⁻¹ • z))‖
      ≤ ∫ z, ‖χ z • (taylorPoly p w x (x - θ⁻¹ • z) - w (x - θ⁻¹ • z))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, (|χ z| * ‖z‖ ^ q) * (K * θ ^ (-q)) :=
        integral_mono hint_diff.norm (hint_maj.mul_const _) fun z => by
          rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
          calc |χ z| * ‖w (x - θ⁻¹ • z) - taylorPoly p w x (x - θ⁻¹ • z)‖
              ≤ |χ z| * (K * ‖z‖ ^ q * θ ^ (-q)) :=
                mul_le_mul_of_nonneg_left (hrem x z) (abs_nonneg _)
            _ = (|χ z| * ‖z‖ ^ q) * (K * θ ^ (-q)) := by ring
    _ = (∫ z, |χ z| * ‖z‖ ^ q) * K * θ ^ (-q) := by rw [integral_mul_const, mul_assoc]

/-- **Regularity gain estimate (3(b))**: for `χ ∈ C_c^∞(ℝⁿ)`, `α, β ≤ 1`, and
`a := (k : ℝ) + α ≤ (j : ℝ) + β =: b`, there exists `C > 0` independent of `θ ≥ 1` and
`u : CkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F` such that
`‖S_θ u‖_{j,β} ≤ C * θ ^ (b - a) * ‖u‖`. Requires no vanishing moments and no `∫ χ = 1`. -/
theorem exists_norm_smoothingCLM_le_rpow {n k j : ℕ} {α β : ℝ≥0} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hα : α ≤ 1) (hβ : β ≤ 1) (hord : (k : ℝ) + α ≤ (j : ℝ) + β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (hθ : 1 ≤ θ)
      (u : CkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F),
      ‖smoothingCLM hχ hχc (lt_of_lt_of_le zero_lt_one hθ) j hβ u.toBCF‖ ≤
        C * θ ^ (((j : ℝ) + β) - ((k : ℝ) + α)) * ‖u‖ := by
  let a : ℝ := (k : ℝ) + α
  let b : ℝ := (j : ℝ) + β
  let I₀ : ℝ := ∫ z : Eu n, |χ z|
  let A : ℕ → ℝ := fun m => ∫ z : Eu n, ‖iteratedFDeriv ℝ (m - k) χ z‖ * ‖z‖ ^ (α : ℝ)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ => abs_nonneg _
  have hA_nn : ∀ m, 0 ≤ A m := fun m =>
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  let C_sup : ℝ := ∑ m : Fin (j + 1), if m.1 ≤ k then I₀ else A m.1
  let C_hol : ℝ :=
    max (2 ^ (1 - (β : ℝ)) * (A j + 1) ^ (1 - (β : ℝ)) * (A (j + 1) + 1) ^ (β : ℝ))
      (max (A (k + 1)) I₀)
  refine ⟨C_sup + C_hol + 1, by
    have : 0 ≤ C_sup := Finset.sum_nonneg fun m _ => by
      split_ifs <;> [exact hI₀_nn; exact hA_nn m.1]
    have : 0 ≤ C_hol := le_max_of_le_right (le_max_of_le_right hI₀_nn)
    linarith, ?_⟩
  intro θ hθ u
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  have hba : 0 ≤ b - a := sub_nonneg.mpr hord
  by_cases hu0 : u = 0
  · subst hu0
    have hto0 : (0 : CkHolderSpace k α (Eu n) F).toBCF = 0 := by ext x; simp
    rw [hto0, map_zero, norm_zero, norm_zero, mul_zero]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let S := smoothingCLM hχ hχc hθ_pos j hβ u.toBCF
  have hS_fun : (S : Eu n → F) = smoothingOperator χ θ u := rfl
  have hle_sup : ∀ m ≤ j, ∀ x : Eu n,
      ‖iteratedFDeriv ℝ m (S : Eu n → F) x‖ ≤ (if m ≤ k then I₀ else A m) * θ ^ (b - a) * ‖u‖ := by
    intro m hm x
    split_ifs with hmk
    · have hcomm : iteratedFDeriv ℝ m (S : Eu n → F) x =
          smoothingOperator χ θ (iteratedFDeriv ℝ m (u : Eu n → F)) x := by
        rw [hS_fun]
        exact iteratedFDeriv_smoothingOperator
          (hχ.continuous.integrable_of_hasCompactSupport hχc) hθ_pos u.memCkHolder.contDiff
          u.memCkHolder.bounded hmk x
      rw [hcomm]
      have h1 := norm_smoothingOperator_le_of_bound hχ hχc hθ_pos
        (u.memCkHolder.contDiff.continuous_iteratedFDeriv (by exact_mod_cast hmk))
        (fun y => u.norm_iteratedFDeriv_le hmk y) x
      calc ‖smoothingOperator χ θ (iteratedFDeriv ℝ m (u : Eu n → F)) x‖
          ≤ I₀ * ‖u‖ := h1
        _ ≤ I₀ * (θ ^ (b - a) * ‖u‖) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu_pos.le (Real.one_le_rpow hθ hba))
              hI₀_nn
        _ = I₀ * θ ^ (b - a) * ‖u‖ := by ring
    · have hkm : k < m := lt_of_not_ge hmk
      rw [hS_fun]
      have hexp : (m : ℝ) - a ≤ b - a := by
        have hm1 : (m : ℝ) ≤ j := by exact_mod_cast hm
        have hβnn : (0 : ℝ) ≤ β := β.coe_nonneg
        linarith
      exact (norm_iteratedFDeriv_smoothingOperator_of_gt hχ hχc hθ_pos u hkm x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hθ hexp) (hA_nn m)) hu_pos.le)
  have hsum : (∑ m : Fin (j + 1), ‖S.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖) ≤
      C_sup * θ ^ (b - a) * ‖u‖ := by
    calc (∑ m : Fin (j + 1), ‖S.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖)
        ≤ ∑ m : Fin (j + 1), (if m.1 ≤ k then I₀ else A m.1) * θ ^ (b - a) * ‖u‖ :=
          Finset.sum_le_sum fun m _ => BoundedContinuousFunction.norm_le (mul_nonneg
            (mul_nonneg (by split_ifs <;> [exact hI₀_nn; exact hA_nn m.1])
              (Real.rpow_nonneg hθ_pos.le _)) hu_pos.le) |>.mpr fun x => by
            rw [CkHolderSpace.iteratedFDerivBCF_apply]
            exact hle_sup m.1 (Nat.lt_succ_iff.mp m.2) x
      _ = C_sup * θ ^ (b - a) * ‖u‖ := by simp_rw [← Finset.sum_mul, C_sup]
  have hhol : (nnHolderNorm β (iteratedFDeriv ℝ j (S : Eu n → F)) : ℝ) ≤
      C_hol * θ ^ (b - a) * ‖u‖ := by
    have hcd : ContDiff ℝ (j + 1 : ℕ) (S : Eu n → F) :=
      (contDiff_smoothingOperator hχ hχc hθ_pos u.toBCF).of_le (WithTop.coe_le_coe.mpr le_top)
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · have hj_bd : ∀ x, ‖iteratedFDeriv ℝ j (S : Eu n → F) x‖ ≤
          (A j + 1) * θ ^ ((j : ℝ) - a) * ‖u‖ := fun x => by
        rw [hS_fun]
        exact (norm_iteratedFDeriv_smoothingOperator_of_gt hχ hχc hθ_pos u hkj x).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
            (Real.rpow_nonneg hθ_pos.le _)) hu_pos.le)
      have hj1_bd : ∀ x, ‖iteratedFDeriv ℝ (j + 1) (S : Eu n → F) x‖ ≤
          (A (j + 1) + 1) * θ ^ (((j + 1 : ℕ) : ℝ) - a) * ‖u‖ := fun x => by
        rw [hS_fun]
        exact (norm_iteratedFDeriv_smoothingOperator_of_gt hχ hχc hθ_pos u
          (Nat.lt_succ_of_lt hkj) x).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hθ_pos.le _)) hu_pos.le)
      have hrp := nnHolderNorm_le_rpow_scaled hβ hcd hθ_pos hu_pos (hA_nn j) (hA_nn (j + 1))
        hj_bd hj1_bd
      have hexp : ((j : ℝ) - a) * (1 - (β : ℝ)) + (((j + 1 : ℕ) : ℝ) - a) * (β : ℝ) = b - a := by
        dsimp only [a, b]; push_cast; ring
      rw [hexp] at hrp
      exact hrp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Real.rpow_nonneg hθ_pos.le _)) hu_pos.le)
    · have hαβ : (α : ℝ) ≤ (β : ℝ) := by linarith
      have hu_cd : ContDiff ℝ k (u : Eu n → F) := u.memCkHolder.contDiff
      have hu_bd : ∀ r ≤ k, ∃ M : ℝ, ∀ y : Eu n, ‖iteratedFDeriv ℝ r (u : Eu n → F) y‖ ≤ M :=
        u.memCkHolder.bounded
      have hhol_u : HolderWith (nnHolderNorm α (iteratedFDeriv ℝ k (u : Eu n → F))) α
          (iteratedFDeriv ℝ k (u : Eu n → F)) := u.memCkHolder.holder.holderWith
      have hcomm : iteratedFDeriv ℝ k (S : Eu n → F) =
          smoothingOperator χ θ (iteratedFDeriv ℝ k (u : Eu n → F)) := funext fun y => by
        rw [hS_fun]
        exact iteratedFDeriv_smoothingOperator
          (hχ.continuous.integrable_of_hasCompactSupport hχc) hθ_pos hu_cd hu_bd le_rfl y
      have hS_k1 : ∀ z, ‖iteratedFDeriv ℝ (k + 1) (S : Eu n → F) z‖ ≤
          A (k + 1) * θ ^ (1 - (α : ℝ)) * ‖u‖ := fun z => by
        have hexp : (((k + 1 : ℕ) : ℝ) - ((k : ℝ) + α)) = 1 - (α : ℝ) := by push_cast; ring
        rw [hS_fun, ← hexp]
        exact norm_iteratedFDeriv_smoothingOperator_of_gt hχ hχc hθ_pos u (Nat.lt_succ_self k) z
      have hnn : 0 ≤ max (A (k + 1)) I₀ * θ ^ (b - a) * ‖u‖ :=
        mul_nonneg (mul_nonneg (le_max_of_le_right hI₀_nn) (Real.rpow_nonneg hθ_pos.le _))
          hu_pos.le
      have hhw : HolderWith (Real.toNNReal (max (A (k + 1)) I₀ * θ ^ (b - a) * ‖u‖)) β
          (iteratedFDeriv ℝ k (S : Eu n → F)) := by
        refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
        rw [Real.coe_toNNReal _ hnn, dist_eq_norm]
        by_cases hle : dist x y ≤ θ⁻¹
        · have hmv := norm_iteratedFDeriv_sub_le_of_succ_bound hcd hS_k1 x y
          have hd := rpow_dist_le_of_le_inv hθ_pos β.coe_nonneg hβ hle
          rw [← Real.rpow_one (dist x y)] at hmv
          have hexp : θ ^ (1 - (α : ℝ)) * θ ^ ((β : ℝ) - 1) = θ ^ (b - a) := by
            rw [← Real.rpow_add hθ_pos]; congr 1; dsimp only [a, b]; ring
          calc _ ≤ A (k + 1) * θ ^ (1 - (α : ℝ)) * ‖u‖ * (θ ^ ((β : ℝ) - 1) * dist x y ^ (β : ℝ)) :=
                hmv.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg (mul_nonneg (hA_nn _)
                  (Real.rpow_nonneg hθ_pos.le _)) hu_pos.le))
            _ = A (k + 1) * (θ ^ (1 - (α : ℝ)) * θ ^ ((β : ℝ) - 1)) * ‖u‖ * dist x y ^ (β : ℝ) :=
                by ring
            _ ≤ max (A (k + 1)) I₀ * θ ^ (b - a) * ‖u‖ * dist x y ^ (β : ℝ) := by
                rw [hexp]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hθ_pos.le _))
                  hu_pos.le) (Real.rpow_nonneg dist_nonneg _)
        · have hsub := norm_smoothingOperator_sub_le_of_holder hχ hχc hθ_pos
            (hu_cd.continuous_iteratedFDeriv le_rfl) hhol_u x y
          rw [← hcomm] at hsub
          have hd := rpow_dist_le_of_inv_lt hθ_pos hαβ (lt_of_not_ge hle)
          rw [show (β : ℝ) - α = b - a by dsimp only [a, b]; ring] at hd
          calc _ ≤ I₀ * ‖u‖ * dist x y ^ (α : ℝ) :=
                hsub.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left u.nnHolderNorm_iteratedFDeriv_le hI₀_nn)
                  (Real.rpow_nonneg dist_nonneg _))
            _ ≤ I₀ * ‖u‖ * (θ ^ (b - a) * dist x y ^ (β : ℝ)) :=
                mul_le_mul_of_nonneg_left hd (mul_nonneg hI₀_nn hu_pos.le)
            _ = I₀ * θ ^ (b - a) * ‖u‖ * dist x y ^ (β : ℝ) := by ring
            _ ≤ max (A (k + 1)) I₀ * θ ^ (b - a) * ‖u‖ * dist x y ^ (β : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hθ_pos.le _))
                  hu_pos.le) (Real.rpow_nonneg dist_nonneg _)
      have hn := hhw.nnholderNorm_le
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnn] at hn
      exact hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (Real.rpow_nonneg hθ_pos.le _)) hu_pos.le)
    · have hk_eq : k = j + 1 := by
        have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
        have hβ1 : (β : ℝ) ≤ 1 := hβ
        have hα0 : (0 : ℝ) ≤ α := α.coe_nonneg
        exact le_antisymm (by exact_mod_cast (by linarith : (k : ℝ) ≤ j + 1)) hjk
      have hβ1_le : (β : ℝ) ≤ 1 := hβ
      have hα0_nn : (0 : ℝ) ≤ α := α.coe_nonneg
      have hord' : (j : ℝ) + 1 + α ≤ (j : ℝ) + β := by
        simpa [hk_eq, Nat.cast_add, Nat.cast_one] using hord
      have hα0 : α = 0 := NNReal.coe_injective (by simp only [NNReal.coe_zero]; linarith)
      have hβ1 : β = 1 := NNReal.coe_injective (by
        have hαc : (α : ℝ) = 0 := by rw [hα0, NNReal.coe_zero]
        simp only [NNReal.coe_one]; linarith)
      have hba0 : b - a = 0 := by
        dsimp only [a, b]; subst hk_eq; subst hα0; subst hβ1; push_cast; ring
      have hu_cd : ContDiff ℝ k (u : Eu n → F) := u.memCkHolder.contDiff
      have hu_bd : ∀ r ≤ k, ∃ M : ℝ, ∀ y : Eu n, ‖iteratedFDeriv ℝ r (u : Eu n → F) y‖ ≤ M :=
        u.memCkHolder.bounded
      have hS_j1 : ∀ z, ‖iteratedFDeriv ℝ (j + 1) (S : Eu n → F) z‖ ≤ I₀ * ‖u‖ := fun z => by
        rw [← hk_eq, hS_fun, iteratedFDeriv_smoothingOperator
          (hχ.continuous.integrable_of_hasCompactSupport hχc) hθ_pos hu_cd hu_bd le_rfl z]
        exact norm_smoothingOperator_le_of_bound hχ hχc hθ_pos
          (hu_cd.continuous_iteratedFDeriv le_rfl)
          (fun y => u.norm_iteratedFDeriv_le le_rfl y) z
      have hhw : HolderWith (Real.toNNReal (I₀ * ‖u‖)) β (iteratedFDeriv ℝ j (S : Eu n → F)) := by
        refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
        rw [Real.coe_toNNReal _ (mul_nonneg hI₀_nn hu_pos.le),
          show (β : ℝ) = 1 by rw [hβ1, NNReal.coe_one], Real.rpow_one, dist_eq_norm]
        exact norm_iteratedFDeriv_sub_le_of_succ_bound hcd hS_j1 x y
      have hn := hhw.nnholderNorm_le
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_nonneg hI₀_nn hu_pos.le)] at hn
      rw [hba0, Real.rpow_zero, mul_one]
      exact hn.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hu_pos.le)
  rw [CkHolderSpace.norm_def S]
  change (∑ m : Fin (j + 1), ‖S.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖) +
      (nnHolderNorm β (iteratedFDeriv ℝ j (S : Eu n → F)) : ℝ) ≤
    (C_sup + C_hol + 1) * θ ^ (b - a) * ‖u‖
  have hpow_nn : 0 ≤ θ ^ (b - a) := Real.rpow_nonneg hθ_pos.le _
  have hle1 : (C_sup + C_hol) * θ ^ (b - a) * ‖u‖ ≤ (C_sup + C_hol + 1) * θ ^ (b - a) * ‖u‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hpow_nn) hu_pos.le
  linarith [add_le_add hsum hhol, hle1]

private lemma norm_iteratedFDeriv_sub_smoothingOperator_le {n N m j : ℕ} {β : ℝ≥0} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : Eu n → ℝ} (hχ : IsSmoothingKernel N χ) (hβ : β ≤ 1) (hm : m ≤ j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {θ : ℝ}, 1 ≤ θ →
      ∀ (u : CkHolderSpace j β (Eu n) F) (x : Eu n),
      ‖iteratedFDeriv ℝ m (u : Eu n → F) x -
          smoothingOperator χ θ (iteratedFDeriv ℝ m (u : Eu n → F)) x‖ ≤
        C * θ ^ (-min (((j : ℝ) + β) - m) ((N : ℝ) + 1)) * ‖u‖ := by
  let r : ℕ := j - m
  have hmr : m + r = j := Nat.add_sub_of_le hm
  let I_pow : ℝ → ℝ := fun p => ∫ z : Eu n, |χ z| * ‖z‖ ^ p
  have hI_nn : ∀ p, 0 ≤ I_pow p := fun p =>
    integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hdist_rpow : ∀ {θ p : ℝ} (hθ : 0 < θ) (x z : Eu n),
      ‖x - θ⁻¹ • z - x‖ ^ p = ‖z‖ ^ p * θ ^ (-p) := fun {θ p} hθ x z => by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ.le),
      mul_comm, Real.mul_rpow (norm_nonneg z) (inv_nonneg.mpr hθ.le),
      ← Real.rpow_neg_eq_inv_rpow θ p]
  by_cases hN1 : N + 1 ≤ r
  · refine ⟨I_pow ((N : ℝ) + 1) / ((N + 1 : ℕ) ! : ℝ), div_nonneg (hI_nn _) (by positivity), ?_⟩
    intro θ hθ u x
    have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
    let w := iteratedFDeriv ℝ m (u : Eu n → F)
    have hw_cd : ContDiff ℝ (N + 1 : ℕ) w :=
      u.memCkHolder.contDiff.iteratedFDeriv_right (by exact_mod_cast (by omega : N + 1 + m ≤ j))
    have hrem : ∀ x' z' : Eu n,
        ‖w (x' - θ⁻¹ • z') - taylorPoly N w x' (x' - θ⁻¹ • z')‖ ≤
          (‖u‖ / ((N + 1 : ℕ) ! : ℝ)) * ‖z'‖ ^ ((N : ℝ) + 1) * θ ^ (-((N : ℝ) + 1)) := by
      intro x' z'
      have h1 := norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le (x₀ := x') (x := x' - θ⁻¹ • z')
        (M := ‖u‖) isOpen_univ convex_univ hw_cd.contDiffOn (mem_univ x')
        (mem_univ (x' - θ⁻¹ • z')) fun y _ => by
          dsimp only [w]; rw [norm_iteratedFDeriv_iteratedFDeriv]
          exact u.norm_iteratedFDeriv_le (by omega) y
      have hd := hdist_rpow hθ_pos (p := ((N + 1 : ℕ) : ℝ)) x' z'
      rw [Real.rpow_natCast] at hd
      rw [hd] at h1
      calc _ ≤ ‖u‖ / ((N + 1 : ℕ) ! : ℝ) *
            (‖z'‖ ^ ((N + 1 : ℕ) : ℝ) * θ ^ (-((N + 1 : ℕ) : ℝ))) := h1
        _ = (‖u‖ / ((N + 1 : ℕ) ! : ℝ)) * ‖z'‖ ^ ((N : ℝ) + 1) * θ ^ (-((N : ℝ) + 1)) := by
            push_cast; ring
    have hexp : min (((j : ℝ) + β) - m) ((N : ℝ) + 1) = (N : ℝ) + 1 := min_eq_right (by
      have h1 : (N : ℝ) + 1 ≤ r := by exact_mod_cast hN1
      have h2 : (m : ℝ) + r = j := by exact_mod_cast hmr
      have hβnn : (0 : ℝ) ≤ β := β.coe_nonneg
      linarith)
    rw [hexp]
    have hnb := norm_sub_smoothingOperator_of_taylor_bound hχ le_rfl hθ_pos
      (hw_cd.of_le (by exact_mod_cast Nat.le_succ N)) (by positivity) hrem x
    calc _ ≤ I_pow ((N : ℝ) + 1) * (‖u‖ / ((N + 1 : ℕ) ! : ℝ)) * θ ^ (-((N : ℝ) + 1)) := hnb
      _ = (I_pow ((N : ℝ) + 1) / ((N + 1 : ℕ) ! : ℝ)) * θ ^ (-((N : ℝ) + 1)) * ‖u‖ := by ring
  · have hr_leN : r ≤ N := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hN1)
    have hexp : min (((j : ℝ) + β) - m) ((N : ℝ) + 1) = (r : ℝ) + β := by
      have hmr' : (m : ℝ) + r = j := by exact_mod_cast hmr
      have hrN' : (r : ℝ) ≤ N := by exact_mod_cast hr_leN
      have hβ1 : (β : ℝ) ≤ 1 := hβ
      rw [show (j : ℝ) + β - m = (r : ℝ) + β by linarith]
      exact min_eq_left (by linarith)
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · have hmj : m = j := by omega
      refine ⟨I_pow (β : ℝ), hI_nn _, ?_⟩
      intro θ hθ u x
      have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
      let w := iteratedFDeriv ℝ m (u : Eu n → F)
      have hw_cd : ContDiff ℝ 0 w :=
        u.memCkHolder.contDiff.iteratedFDeriv_right (by exact_mod_cast (by omega : 0 + m ≤ j))
      have hrem : ∀ x' z' : Eu n,
          ‖w (x' - θ⁻¹ • z') - taylorPoly 0 w x' (x' - θ⁻¹ • z')‖ ≤
            ‖u‖ * ‖z'‖ ^ (β : ℝ) * θ ^ (-(β : ℝ)) := fun x' z' => by
        simp only [taylorPoly, zero_add, Finset.range_one, Finset.sum_singleton,
          Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply]
        have hsub : ‖w (x' - θ⁻¹ • z') - w x'‖ ≤ ‖u‖ * dist (x' - θ⁻¹ • z') x' ^ (β : ℝ) := by
          dsimp only [w]; subst hmj; exact u.norm_iteratedFDeriv_sub_le (x' - θ⁻¹ • z') x'
        rwa [dist_eq_norm, hdist_rpow hθ_pos x' z', ← mul_assoc] at hsub
      rw [hexp, hr0, Nat.cast_zero, zero_add]
      simpa only [mul_assoc, mul_comm ‖u‖ (θ ^ (-(β : ℝ)))] using
        norm_sub_smoothingOperator_of_taylor_bound hχ (Nat.zero_le N) hθ_pos hw_cd β.coe_nonneg
          hrem x
    · by_cases hβ0 : β = 0
      · have hβ_eq : (β : ℝ) = 0 := by rw [hβ0, NNReal.coe_zero]
        refine ⟨I_pow (r : ℝ) / (r ! : ℝ), div_nonneg (hI_nn _) (by positivity), ?_⟩
        intro θ hθ u x
        have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
        let w := iteratedFDeriv ℝ m (u : Eu n → F)
        have hw_cd : ContDiff ℝ r w :=
          u.memCkHolder.contDiff.iteratedFDeriv_right (by exact_mod_cast (by omega : r + m ≤ j))
        have hrem : ∀ x' z' : Eu n,
            ‖w (x' - θ⁻¹ • z') - taylorPoly (r - 1) w x' (x' - θ⁻¹ • z')‖ ≤
              (‖u‖ / (r ! : ℝ)) * ‖z'‖ ^ (r : ℝ) * θ ^ (-(r : ℝ)) := fun x' z' => by
          have hw_cd' : ContDiff ℝ ((r - 1 + 1 : ℕ) : WithTop ℕ∞) w := by
            rw [Nat.sub_add_cancel hrpos]; exact hw_cd
          have h1 := norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le (k := r - 1)
            (x₀ := x') (x := x' - θ⁻¹ • z') (M := ‖u‖)
            isOpen_univ convex_univ hw_cd'.contDiffOn (mem_univ x')
            (mem_univ (x' - θ⁻¹ • z')) fun y _ => by
              rw [Nat.sub_add_cancel hrpos]
              dsimp only [w]; rw [norm_iteratedFDeriv_iteratedFDeriv, hmr]
              exact u.norm_iteratedFDeriv_le le_rfl y
          rw [Nat.sub_add_cancel hrpos] at h1
          have hd := hdist_rpow hθ_pos (p := (r : ℝ)) x' z'
          rw [Real.rpow_natCast] at hd; rw [hd] at h1
          calc _ ≤ ‖u‖ / (r ! : ℝ) * (‖z'‖ ^ (r : ℝ) * θ ^ (-(r : ℝ))) := h1
            _ = (‖u‖ / (r ! : ℝ)) * ‖z'‖ ^ (r : ℝ) * θ ^ (-(r : ℝ)) := by ring
        rw [hexp, hβ_eq, add_zero]
        have hnb := norm_sub_smoothingOperator_of_taylor_bound hχ (by omega : r - 1 ≤ N) hθ_pos
          (hw_cd.of_le (by exact_mod_cast Nat.sub_le r 1)) (Nat.cast_nonneg r) hrem x
        calc _ ≤ I_pow (r : ℝ) * (‖u‖ / (r ! : ℝ)) * θ ^ (-(r : ℝ)) := hnb
          _ = (I_pow (r : ℝ) / (r ! : ℝ)) * θ ^ (-(r : ℝ)) * ‖u‖ := by ring
      · have hβpos : (0 : ℝ) < β := lt_of_le_of_ne β.coe_nonneg
          fun heq => hβ0 (NNReal.coe_injective heq.symm)
        refine ⟨I_pow ((r : ℝ) + β) / (r ! : ℝ), div_nonneg (hI_nn _) (by positivity), ?_⟩
        intro θ hθ u x
        have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
        let w := iteratedFDeriv ℝ m (u : Eu n → F)
        have hw_cd : ContDiff ℝ r w :=
          u.memCkHolder.contDiff.iteratedFDeriv_right (by exact_mod_cast (by omega : r + m ≤ j))
        have hrem : ∀ x' z' : Eu n,
            ‖w (x' - θ⁻¹ • z') - taylorPoly r w x' (x' - θ⁻¹ • z')‖ ≤
              (‖u‖ / (r ! : ℝ)) * ‖z'‖ ^ ((r : ℝ) + β) * θ ^ (-((r : ℝ) + β)) := fun x' z' => by
          have h1 := norm_sub_taylorPoly_le_of_holder hrpos (x₀ := x') (x := x' - θ⁻¹ • z')
            (C := ‖u‖) isOpen_univ convex_univ hw_cd.contDiffOn (mem_univ x')
            (mem_univ (x' - θ⁻¹ • z')) hβpos fun a _ b _ => by
              dsimp only [w]
              rw [norm_iteratedFDeriv_iteratedFDeriv_sub, hmr]
              simpa only [dist_eq_norm] using u.norm_iteratedFDeriv_sub_le a b
          rw [hdist_rpow hθ_pos (p := (r : ℝ) + β) x' z'] at h1
          calc _ ≤ ‖u‖ / (r ! : ℝ) * (‖z'‖ ^ ((r : ℝ) + β) * θ ^ (-((r : ℝ) + β))) := h1
            _ = (‖u‖ / (r ! : ℝ)) * ‖z'‖ ^ ((r : ℝ) + β) * θ ^ (-((r : ℝ) + β)) := by ring
        rw [hexp]
        have hnb := norm_sub_smoothingOperator_of_taylor_bound hχ hr_leN hθ_pos hw_cd
          (by positivity) hrem x
        calc _ ≤ I_pow ((r : ℝ) + β) * (‖u‖ / (r ! : ℝ)) * θ ^ (-((r : ℝ) + β)) := hnb
          _ = (I_pow ((r : ℝ) + β) / (r ! : ℝ)) * θ ^ (-((r : ℝ) + β)) * ‖u‖ := by ring

/-- **High-order approximation estimate (3(c))**: for `hχ : IsSmoothingKernel N χ`, `α, β ≤ 1`,
`k ≤ j`, `k = j → α ≤ β`, and `(j : ℝ) + β ≤ (k : ℝ) + N + 1`, there exists `C > 0` independent
of `θ ≥ 1` and `u : CkHolderSpace j β (EuclideanSpace ℝ (Fin n)) F` such that
`‖embedOfLe hkj hα hαβ u - S_θ u‖_{k,α} ≤ C * θ ^ (((k : ℝ) + α) - ((j : ℝ) + β)) * ‖u‖`. -/
theorem exists_norm_sub_smoothingCLM_le_rpow {n N k j : ℕ} {α β : ℝ≥0} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : IsSmoothingKernel N χ)
    (hα : α ≤ 1) (hβ : β ≤ 1) (hkj : k ≤ j) (hαβ : k = j → α ≤ β)
    (hN : (j : ℝ) + β ≤ (k : ℝ) + N + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (hθ : 1 ≤ θ)
      (u : CkHolderSpace j β (EuclideanSpace ℝ (Fin n)) F),
      ‖CkHolderSpace.embedOfLe hkj hα hαβ u -
          smoothingCLM hχ.contDiff hχ.hasCompactSupport
            (lt_of_lt_of_le zero_lt_one hθ) k hα u.toBCF‖ ≤
        C * θ ^ (((k : ℝ) + α) - ((j : ℝ) + β)) * ‖u‖ := by
  let a : ℝ := (k : ℝ) + α
  let b : ℝ := (j : ℝ) + β
  let I₀ : ℝ := ∫ z : Eu n, |χ z|
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ => abs_nonneg _
  let C_fn : ∀ (m : ℕ), m ≤ j → ℝ := fun m hm =>
    (norm_iteratedFDeriv_sub_smoothingOperator_le (F := F) hχ hβ hm).choose
  have hC_nn : ∀ m hm, 0 ≤ C_fn m hm := fun m hm =>
    (norm_iteratedFDeriv_sub_smoothingOperator_le (F := F) hχ hβ hm).choose_spec.1
  let C_sup : ℝ := ∑ m : Fin (k + 1), C_fn m.1 ((Nat.lt_succ_iff.mp m.2).trans hkj)
  let C_hol : ℝ :=
    if hlt : k < j then
      2 ^ (1 - (α : ℝ)) * (C_fn k hkj + 1) ^ (1 - (α : ℝ)) * (C_fn (k + 1) hlt + 1) ^ (α : ℝ)
    else max (1 + I₀) (2 * C_fn k hkj)
  have hCsup_nn : 0 ≤ C_sup :=
    Finset.sum_nonneg fun m _ => hC_nn m.1 ((Nat.lt_succ_iff.mp m.2).trans hkj)
  have hChol_nn : 0 ≤ C_hol := by
    dsimp only [C_hol]
    split_ifs with hlt
    · exact mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (by linarith [hC_nn k hkj]) _))
        (Real.rpow_nonneg (by linarith [hC_nn (k + 1) hlt]) _)
    · exact le_max_of_le_left (by linarith)
  refine ⟨C_sup + C_hol + 1, by linarith [hCsup_nn, hChol_nn], ?_⟩
  intro θ hθ u
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  by_cases hu0 : u = 0
  · subst hu0
    have hto0 : (0 : CkHolderSpace j β (Eu n) F).toBCF = 0 := by ext x; simp
    rw [hto0, map_zero, map_zero, sub_zero, norm_zero, norm_zero, mul_zero]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let V := CkHolderSpace.embedOfLe hkj hα hαβ u -
    smoothingCLM hχ.contDiff hχ.hasCompactSupport hθ_pos k hα u.toBCF
  have hu_cd : ContDiff ℝ (j : ℕ) (u : Eu n → F) := u.memCkHolder.contDiff
  have hu_bd : ∀ r ≤ j, ∃ M : ℝ, ∀ x : Eu n, ‖iteratedFDeriv ℝ r (u : Eu n → F) x‖ ≤ M :=
    u.memCkHolder.bounded
  have hV_cd : ContDiff ℝ (j : ℕ) (V : Eu n → F) :=
    hu_cd.sub ((contDiff_smoothingOperator hχ.contDiff hχ.hasCompactSupport
      hθ_pos u.toBCF).of_le (WithTop.coe_le_coe.mpr le_top))
  have hcomm_diff : ∀ {m : ℕ} (hm : m ≤ j) (x : Eu n),
      iteratedFDeriv ℝ m (V : Eu n → F) x =
        iteratedFDeriv ℝ m (u : Eu n → F) x -
          smoothingOperator χ θ (iteratedFDeriv ℝ m (u : Eu n → F)) x := fun {m} hm x => by
    have h1 : (V : Eu n → F) = (u : Eu n → F) - smoothingOperator χ θ u := rfl
    have hS_cd : ContDiff ℝ m (smoothingOperator χ θ u) :=
      (contDiff_smoothingOperator hχ.contDiff hχ.hasCompactSupport hθ_pos u.toBCF).of_le
        (WithTop.coe_le_coe.mpr le_top)
    rw [h1, iteratedFDeriv_sub_apply (hu_cd.contDiffAt.of_le (by exact_mod_cast hm))
      hS_cd.contDiffAt]
    congr 1
    exact iteratedFDeriv_smoothingOperator (hχ.contDiff.continuous.integrable_of_hasCompactSupport
      hχ.hasCompactSupport) hθ_pos hu_cd hu_bd hm x
  have hsum : (∑ m : Fin (k + 1), ‖V.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖) ≤
      C_sup * θ ^ (a - b) * ‖u‖ := by
    calc (∑ m : Fin (k + 1), ‖V.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖)
        ≤ ∑ m : Fin (k + 1), C_fn m.1 ((Nat.lt_succ_iff.mp m.2).trans hkj) * θ ^ (a - b) * ‖u‖ := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hm_k := Nat.lt_succ_iff.mp m.2
          have hm_j := hm_k.trans hkj
          have hexp : -min (b - m.1) ((N : ℝ) + 1) ≤ a - b := by
            have h1 : (m.1 : ℝ) ≤ k := by exact_mod_cast hm_k
            have h2 : (0 : ℝ) ≤ α := α.coe_nonneg
            exact neg_le.mpr (le_min (by dsimp only [a, b]; linarith)
              (by dsimp only [a, b]; linarith))
          refine BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg (hC_nn m.1 hm_j)
            (Real.rpow_nonneg hθ_pos.le _)) hu_pos.le) |>.mpr fun x => ?_
          rw [CkHolderSpace.iteratedFDerivBCF_apply, hcomm_diff hm_j x]
          have hspec :=
              (norm_iteratedFDeriv_sub_smoothingOperator_le (F := F) hχ hβ hm_j).choose_spec.2
            hθ u x
          exact hspec.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hθ hexp) (hC_nn m.1 hm_j)) hu_pos.le)
      _ = C_sup * θ ^ (a - b) * ‖u‖ := by simp_rw [← Finset.sum_mul, C_sup]
  have hhol : (nnHolderNorm α (iteratedFDeriv ℝ k (V : Eu n → F)) : ℝ) ≤
      C_hol * θ ^ (a - b) * ‖u‖ := by
    rcases Nat.lt_or_eq_of_le hkj with hlt | rfl
    · have hV_k1cd : ContDiff ℝ (k + 1 : ℕ) (V : Eu n → F) :=
        hV_cd.of_le (by exact_mod_cast hlt)
      have hmin_k : min (((j : ℝ) + β) - k) ((N : ℝ) + 1) = ((j : ℝ) + β) - k :=
        min_eq_left (by linarith)
      have hmin_k1 : min (((j : ℝ) + β) - ((k + 1 : ℕ) : ℝ)) ((N : ℝ) + 1) =
          ((j : ℝ) + β) - ((k + 1 : ℕ) : ℝ) :=
        min_eq_left (by push_cast; linarith)
      have hbd0 : ∀ x, ‖iteratedFDeriv ℝ k (V : Eu n → F) x‖ ≤
          (C_fn k hkj + 1) * θ ^ ((k : ℝ) - b) * ‖u‖ := fun x => by
        rw [hcomm_diff hkj x]
        have h1 := (norm_iteratedFDeriv_sub_smoothingOperator_le (F := F) hχ hβ hkj).choose_spec.2
          hθ u x
        have hpow : θ ^ (-min (((j : ℝ) + β) - k) ((N : ℝ) + 1)) = θ ^ ((k : ℝ) - b) := by
          congr 1; rw [hmin_k]; dsimp only [b]; ring
        calc _ ≤ C_fn k hkj * θ ^ (-min (((j : ℝ) + β) - k) ((N : ℝ) + 1)) * ‖u‖ := h1
          _ = C_fn k hkj * θ ^ ((k : ℝ) - b) * ‖u‖ := by rw [hpow]
          _ ≤ (C_fn k hkj + 1) * θ ^ ((k : ℝ) - b) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
                (Real.rpow_nonneg hθ_pos.le _)) hu_pos.le
      have hbd1 : ∀ x, ‖iteratedFDeriv ℝ (k + 1) (V : Eu n → F) x‖ ≤
          (C_fn (k + 1) hlt + 1) * θ ^ (((k + 1 : ℕ) : ℝ) - b) * ‖u‖ := fun x => by
        rw [hcomm_diff hlt x]
        have h1 := (norm_iteratedFDeriv_sub_smoothingOperator_le (F := F) hχ hβ hlt).choose_spec.2
          hθ u x
        have hpow : θ ^ (-min (((j : ℝ) + β) - (k.succ : ℕ)) ((N : ℝ) + 1)) =
            θ ^ (((k + 1 : ℕ) : ℝ) - b) := by
          congr 1; rw [Nat.succ_eq_add_one, hmin_k1]; dsimp only [b]; ring
        calc _ ≤ C_fn (k + 1) hlt *
              θ ^ (-min (((j : ℝ) + β) - (k.succ : ℕ)) ((N : ℝ) + 1)) * ‖u‖ := h1
          _ = C_fn (k + 1) hlt * θ ^ (((k + 1 : ℕ) : ℝ) - b) * ‖u‖ := by rw [hpow]
          _ ≤ (C_fn (k + 1) hlt + 1) * θ ^ (((k + 1 : ℕ) : ℝ) - b) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
                (Real.rpow_nonneg hθ_pos.le _)) hu_pos.le
      have hrp := nnHolderNorm_le_rpow_scaled hα hV_k1cd hθ_pos hu_pos (hC_nn k hkj)
        (hC_nn (k + 1) hlt) hbd0 hbd1
      have hexp : ((k : ℝ) - b) * (1 - (α : ℝ)) + (((k + 1 : ℕ) : ℝ) - b) * (α : ℝ) = a - b := by
        dsimp only [a]; push_cast; ring
      have hC_eq : C_hol = 2 ^ (1 - (α : ℝ)) * (C_fn k hkj + 1) ^ (1 - (α : ℝ)) *
          (C_fn (k + 1) hlt + 1) ^ (α : ℝ) := by simp [C_hol, hlt]
      rwa [hexp, ← hC_eq] at hrp
    · have hαβ' : (α : ℝ) ≤ (β : ℝ) := hαβ rfl
      have hC_eq : C_hol = max (1 + I₀) (2 * C_fn k hkj) := by simp [C_hol]
      have hnn : 0 ≤ C_hol * θ ^ (a - b) * ‖u‖ :=
        mul_nonneg (mul_nonneg hChol_nn (Real.rpow_nonneg hθ_pos.le _)) hu_pos.le
      have hhw : HolderWith (Real.toNNReal (C_hol * θ ^ (a - b) * ‖u‖)) α
          (iteratedFDeriv ℝ k (V : Eu n → F)) := by
        refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
        rw [Real.coe_toNNReal _ hnn, dist_eq_norm]
        by_cases hle : dist x y ≤ θ⁻¹
        · rw [hcomm_diff hkj x, hcomm_diff hkj y]
          have htri : ‖(iteratedFDeriv ℝ k (u : Eu n → F) x -
                smoothingOperator χ θ (iteratedFDeriv ℝ k (u : Eu n → F)) x) -
              (iteratedFDeriv ℝ k (u : Eu n → F) y -
                smoothingOperator χ θ (iteratedFDeriv ℝ k (u : Eu n → F)) y)‖ ≤
              ‖iteratedFDeriv ℝ k (u : Eu n → F) x - iteratedFDeriv ℝ k (u : Eu n → F) y‖ +
                ‖smoothingOperator χ θ (iteratedFDeriv ℝ k (u : Eu n → F)) x -
                  smoothingOperator χ θ (iteratedFDeriv ℝ k (u : Eu n → F)) y‖ := by
            rw [show ∀ a1 b1 c1 d1 : ContinuousMultilinearMap ℝ (fun _ : Fin k => Eu n) F,
                (a1 - b1) - (c1 - d1) = (a1 - c1) - (b1 - d1) by intros; abel]
            exact norm_sub_le _ _
          have hu_diff : ‖iteratedFDeriv ℝ k (u : Eu n → F) x -
              iteratedFDeriv ℝ k (u : Eu n → F) y‖ ≤ ‖u‖ * dist x y ^ (β : ℝ) := by
            simpa only [dist_eq_norm] using u.norm_iteratedFDeriv_sub_le x y
          have hhol_u : HolderWith (nnHolderNorm β (iteratedFDeriv ℝ k (u : Eu n → F))) β
              (iteratedFDeriv ℝ k (u : Eu n → F)) := u.memCkHolder.holder.holderWith
          have hS_diff : ‖smoothingOperator χ θ (iteratedFDeriv ℝ k (u : Eu n → F)) x -
                smoothingOperator χ θ (iteratedFDeriv ℝ k (u : Eu n → F)) y‖ ≤
              I₀ * ‖u‖ * dist x y ^ (β : ℝ) :=
            (norm_smoothingOperator_sub_le_of_holder hχ.contDiff hχ.hasCompactSupport hθ_pos
              (hu_cd.continuous_iteratedFDeriv le_rfl) hhol_u x y).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left u.nnHolderNorm_iteratedFDeriv_le hI₀_nn)
                (Real.rpow_nonneg dist_nonneg _))
          have hd := rpow_dist_le_of_le_inv hθ_pos α.coe_nonneg hαβ' hle
          rw [show (α : ℝ) - β = a - b by dsimp only [a, b]; ring] at hd
          calc _ ≤ (1 + I₀) * ‖u‖ * dist x y ^ (β : ℝ) := by linarith [htri, hu_diff, hS_diff]
            _ ≤ (1 + I₀) * ‖u‖ * (θ ^ (a - b) * dist x y ^ (α : ℝ)) :=
                mul_le_mul_of_nonneg_left hd (mul_nonneg (by linarith) hu_pos.le)
            _ = (1 + I₀) * θ ^ (a - b) * ‖u‖ * dist x y ^ (α : ℝ) := by ring
            _ ≤ C_hol * θ ^ (a - b) * ‖u‖ * dist x y ^ (α : ℝ) := by
                rw [hC_eq]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_left (1 + I₀) (2 * C_fn k hkj))
                    (Real.rpow_nonneg hθ_pos.le _))
                  hu_pos.le) (Real.rpow_nonneg dist_nonneg _)
        · have hmin_eq : min (((k : ℝ) + β) - k) ((N : ℝ) + 1) = β := by
            rw [add_sub_cancel_left]
            exact min_eq_left (by have : (β : ℝ) ≤ 1 := hβ; linarith)
          have hpt : ∀ z, ‖iteratedFDeriv ℝ k (V : Eu n → F) z‖ ≤
              C_fn k hkj * θ ^ (-(β : ℝ)) * ‖u‖ := fun z => by
            rw [hcomm_diff hkj z]
            have h1 :=
                (norm_iteratedFDeriv_sub_smoothingOperator_le (F := F) hχ hβ hkj).choose_spec.2
              hθ u z
            calc _ ≤ C_fn k hkj * θ ^ (-min (((k : ℝ) + β) - k) ((N : ℝ) + 1)) * ‖u‖ := h1
              _ = C_fn k hkj * θ ^ (-(β : ℝ)) * ‖u‖ := by rw [hmin_eq]
          have hd := rpow_dist_le_of_inv_lt hθ_pos α.coe_nonneg (lt_of_not_ge hle)
          rw [Real.rpow_zero, sub_zero] at hd
          have hexp : θ ^ (-(β : ℝ)) * θ ^ (α : ℝ) = θ ^ (a - b) := by
            rw [← Real.rpow_add hθ_pos]; congr 1; dsimp only [a, b]; ring
          calc ‖iteratedFDeriv ℝ k (V : Eu n → F) x - iteratedFDeriv ℝ k (V : Eu n → F) y‖
              ≤ ‖iteratedFDeriv ℝ k (V : Eu n → F) x‖ +
                  ‖iteratedFDeriv ℝ k (V : Eu n → F) y‖ := norm_sub_le _ _
            _ ≤ 2 * C_fn k hkj * θ ^ (-(β : ℝ)) * ‖u‖ * 1 := by linarith [hpt x, hpt y]
            _ ≤ 2 * C_fn k hkj * θ ^ (-(β : ℝ)) * ‖u‖ * (θ ^ (α : ℝ) * dist x y ^ (α : ℝ)) :=
                mul_le_mul_of_nonneg_left hd (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
                  (hC_nn k hkj)) (Real.rpow_nonneg hθ_pos.le _)) hu_pos.le)
            _ = (2 * C_fn k hkj) * (θ ^ (-(β : ℝ)) * θ ^ (α : ℝ)) * ‖u‖ * dist x y ^ (α : ℝ) := by
                ring
            _ ≤ C_hol * θ ^ (a - b) * ‖u‖ * dist x y ^ (α : ℝ) := by
                rw [hexp, hC_eq]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hθ_pos.le _))
                  hu_pos.le) (Real.rpow_nonneg dist_nonneg _)
      have hn := hhw.nnholderNorm_le
      rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnn] at hn
  rw [CkHolderSpace.norm_def V]
  change (∑ m : Fin (k + 1), ‖V.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖) +
      (nnHolderNorm α (iteratedFDeriv ℝ k (V : Eu n → F)) : ℝ) ≤
    (C_sup + C_hol + 1) * θ ^ (a - b) * ‖u‖
  have hpow_nn : 0 ≤ θ ^ (a - b) := Real.rpow_nonneg hθ_pos.le _
  have hle1 : (C_sup + C_hol) * θ ^ (a - b) * ‖u‖ ≤ (C_sup + C_hol + 1) * θ ^ (a - b) * ‖u‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hpow_nn) hu_pos.le
  linarith [add_le_add hsum hhol, hle1]

/-! ### Optional: translation and periodicity invariance (4(b)) -/

/-- `smoothingOperator` commutes with spatial translations. -/
theorem smoothingOperator_translate {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) (u : EuclideanSpace ℝ (Fin n) → F)
    (a x : EuclideanSpace ℝ (Fin n)) :
    smoothingOperator χ θ (fun y => u (y + a)) x = smoothingOperator χ θ u (x + a) := by
  rw [smoothingOperator_eq_integral, smoothingOperator_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [sub_add_eq_add_sub]

/-- `smoothingOperator` preserves periodicity along any period vector `a : EuclideanSpace ℝ (Fin n)`
(in particular `ℤⁿ`-periodicity). -/
theorem smoothingOperator_periodic {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) {u : EuclideanSpace ℝ (Fin n) → F}
    {a : EuclideanSpace ℝ (Fin n)} (hu : ∀ y, u (y + a) = u y)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothingOperator χ θ u (x + a) = smoothingOperator χ θ u x := by
  calc smoothingOperator χ θ u (x + a)
      = smoothingOperator χ θ (fun y => u (y + a)) x :=
        (smoothingOperator_translate χ θ u a x).symm
    _ = smoothingOperator χ θ u x := by simp_rw [hu]

end

end AnalysisBase.Holder
