/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityAssemble
import AnalysisBase.Sobolev.LipschitzMollify

/-!
# `C¹` approximation of Lipschitz tests (`gap:affine-tests`, second half; first part)

Record: `docs/proposals/GR-DUALITY-3.md`. A Lipschitz test `ξ` of the challenge
(`TestLip`: Lipschitz on the closed cylinder, zero on the top) is approximated by `C¹` functions
`ξ_k` on `ℝ × ℝᴺ` such that

* `ξ_k(T,·) = 0` (on all of `ℝᴺ`), so `ξ_k ∈ C¹(Q̄_T)` is a test vanishing at `T`;
* `ξ_k → ξ` uniformly on `Q̄_T`;
* `∇_{t,x} ξ_k` is bounded uniformly in `k` on `Q_T`, and converges to `∇_{t,x} ξ` almost
  everywhere in `Q_T`.

Construction (no reflection is needed): extend `ξ` to a Lipschitz function `g` on `ℝ × ℝᴺ`
(McShane, `LipschitzOnWith.extend_real`), mollify (`exists_lipschitz_mollifiers`) to `G_k`, and
restore the terminal condition by subtracting `θ_k(t) G_k(T,x)`, where
`θ_k(t) = 1 - smoothTransition((T - t)/δ_k)` equals `1` at `t = T` and `0` for `t ≤ T - δ_k`.
Since `|G_k(T,x)| ≤ L r_k` on the closed box (because `ξ(T,x) = 0`) and `r_k/δ_k ≤ 1`, the
correction is `O(r_k)` uniformly with gradient `O(1)`, and it vanishes near each point of the open
cylinder for large `k`.

* `cutoff`, `C1Cyl.ofContDiff`: the cutoff and a `C¹` function on `ℝ × ℝᴺ` as an element of
  `C¹(Q̄_T)`;
* `exists_c1_approx`: the approximating sequence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026
open scoped NNReal

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ}

/-! ### A `C¹` function as an element of `C¹(Q̄_T)` -/

/-- A `C¹` function on `ℝ × ℝᴺ`, as an element of `C¹(Q̄_T)` (value and differential restricted to
the closed cylinder). -/
def C1Cyl.ofContDiff (a b : Point N) (T : ℝ) (g : SpaceTime N → ℝ) (hg : ContDiff ℝ 1 g) :
    C1Cyl a b T :=
  let v : C(CylK a b T, ℝ) := ⟨fun z => g z.1, hg.continuous.comp continuous_subtype_val⟩
  let d : C(CylK a b T, SpaceTime N →L[ℝ] ℝ) :=
    ⟨fun z => fderiv ℝ g z.1, (hg.continuous_fderiv one_ne_zero).comp continuous_subtype_val⟩
  ⟨(v, d), by
    intro y hy
    have hyK : y ∈ closedCylinder a b T := interior_subset hy
    have hKn : closedCylinder a b T ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
    have heq : extendByZero (closedCylinder a b T) v =ᶠ[𝓝 y] g := by
      filter_upwards [hKn] with z hz
      exact extendByZero_of_mem _ _ hz
    have hder : extendDeriv (closedCylinder a b T) d y = fderiv ℝ g y := by
      simp [extendDeriv, hyK, d]
    change HasFDerivAt (extendByZero (closedCylinder a b T) v)
      (extendDeriv (closedCylinder a b T) d y) y
    rw [hder]
    exact ((hg.differentiable one_ne_zero y).hasFDerivAt).congr_of_eventuallyEq heq⟩

theorem C1Cyl.ofContDiff_val {g : SpaceTime N → ℝ} (hg : ContDiff ℝ 1 g) {z : SpaceTime N}
    (hz : z ∈ closedCylinder a b T) : (C1Cyl.ofContDiff a b T g hg).val z = g z := by
  rw [C1Cyl.val_of_mem _ hz]; rfl

theorem C1Cyl.ofContDiff_der {g : SpaceTime N → ℝ} (hg : ContDiff ℝ 1 g) {z : SpaceTime N}
    (hz : z ∈ closedCylinder a b T) : (C1Cyl.ofContDiff a b T g hg).der z = fderiv ℝ g z := by
  simp [C1Cyl.der, extendDeriv, hz, C1Cyl.ofContDiff]

theorem C1Cyl.ofContDiff_mem_topVanish {g : SpaceTime N → ℝ} (hg : ContDiff ℝ 1 g)
    (h : ∀ x, g (T, x) = 0) : C1Cyl.ofContDiff a b T g hg ∈ topVanish a b T := by
  intro z hz
  change g z.1 = 0
  have : z.1 = (T, z.1.2) := Prod.ext hz rfl
  rw [this]; exact h _

/-! ### The cutoff -/

/-- The cutoff `θ(t) = 1 - smoothTransition((T - t)/δ)`: `1` at `t = T`, `0` for `t ≤ T - δ`. -/
def cutoff (T δ : ℝ) (t : ℝ) : ℝ := 1 - Real.smoothTransition ((T - t) / δ)

theorem cutoff_top {T δ : ℝ} : cutoff T δ T = 1 := by
  simp [cutoff, Real.smoothTransition.zero_of_nonpos]

theorem cutoff_nonneg (T δ t : ℝ) : 0 ≤ cutoff T δ t := by
  unfold cutoff; linarith [Real.smoothTransition.le_one ((T - t) / δ)]

theorem cutoff_le_one (T δ t : ℝ) : cutoff T δ t ≤ 1 := by
  unfold cutoff; linarith [Real.smoothTransition.nonneg ((T - t) / δ)]

theorem cutoff_eq_zero {T δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ≤ T - δ) : cutoff T δ t = 0 := by
  unfold cutoff
  rw [Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_div_iff₀ hδ]; linarith

theorem contDiff_cutoff (T δ : ℝ) : ContDiff ℝ 1 (cutoff T δ) := by
  unfold cutoff
  exact contDiff_const.sub ((Real.smoothTransition.contDiff (n := 1)).comp
    ((contDiff_const.sub contDiff_id).div_const δ))

theorem hasDerivAt_cutoff {δ : ℝ} (T t : ℝ) :
    HasDerivAt (cutoff T δ)
      (-(deriv Real.smoothTransition ((T - t) / δ) * (-1 / δ))) t := by
  unfold cutoff
  have h1 : HasDerivAt (fun t : ℝ => (T - t) / δ) (-1 / δ) t :=
    ((hasDerivAt_id t).const_sub T).div_const δ
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((T - t) / δ))
      ((T - t) / δ) :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) _).hasDerivAt
  exact (h2.comp t h1).const_sub 1

/-- `smoothTransition` has a bounded derivative. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |deriv Real.smoothTransition x| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have := hM x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have h0 : deriv Real.smoothTransition x = 0 := by
      rcases not_and_or.mp hx with h | h
      · have hx0 : x < 0 := not_le.mp h
        have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hx0] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [this.deriv_eq]; simp
      · have hx1 : 1 < x := not_le.mp h
        have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hx1] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [this.deriv_eq]; simp
    rw [h0]; simp

/-! ### The approximating sequence -/

/-- **`C¹` approximation of a Lipschitz test.** There are `C¹` functions `ξ_k` on `ℝ × ℝᴺ`,
vanishing on the whole hyperplane `t = T`, converging uniformly on `Q̄_T` to `ξ`, with gradients
bounded on `Q_T` independently of `k` and converging almost everywhere in `Q_T` to the gradient
of `ξ` (the a.e. gradient `fderiv`). -/
theorem exists_c1_approx (hT : 0 < T) (ξ : TestLip N a b T) :
    ∃ (Gt : ℕ → SpaceTime N → ℝ) (B : ℝ) (e : ℕ → ℝ), 0 ≤ B ∧
      (∀ k, ContDiff ℝ 1 (Gt k)) ∧ (∀ k x, Gt k (T, x) = 0) ∧
      Tendsto e atTop (𝓝 0) ∧
      (∀ k, ∀ z ∈ closedCylinder a b T, |Gt k z - ξ.toFun z| ≤ e k) ∧
      (∀ k, ∀ z ∈ cylinder a b T, ∀ v, |fderiv ℝ (Gt k) z v| ≤ B * ‖v‖) ∧
      ∀ v, ∀ᵐ z ∂(cylMeasure a b T),
        Tendsto (fun k => fderiv ℝ (Gt k) z v) atTop (𝓝 (fderiv ℝ ξ.toFun z v)) := by
  obtain ⟨K, hK⟩ := ξ.lipschitz
  obtain ⟨g, hg, hgeq⟩ := hK.extend_real
  have hgξ : ∀ z ∈ closedCylinder a b T, g z = ξ.toFun z := fun z hz => (hgeq hz).symm
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδdef
  set r : ℕ → ℝ := fun k => δ k ^ 2 with hrdef
  have hδpos : ∀ k, 0 < δ k := fun k => by simp only [hδdef]; positivity
  have hδle : ∀ k, δ k ≤ 1 := fun k => by
    simp only [hδdef]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : ∀ k, 0 < r k := fun k => by simp only [hrdef]; exact pow_pos (hδpos k) 2
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have := hδ0.pow 2
    simpa [hrdef] using this
  have hμ : (volume : Measure (SpaceTime N)).IsAddHaarMeasure := by
    change (volume.prod volume : Measure (ℝ × Point N)).IsAddHaarMeasure
    infer_instance
  obtain ⟨G, hGd, hGu, hGb, hGl⟩ :=
    AnalysisBase.Sobolev.exists_lipschitz_mollifiers (volume : Measure (SpaceTime N)) hg r hr hr0
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  -- the value of `G k` on the top of the closed box
  have hGtop : ∀ k (x : Point N), x ∈ boxClosed a b → |G k (T, x)| ≤ K * r k := by
    intro k x hx
    have hmem : ((T, x) : SpaceTime N) ∈ closedCylinder a b T := ⟨⟨hT.le, le_rfl⟩, hx⟩
    have h0 : g (T, x) = 0 := by rw [hgξ _ hmem]; exact ξ.zero_top x hx
    have := hGu k (T, x)
    rwa [h0, sub_zero] at this
  let Gt : ℕ → SpaceTime N → ℝ := fun k z => G k z - cutoff T (δ k) z.1 * G k (T, z.2)
  have hGtd : ∀ k, ContDiff ℝ 1 (Gt k) := fun k =>
    (hGd k).sub (((contDiff_cutoff T (δ k)).comp contDiff_fst).mul
      ((hGd k).comp (contDiff_const.prodMk contDiff_snd)))
  refine ⟨Gt, K * (2 + M), fun k => 2 * K * r k, mul_nonneg K.coe_nonneg (by linarith), hGtd,
    fun k x => ?_, ?_, ?_, ?_, ?_⟩
  · simp [Gt, cutoff_top]
  · have := (hr0.const_mul (2 * (K : ℝ)))
    simpa using this
  · intro k z hz
    have hz2 : z.2 ∈ boxClosed a b := hz.2
    have h1 := hGu k z
    rw [hgξ z hz] at h1
    have h2 := hGtop k z.2 hz2
    have hθ0 := cutoff_nonneg T (δ k) z.1
    have hθ1 := cutoff_le_one T (δ k) z.1
    have : |Gt k z - ξ.toFun z| ≤ |G k z - ξ.toFun z| + |cutoff T (δ k) z.1 * G k (T, z.2)| := by
      have : Gt k z - ξ.toFun z = (G k z - ξ.toFun z) - cutoff T (δ k) z.1 * G k (T, z.2) := by
        simp only [Gt]; ring
      rw [this]; exact abs_sub _ _
    refine this.trans ?_
    rw [abs_mul, abs_of_nonneg hθ0]
    have : cutoff T (δ k) z.1 * |G k (T, z.2)| ≤ 1 * (K * r k) :=
      mul_le_mul hθ1 h2 (abs_nonneg _) zero_le_one
    linarith
  · intro k z hz v
    have hz2 : z.2 ∈ boxClosed a b := boxOpen_subset a b hz.2
    have hH := hGtop k z.2 hz2
    set θ := cutoff T (δ k) z.1 with hθdef
    set d := deriv Real.smoothTransition ((T - z.1) / δ k) with hd
    have hθd : HasFDerivAt (fun y : SpaceTime N => cutoff T (δ k) y.1)
        ((-(d * (-1 / δ k))) • ContinuousLinearMap.fst ℝ ℝ (Point N)) z :=
      (hasDerivAt_cutoff (δ := δ k) T z.1).comp_hasFDerivAt z hasFDerivAt_fst
    have hmap : HasFDerivAt (fun y : SpaceTime N => ((T, y.2) : SpaceTime N))
        ((0 : SpaceTime N →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (Point N))) z :=
      (hasFDerivAt_const T z).prodMk hasFDerivAt_snd
    have hHd : HasFDerivAt (fun y : SpaceTime N => G k (T, y.2))
        ((fderiv ℝ (G k) (T, z.2)).comp
          ((0 : SpaceTime N →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (Point N)))) z :=
      (((hGd k).differentiable one_ne_zero _).hasFDerivAt).comp z hmap
    have hcd := hθd.mul hHd
    have hGd' := ((hGd k).differentiable one_ne_zero z).hasFDerivAt
    have hfd := (hGd'.sub hcd).fderiv
    have hGt : Gt k = G k - (fun y => cutoff T (δ k) y.1) * fun y => G k (T, y.2) := rfl
    rw [hGt, hfd]
    simp only [sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      zero_apply, smul_eq_mul]
    have hA := hGb k z v
    have hB : |fderiv ℝ (G k) (T, z.2) (0, v.2)| ≤ K * ‖v‖ := by
      refine (hGb k (T, z.2) (0, v.2)).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      simp [Prod.norm_def, norm_nonneg]
    have hv1 : |v.1| ≤ ‖v‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le v
    have hθ0 := cutoff_nonneg T (δ k) z.1
    have hθ1 := cutoff_le_one T (δ k) z.1
    have hδp := hδpos k
    have hdM := hM ((T - z.1) / δ k)
    have hterm : |G k (T, z.2) * (-(d * (-1 / δ k)) * v.1)| ≤ K * (M * δ k) * ‖v‖ := by
      have e1 : |-(d * (-1 / δ k)) * v.1| ≤ (M * (1 / δ k)) * ‖v‖ := by
        rw [abs_mul, abs_neg, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hδp]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hdM (by positivity)) hv1 (abs_nonneg _)
          (by positivity)
      calc |G k (T, z.2) * (-(d * (-1 / δ k)) * v.1)|
          = |G k (T, z.2)| * |-(d * (-1 / δ k)) * v.1| := abs_mul _ _
        _ ≤ (K * r k) * ((M * (1 / δ k)) * ‖v‖) :=
          mul_le_mul hH e1 (abs_nonneg _) (by positivity)
        _ = K * (M * δ k) * ‖v‖ := by simp only [hrdef]; field_simp
    have hYb : |cutoff T (δ k) z.1 * fderiv ℝ (G k) (T, z.2) (0, v.2)| ≤ K * ‖v‖ := by
      rw [abs_mul, abs_of_nonneg hθ0]
      calc cutoff T (δ k) z.1 * |fderiv ℝ (G k) (T, z.2) (0, v.2)|
          ≤ 1 * (K * ‖v‖) := mul_le_mul hθ1 hB (abs_nonneg _) zero_le_one
        _ = K * ‖v‖ := one_mul _
    have hMδ : K * (M * δ k) * ‖v‖ ≤ K * M * ‖v‖ := by
      have : M * δ k ≤ M := by nlinarith [hδle k]
      have h2 : (K : ℝ) * (M * δ k) ≤ K * M := mul_le_mul_of_nonneg_left this K.coe_nonneg
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    calc _ ≤ |fderiv ℝ (G k) z v| + |cutoff T (δ k) z.1 * fderiv ℝ (G k) (T, z.2) (0, v.2) +
          G k (T, z.2) * (-(d * (-1 / δ k)) * v.1)| := abs_sub _ _
      _ ≤ |fderiv ℝ (G k) z v| + (|cutoff T (δ k) z.1 * fderiv ℝ (G k) (T, z.2) (0, v.2)| +
          |G k (T, z.2) * (-(d * (-1 / δ k)) * v.1)|) := by gcongr; exact abs_add_le _ _
      _ ≤ K * ‖v‖ + (K * ‖v‖ + K * M * ‖v‖) := by
          linarith [hA, hYb, hterm.trans hMδ]
      _ = K * (2 + M) * ‖v‖ := by ring
  · intro v
    have hae' : ∀ᵐ z ∂(cylMeasure a b T),
        Tendsto (fun k => fderiv ℝ (G k) z v) atTop (𝓝 (fderiv ℝ g z v)) :=
      ae_restrict_of_ae (hGl v)
    filter_upwards [hae', ae_restrict_mem (measurableSet_cylinder a b T)] with z hz hzc
    have hzt : z.1 < T := hzc.1.2
    have hnh : closedCylinder a b T ∈ 𝓝 z :=
      mem_interior_iff_mem_nhds.mp (by rw [interior_closedCylinder]; exact hzc)
    have hgv : fderiv ℝ g z v = fderiv ℝ ξ.toFun z v := by
      have : g =ᶠ[𝓝 z] ξ.toFun := by
        filter_upwards [hnh] with y hy using hgξ y hy
      rw [this.fderiv_eq]
    rw [← hgv]
    refine hz.congr' ?_
    filter_upwards [hδ0.eventually (Iio_mem_nhds (sub_pos.mpr hzt))] with k hk
    have hk' : δ k < T - z.1 := hk
    have : Gt k =ᶠ[𝓝 z] G k := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
        (show z.1 < T - δ k by linarith)] with y hy
      have hy' : y.1 < T - δ k := hy
      simp [Gt, cutoff_eq_zero (hδpos k) hy'.le]
    rw [this.fderiv_eq]

end GomesRicciardiChallenge
end
