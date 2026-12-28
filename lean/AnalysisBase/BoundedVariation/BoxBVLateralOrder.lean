/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVUnique
import AnalysisBase.BoundedVariation.BoxBVSmoothInequality

/-!
# The lateral trace of a nonnegative function is nonnegative

For a `HasBoxBV` function `w` with `w ≥ 0` almost everywhere in the cylinder, the lateral witness
`wLat` is `≥ 0` almost everywhere on each face (`HasBoxBV.lateralFace_nonneg`) and on the lateral
boundary (`HasBoxBV.lateral_nonneg`). With `HasBoxBV.sub` this orders the lateral traces of two
ordered functions of the class.

Proof (face `x_i = c`). Test the Green identity in `x_i` with `φ = ψ̂ · ρ_ε(x_i)`, where
`ψ ≥ 0` is a smooth test supported away from the opposite face, `ψ̂(t,x) = ψ(t, x[i := c])` does
not depend on `x_i` and `ρ_ε` is a smooth monotone cutoff equal to `1` at `c` and to `0` at the
opposite face. Then `∂_i φ = ψ̂ ρ_ε'` has the sign of the outward normal, `w ≥ 0`, and the term
`∫ g_i φ` tends to `0` with `ε` (dominated convergence: the support of `ρ_ε` shrinks to the face).
Hence `∫_{face} w_Lat ψ ≥ 0` for all such `ψ`, and the one-sided fundamental lemma on the face
(`boxBV_ae_nonpos_of_smooth_tests_measure`) gives the claim.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section LateralOrder

variable {n : ℕ}

/-- The cutoff in the coordinate `x_i`: `1` at `s = c`, `0` when `κ (s - c) ≤ -2 ε`, smooth,
monotone in the direction `κ`. -/
def faceCut (κ c ε : ℝ) (s : ℝ) : ℝ := Real.smoothTransition (κ * (s - c) / ε + 2)

theorem contDiff_faceCut (κ c ε : ℝ) : ContDiff ℝ ∞ (faceCut κ c ε) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const ε |>.add contDiff_const)

theorem faceCut_nonneg (κ c ε s : ℝ) : 0 ≤ faceCut κ c ε s := Real.smoothTransition.nonneg _

theorem faceCut_le_one (κ c ε s : ℝ) : faceCut κ c ε s ≤ 1 := Real.smoothTransition.le_one _

theorem faceCut_self (κ c ε : ℝ) : faceCut κ c ε c = 1 := by
  simp only [faceCut, sub_self, mul_zero, zero_div, zero_add]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

theorem faceCut_eq_zero {κ c ε s : ℝ} (hκ : κ ^ 2 = 1) (hε : 0 < ε) (h : κ * (s - c) ≤ -(2 * ε)) :
    faceCut κ c ε s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : κ * (s - c) / ε ≤ -2 := by
    rw [div_le_iff₀ hε]; linarith
  linarith

/-- The derivative of the cutoff times the direction `κ` is nonnegative. -/
theorem faceCut_deriv_nonneg {κ c ε : ℝ} (hκ : κ ^ 2 = 1) (hε : 0 < ε) (s : ℝ) :
    0 ≤ κ * deriv (faceCut κ c ε) s := by
  have h1 : HasDerivAt (fun s => κ * (s - c) / ε + 2) (κ / ε) s := by
    have := (((hasDerivAt_id s).sub_const c).const_mul κ).div_const ε |>.add_const 2
    simpa [mul_one] using this
  have h2 : HasDerivAt (faceCut κ c ε) (deriv Real.smoothTransition (κ * (s - c) / ε + 2) *
      (κ / ε)) s := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        _).hasDerivAt.comp s h1
  rw [h2.deriv]
  have hm : 0 ≤ deriv Real.smoothTransition (κ * (s - c) / ε + 2) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have : κ * (deriv Real.smoothTransition (κ * (s - c) / ε + 2) * (κ / ε)) =
      deriv Real.smoothTransition (κ * (s - c) / ε + 2) * (κ ^ 2 / ε) := by ring
  rw [this, hκ]
  exact mul_nonneg hm (by positivity)

section Face

theorem contDiff_coord (i : Fin (n + 1)) :
    ContDiff ℝ 1 (fun z : ℝ × (Fin (n + 1) → ℝ) => z.2 i) :=
  (contDiff_pi.1 (contDiff_snd : ContDiff ℝ 1 (fun z : ℝ × (Fin (n + 1) → ℝ) => z.2))) i

variable {a b : Fin (n + 1) → ℝ} {T : ℝ} {w : ℝ × (Fin (n + 1) → ℝ) → ℝ}
  {g : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
  {τ : SignedMeasure (ℝ × (Fin (n + 1) → ℝ))}
  {w0 wEnd : (Fin (n + 1) → ℝ) → ℝ} {wLat : ℝ × (Fin (n + 1) → ℝ) → ℝ}

/-- `ψ` with the `i`-th space coordinate frozen at `c`. -/
def freezeCoord (i : Fin (n + 1)) (c : ℝ) (ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (z : ℝ × (Fin (n + 1) → ℝ)) : ℝ :=
  ψ (z.1, Function.update z.2 i c)

theorem contDiff_freezeCoord (i : Fin (n + 1)) (c : ℝ) {ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) : ContDiff ℝ 1 (freezeCoord i c ψ) := by
  refine hψ.comp (contDiff_fst.prodMk (contDiff_pi.2 fun k => ?_))
  by_cases hk : k = i
  · subst hk; simpa using contDiff_const
  · simpa [Function.update_of_ne hk] using contDiff_coord k

theorem freezeCoord_of_eq (i : Fin (n + 1)) (c : ℝ) (ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    {z : ℝ × (Fin (n + 1) → ℝ)} (hz : z.2 i = c) : freezeCoord i c ψ z = ψ z := by
  unfold freezeCoord
  congr 1
  refine Prod.ext rfl ?_
  rw [← hz]
  exact Function.update_eq_self i z.2

theorem fderiv_freezeCoord_dir (i : Fin (n + 1)) (c : ℝ) {ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (z : ℝ × (Fin (n + 1) → ℝ)) :
    fderiv ℝ (freezeCoord i c ψ) z (0, Pi.single i 1) = 0 := by
  have hd := ((contDiff_freezeCoord i c hψ).differentiable one_ne_zero z).hasFDerivAt
  set v : ℝ × (Fin (n + 1) → ℝ) := (0, Pi.single i 1) with hv
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    simpa using this
  have hl : HasDerivAt (fun s : ℝ => freezeCoord i c ψ (z + s • v))
      (fderiv ℝ (freezeCoord i c ψ) z v) 0 := by
    have h0 : z + (0 : ℝ) • v = z := by simp
    have hd' : HasFDerivAt (freezeCoord i c ψ) (fderiv ℝ (freezeCoord i c ψ) z)
        (z + (0 : ℝ) • v) := by
      rw [h0]; exact hd
    exact HasFDerivAt.comp_hasDerivAt (l := freezeCoord i c ψ) (f := fun s : ℝ => z + s • v)
      (0 : ℝ) hd' hline
  have hc : (fun s : ℝ => freezeCoord i c ψ (z + s • v)) = fun _ => freezeCoord i c ψ z := by
    funext s
    unfold freezeCoord
    congr 1
    refine Prod.ext (by simp [hv]) ?_
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [hv, Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  rw [hc] at hl
  exact hl.unique (hasDerivAt_const 0 _)

/-- **The test inequality on a face.** If `w ≥ 0` a.e. and `ψ ≥ 0` is a smooth compactly supported
test vanishing on the opposite face, then `∫_{face} w_Lat ψ ≥ 0`. -/
theorem HasBoxBV.lateralFace_test (hab : ∀ i, a i < b i)
    (h : HasBoxBV a b T w g τ w0 wEnd wLat) (hw : ∀ᵐ z ∂(boxCylinderMeasure a b T), 0 ≤ w z)
    (i : Fin (n + 1)) (upper : Bool) {ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ z, 0 ≤ ψ z)
    (hψv : ∀ z : ℝ × (Fin (n + 1) → ℝ), z.2 i = (if upper then a i else b i) → ψ z = 0) :
    0 ≤ ∫ z, wLat z * ψ z ∂(boxLateralFaceMeasure a b T i upper) := by
  classical
  set c : ℝ := if upper then b i else a i with hc
  set c' : ℝ := if upper then a i else b i with hc'
  set κ : ℝ := if upper then 1 else -1 with hκdef
  have hκ : κ ^ 2 = 1 := by cases upper <;> simp [hκdef]
  have hcc : κ * (c' - c) = -(b i - a i) := by
    cases upper <;> simp [hc, hc', hκdef] <;> ring
  have hlen : 0 < b i - a i := sub_pos.2 (hab i)
  set ν := boxLateralFaceMeasure a b T i upper with hν
  set μ := boxCylinderMeasure a b T with hμ
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  obtain ⟨Cψ, hCψ⟩ := hψc.exists_bound_of_continuous hψ.continuous
  set ψh := freezeCoord i c ψ with hψhdef
  have hψh : ContDiff ℝ 1 ψh := contDiff_freezeCoord i c hψ1
  have hψh0 : ∀ z, 0 ≤ ψh z := fun z => hψ0 _
  have hψhb : ∀ z, ψh z ≤ Cψ := fun z =>
    (le_abs_self _).trans (by simpa [hψhdef, freezeCoord] using hCψ (z.1, Function.update z.2 i c))
  set φ : ℝ → ℝ × (Fin (n + 1) → ℝ) → ℝ := fun ε z => ψh z * faceCut κ c ε (z.2 i) with hφ
  have hφd : ∀ ε, ContDiff ℝ 1 (φ ε) := fun ε =>
    hψh.mul (((contDiff_faceCut κ c ε).of_le (by simp)).comp
      (contDiff_coord i))
  have hφface : ∀ ε, ∀ z : ℝ × (Fin (n + 1) → ℝ), z.2 i = c → φ ε z = ψ z := by
    intro ε z hz
    simp only [hφ, hψhdef, freezeCoord_of_eq i c ψ hz, hz, faceCut_self, mul_one]
  have hφopp : ∀ ε, 0 < ε → ε ≤ (b i - a i) / 2 → ∀ z : ℝ × (Fin (n + 1) → ℝ), z.2 i = c' →
      φ ε z = 0 := by
    intro ε hε hεle z hz
    simp only [hφ, hz]
    rw [faceCut_eq_zero hκ hε (by rw [hcc]; linarith), mul_zero]
  have hdφ : ∀ ε z, fderiv ℝ (φ ε) z (0, Pi.single i 1) =
      ψh z * deriv (faceCut κ c ε) (z.2 i) := by
    intro ε z
    have h1 : HasFDerivAt (fun z : ℝ × (Fin (n + 1) → ℝ) => faceCut κ c ε (z.2 i))
        (deriv (faceCut κ c ε) (z.2 i) •
          ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin (n + 1) → ℝ))))
        z := by
      have hco : HasFDerivAt (fun z : ℝ × (Fin (n + 1) → ℝ) => z.2 i)
          ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin (n + 1) → ℝ))) z :=
        ((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin (n + 1) → ℝ))).hasFDerivAt
      exact (((contDiff_faceCut κ c ε).differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt
        z hco
    have h2 := (hψh.differentiable one_ne_zero z).hasFDerivAt.mul h1
    have h3 := h2.fderiv
    have hφeq : φ ε = fun z => ψh z * faceCut κ c ε (z.2 i) := rfl
    rw [hφeq, show (fun z : ℝ × (Fin (n + 1) → ℝ) => ψh z * faceCut κ c ε (z.2 i)) =
      ψh * fun z => faceCut κ c ε (z.2 i) from rfl, h3]
    simp [fderiv_freezeCoord_dir i c hψ1 z, hψhdef]
  -- the open cylinder
  have hcoord : ∀ᵐ z ∂μ, a i < z.2 i ∧ z.2 i < b i := by
    filter_upwards [ae_restrict_mem (measurableSet_boxCylinder a b T)] with z hz
    have : z.2 ∈ boxOpen a b := hz.2
    simpa [boxOpen] using this i (mem_univ i)
  -- the Green identity on the face
  have hG : ∀ ε, 0 < ε → ε ≤ (b i - a i) / 2 →
      κ * ∫ z, wLat z * ψ z ∂ν =
        ∫ z, (w z * (ψh z * deriv (faceCut κ c ε) (z.2 i)) + g z i * φ ε z) ∂μ := by
    intro ε hε hεle
    have e := h.green_space (φ ε) (hφd ε) i
    simp only [hdφ] at e
    rw [e]
    have hfaceψ : ∫ z, wLat z * φ ε z ∂ν = ∫ z, wLat z * ψ z ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [boxBV_lateralFace_ae_coord a b T i upper] with z hz
      rw [hφface ε z hz]
    cases upper
    · have h0 : ∫ z, wLat z * φ ε z ∂(boxLateralFaceMeasure a b T i true) = 0 :=
        boxBV_integral_lateralFace_eq_zero a b T i true wLat (φ ε)
          (fun z hz => hφopp ε hε hεle z (by simpa [hc'] using hz))
      have hν' : ν = boxLateralFaceMeasure a b T i false := rfl
      have hκ' : κ = -1 := by simp [hκdef]
      rw [hν'] at hfaceψ ⊢
      rw [h0, zero_sub, ← hfaceψ, hκ']; ring
    · have h0 : ∫ z, wLat z * φ ε z ∂(boxLateralFaceMeasure a b T i false) = 0 :=
        boxBV_integral_lateralFace_eq_zero a b T i false wLat (φ ε)
          (fun z hz => hφopp ε hε hεle z (by simpa [hc'] using hz))
      have hν' : ν = boxLateralFaceMeasure a b T i true := rfl
      have hκ' : κ = 1 := by simp [hκdef]
      rw [hν'] at hfaceψ ⊢
      rw [h0, sub_zero, ← hfaceψ, hκ']; ring
  -- the lower bound for each `ε`
  have hCex : ∀ ε : ℝ, ∃ C : ℝ, ∀ s ∈ Icc (a i) (b i), ‖deriv (faceCut κ c ε) s‖ ≤ C :=
    fun ε => isCompact_Icc.exists_bound_of_continuousOn
      ((contDiff_faceCut κ c ε).continuous_deriv (by simp)).continuousOn
  choose Cρ hCρ using hCex
  have hpos_k : ∀ ε, 0 < ε → ε ≤ (b i - a i) / 2 →
      κ * ∫ z, g z i * φ ε z ∂μ ≤ ∫ z, wLat z * ψ z ∂ν := by
    intro ε hε hεle
    have hGε := hG ε hε hεle
    set C1 := Cρ ε with hC1def
    have hC1 := hCρ ε
    have hfb : ∀ᵐ z ∂μ, ‖ψh z * deriv (faceCut κ c ε) (z.2 i)‖ ≤ Cψ * C1 := by
      filter_upwards [hcoord] with z hz
      rw [norm_mul, Real.norm_of_nonneg (hψh0 z)]
      exact mul_le_mul (hψhb z) (hC1 _ ⟨hz.1.le, hz.2.le⟩) (norm_nonneg _)
        ((hψh0 z).trans (hψhb z))
    have hfm : AEStronglyMeasurable (fun z => ψh z * deriv (faceCut κ c ε) (z.2 i)) μ :=
      (hψh.continuous.mul (((contDiff_faceCut κ c ε).continuous_deriv (by simp)).comp
        ((continuous_apply i).comp continuous_snd))).aestronglyMeasurable
    have hA : Integrable (fun z => w z * (ψh z * deriv (faceCut κ c ε) (z.2 i))) μ :=
      h.integrable_u.mul_bdd hfm hfb
    have hB : Integrable (fun z => g z i * φ ε z) μ := by
      refine (h.integrable_g i).mul_bdd (c := Cψ) (hφd ε).continuous.aestronglyMeasurable ?_
      exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hψh0 z) (faceCut_nonneg _ _ _ _))]
        calc ψh z * faceCut κ c ε (z.2 i) ≤ ψh z * 1 :=
              mul_le_mul_of_nonneg_left (faceCut_le_one _ _ _ _) (hψh0 z)
          _ ≤ Cψ := by rw [mul_one]; exact hψhb z
    have hnnA : 0 ≤ κ * ∫ z, w z * (ψh z * deriv (faceCut κ c ε) (z.2 i)) ∂μ := by
      rw [← integral_const_mul]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hw] with z hz
      have := faceCut_deriv_nonneg (c := c) hκ hε (z.2 i)
      have h1 : 0 ≤ ψh z * (κ * deriv (faceCut κ c ε) (z.2 i)) :=
        mul_nonneg (hψh0 z) this
      calc 0 ≤ w z * (ψh z * (κ * deriv (faceCut κ c ε) (z.2 i))) := mul_nonneg hz h1
        _ = κ * (w z * (ψh z * deriv (faceCut κ c ε) (z.2 i))) := by ring
    rw [integral_add hA hB] at hGε
    have : ∫ z, wLat z * ψ z ∂ν = κ * ((∫ z, w z * (ψh z * deriv (faceCut κ c ε) (z.2 i)) ∂μ) +
        ∫ z, g z i * φ ε z ∂μ) := by
      rw [← hGε, ← mul_assoc]
      have : κ * κ = 1 := by nlinarith [hκ]
      rw [this, one_mul]
    rw [this, mul_add]
    linarith
  -- the limit
  set εk : ℕ → ℝ := fun k => (b i - a i) / (2 * ((k : ℝ) + 1)) with hεk
  have hεpos : ∀ k, 0 < εk k := fun k => by simp only [hεk]; positivity
  have hεle : ∀ k, εk k ≤ (b i - a i) / 2 := fun k => by
    simp only [hεk]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hε0 : Tendsto εk atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => (b i - a i) / 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((b i - a i) / 2)
    refine this.congr fun k => ?_
    simp only [hεk]; field_simp
  have hlim : Tendsto (fun k : ℕ => ∫ z, g z i * φ (εk k) z ∂μ) atTop (𝓝 0) := by
    have hm : ∀ k, AEStronglyMeasurable (fun z => g z i * φ (εk k) z) μ := fun k =>
      (h.integrable_g i).aestronglyMeasurable.mul (hφd (εk k)).continuous.aestronglyMeasurable
    have hb : ∀ k, ∀ᵐ z ∂μ, ‖g z i * φ (εk k) z‖ ≤ ‖g z i‖ * Cψ := by
      intro k
      refine Eventually.of_forall fun z => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hψh0 z) (faceCut_nonneg _ _ _ _))]
      calc ψh z * faceCut κ c (εk k) (z.2 i) ≤ ψh z * 1 :=
            mul_le_mul_of_nonneg_left (faceCut_le_one _ _ _ _) (hψh0 z)
        _ ≤ Cψ := by rw [mul_one]; exact hψhb z
    have hae : ∀ᵐ z ∂μ, Tendsto (fun k => g z i * φ (εk k) z) atTop (𝓝 0) := by
      filter_upwards [hcoord] with z hz
      have hd : 0 < -(κ * (z.2 i - c)) := by
        cases upper
        · simp [hκdef, hc]; linarith [hz.1]
        · simp [hκdef, hc]; linarith [hz.2]
      have hev : ∀ᶠ k in atTop, εk k < -(κ * (z.2 i - c)) / 2 :=
        hε0.eventually (gt_mem_nhds (by positivity))
      refine tendsto_const_nhds.congr' (hev.mono fun k hk => ?_)
      have : φ (εk k) z = 0 := by
        simp only [hφ]
        rw [faceCut_eq_zero hκ (hεpos k) (by linarith), mul_zero]
      simp [this]
    have := tendsto_integral_of_dominated_convergence (fun z => ‖g z i‖ * Cψ) hm
      ((h.integrable_g i).norm.mul_const Cψ) hb hae
    simpa using this
  have hfin := le_of_tendsto_of_tendsto' (hlim.const_mul κ) tendsto_const_nhds
    (fun k => hpos_k (εk k) (hεpos k) (hεle k))
  simpa using hfin

/-- **A nonnegative function has nonnegative lateral trace on each face.** -/
theorem HasBoxBV.lateralFace_nonneg (hab : ∀ i, a i < b i)
    (h : HasBoxBV a b T w g τ w0 wEnd wLat) (hw : ∀ᵐ z ∂(boxCylinderMeasure a b T), 0 ≤ w z)
    (i : Fin (n + 1)) (upper : Bool) :
    ∀ᵐ z ∂(boxLateralFaceMeasure a b T i upper), 0 ≤ wLat z := by
  classical
  set c : ℝ := if upper then b i else a i with hc
  set ν := boxLateralFaceMeasure a b T i upper with hν
  have hlen : 0 < b i - a i := sub_pos.2 (hab i)
  have hVo : IsOpen {z : ℝ × (Fin (n + 1) → ℝ) | |z.2 i - c| < (b i - a i) / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hνV : ν {z : ℝ × (Fin (n + 1) → ℝ) | |z.2 i - c| < (b i - a i) / 2}ᶜ = 0 := by
    have := boxBV_lateralFace_ae_coord a b T i upper
    rw [ae_iff] at this
    refine measure_mono_null (fun z hz => ?_) this
    intro hzc
    exact hz (show |z.2 i - c| < (b i - a i) / 2 by rw [hzc]; simp [hc]; linarith)
  have hint : Integrable (fun z => -wLat z) ν := (integrable_uLat_face h i upper).neg
  have key := boxBV_ae_nonpos_of_smooth_tests_measure hVo hνV hint (fun ψ hψ hcs hs hψ0 => by
    have hvan : ∀ z : ℝ × (Fin (n + 1) → ℝ), z.2 i = (if upper then a i else b i) → ψ z = 0 := by
      intro z hz
      refine image_eq_zero_of_notMem_tsupport fun hh => ?_
      have := hs hh
      have h3 : |z.2 i - c| < (b i - a i) / 2 := this
      rw [hz, abs_lt] at h3
      obtain ⟨h31, h32⟩ := h3
      cases upper <;> simp only [hc, Bool.false_eq_true, ite_false, ite_true] at h31 h32 <;>
        linarith
    have h1 := h.lateralFace_test hab hw i upper hψ hcs hψ0 hvan
    have h2 : ∫ z, ψ z * (-wLat z) ∂ν = -∫ z, wLat z * ψ z ∂ν := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only; ring
    linarith)
  filter_upwards [key] with z hz
  simpa using hz

/-- **A nonnegative function has nonnegative lateral trace.** -/
theorem HasBoxBV.lateral_nonneg (hab : ∀ i, a i < b i)
    (h : HasBoxBV a b T w g τ w0 wEnd wLat) (hw : ∀ᵐ z ∂(boxCylinderMeasure a b T), 0 ≤ w z) :
    ∀ᵐ z ∂(boxLateralMeasure a b T), 0 ≤ wLat z := by
  rw [boxLateralMeasure_eq_sum]
  change ∀ᵐ x ∂(∑ i, (boxLateralFaceMeasure a b T i false + boxLateralFaceMeasure a b T i true)),
    0 ≤ wLat x
  rw [ae_finsetSum_measure_iff]
  intro i _
  rw [ae_add_measure_iff]
  exact ⟨h.lateralFace_nonneg hab hw i false, h.lateralFace_nonneg hab hw i true⟩

end Face

end LateralOrder

end

end AnalysisBase.BoundedVariation
