/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.MassSlicesFormula
import AnalysisBase.Sobolev.WeakTimeDerivativePrimitive

/-!
# Identification of the pairing with the slices of the function `m` (a.e. in time)

Record: `docs/proposals/GR-SLICES.md`. For an admissible pair `(m, w)` and a test `ξ`
Lipschitz on `Q̄_T`:

* `weak_time_equation`: the weak equation against the tests `ζ(s) ξ(s,x)` (`ζ ∈ C¹` with
  `ζ(T) = 0`) says that `F(s) = ∫_Ω m(s,x) ξ(s,x) dx` has the weak time derivative
  `B(s) = ∫_Ω (m ξ_s + w·∇ξ)(s,x) dx + ∫_{∂Ω} j ξ(s,·)` and initial value `∫ ξ(0)m₀`;
* `slice_identification`: by the one-dimensional lemma
  `AnalysisBase.Sobolev.ae_eq_primitive_of_weak` and `generalformula`, for almost every `t`,
  `∫_Ω m(t,x) ξ(t,x) dx = ⟨m(t), ξ(t,·)⟩` (`slicePairing`), and the slice `m(t,·)ξ(t,·)` is
  integrable.

The null set of times depends on `ξ`. This is what the paper uses in `lem81` (2244–2260).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {m0 : Point N → ℝ} {j : SpaceTime N → ℝ}
  {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}

/-! ### Fubini on the truncated cylinders -/

theorem integral_cyl_eq {t : ℝ} {f : SpaceTime N → ℝ} (hf : Integrable f (cylMeasure a b t)) :
    ∫ z, f z ∂(cylMeasure a b t) = ∫ s in Ioo 0 t, ∫ x, f (s, x) ∂(boxMeasure a b) := by
  rw [cylMeasure_eq_volume_prod] at hf ⊢
  exact integral_prod _ hf

theorem integrableOn_slice_cyl {t : ℝ} {f : SpaceTime N → ℝ}
    (hf : Integrable f (cylMeasure a b t)) :
    IntegrableOn (fun s => ∫ x, f (s, x) ∂(boxMeasure a b)) (Ioo 0 t) := by
  rw [cylMeasure_eq_volume_prod] at hf
  exact hf.integral_prod_left

theorem integral_lat_eq {t : ℝ} {f : SpaceTime N → ℝ} (hf : Integrable f (lateralMeasure a b t)) :
    ∫ z, f z ∂(lateralMeasure a b t) = ∫ s in Ioo 0 t, ∫ y, f (s, y) ∂(surfaceMeasure a b) := by
  unfold lateralMeasure at hf ⊢
  exact integral_prod _ hf

theorem integrableOn_slice_lat {t : ℝ} {f : SpaceTime N → ℝ}
    (hf : Integrable f (lateralMeasure a b t)) :
    IntegrableOn (fun s => ∫ y, f (s, y) ∂(surfaceMeasure a b)) (Ioo 0 t) := by
  unfold lateralMeasure at hf
  exact hf.integral_prod_left

theorem integrable_cyl_mul_cont {t : ℝ} (hm : Integrable m (cylMeasure a b t)) {f : SpaceTime N → ℝ}
    (hf : Continuous f) : Integrable (fun z => m z * f z) (cylMeasure a b t) := by
  obtain ⟨C, hC⟩ := (isCompact_closedCylinder a b t).exists_bound_of_continuousOn hf.continuousOn
  refine hm.mul_bdd (c := C) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a b t)] with z hz
  exact hC z (cylinder_subset_closedCylinder a b t hz)

/-- The product of two functions Lipschitz on a set, bounded there, is Lipschitz there. -/
theorem lipschitzOnWith_mul_exists {E : Type*} [PseudoMetricSpace E] {s : Set E} {f h : E → ℝ}
    {Kf Kh : ℝ≥0} (hf : LipschitzOnWith Kf f s) (hh : LipschitzOnWith Kh h s) {Cf Ch : ℝ}
    (hCf : ∀ x ∈ s, |f x| ≤ Cf) (hCh : ∀ x ∈ s, |h x| ≤ Ch) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x => f x * h x) s := by
  refine ⟨Cf.toNNReal * Kh + Ch.toNNReal * Kf, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have h1 := hf.dist_le_mul x hx y hy
  have h2 := hh.dist_le_mul x hx y hy
  have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (hCf x hx)
  have hCh0 : 0 ≤ Ch := (abs_nonneg _).trans (hCh x hx)
  rw [Real.dist_eq] at h1 h2 ⊢
  have e : f x * h x - f y * h y = f x * (h x - h y) + h y * (f x - f y) := by ring
  have hd : 0 ≤ dist x y := dist_nonneg
  push_cast
  rw [Real.coe_toNNReal _ hCf0, Real.coe_toNNReal _ hCh0, e]
  calc |f x * (h x - h y) + h y * (f x - f y)|
      ≤ |f x * (h x - h y)| + |h y * (f x - f y)| := abs_add_le _ _
    _ = |f x| * |h x - h y| + |h y| * |f x - f y| := by rw [abs_mul, abs_mul]
    _ ≤ Cf * (Kh * dist x y) + Ch * (Kf * dist x y) := by
        gcongr
        · exact hCf x hx
        · exact hCh y hy
    _ = (Cf * Kh + Ch * Kf) * dist x y := by ring

/-- A `C¹` function of time whose derivative has compact support is Lipschitz. -/
theorem lipschitz_of_compact_deriv {ζ : ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hc : HasCompactSupport (deriv ζ)) : ∃ L : ℝ≥0, LipschitzWith L ζ := by
  have hcont : Continuous (deriv ζ) := (contDiff_one_iff_deriv.1 hζ).2
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hc
  refine ⟨C.toNNReal, lipschitzWith_of_nnnorm_deriv_le
    ((contDiff_one_iff_deriv.1 hζ).1) fun x => ?_⟩
  have := hC x
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ ((norm_nonneg _).trans this)]
  exact this

/-! ### The weak equation for the product tests `ζ(s) g(s,x)` -/

/-- The `x`-integral of `m g`: `F(s) = ∫_Ω m(s,x) g(s,x) dx`. -/
def sliceMass (m g : SpaceTime N → ℝ) (a b : Point N) (s : ℝ) : ℝ :=
  ∫ x, m (s, x) * g (s, x) ∂(boxMeasure a b)

/-- The time derivative of `F`: `B(s) = ∫_Ω (m g_s + w·∇g)(s,x) dx + ∫_{∂Ω} j g (s,·) dσ`. -/
def sliceRate (m : SpaceTime N → ℝ) (w : SpaceTime N → Point N) (j g : SpaceTime N → ℝ)
    (a b : Point N) (s : ℝ) : ℝ :=
  (∫ x, (m (s, x) * lipDt g (s, x) + w (s, x) ⬝ lipDx g (s, x)) ∂(boxMeasure a b))
    + ∫ y, j (s, y) * g (s, y) ∂(surfaceMeasure a b)

theorem integrable_bulk {t : ℝ} (ht : t ≤ T) (hadm : IsAdmissible a b T m0 j m w)
    {g : SpaceTime N → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    Integrable (fun z => m z * lipDt g z + w z ⬝ lipDx g z) (cylMeasure a b t) :=
  (integrable_mul_lipDt hg (hadm.integrable_m.mono_measure (cylMeasure_mono a b ht))).add
    (integrable_dot_lipDx (fun i => (hadm.integrable_w i).mono_measure (cylMeasure_mono a b ht)) hg)

theorem weak_time_equation (hT : 0 < T) (hab : ∀ i, a i < b i)
    (hm0 : Integrable m0 (boxMeasure a b)) (hj : Integrable j (lateralMeasure a b T))
    (hadm : IsAdmissible a b T m0 j m w) {g : SpaceTime N → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport (deriv ζ))
    (hζT : ζ T = 0) :
    (∫ s in Ioo 0 T, (deriv ζ s * sliceMass m g a b s + ζ s * sliceRate m w j g a b s))
      + ζ 0 * ∫ x, g (0, x) * m0 x ∂(boxMeasure a b) = 0 := by
  obtain ⟨L, hL⟩ := lipschitz_of_compact_deriv hζ hζc
  have hζcont : Continuous ζ := hζ.continuous
  have hdcont : Continuous (deriv ζ) := (contDiff_one_iff_deriv.1 hζ).2
  obtain ⟨Cd, hCd⟩ := hdcont.bounded_above_of_compact_support hζc
  obtain ⟨Cζ, hCζ⟩ := (isCompact_closedCylinder a b T).exists_bound_of_continuousOn
    (hζcont.comp continuous_fst).continuousOn
  obtain ⟨Cg, hCg⟩ := (isCompact_closedCylinder a b T).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hLip : ∃ K' : ℝ≥0, LipschitzOnWith K' (fun z : SpaceTime N => ζ z.1 * g z)
      (closedCylinder a b T) := by
    have h1 : LipschitzWith (L * 1) (ζ ∘ Prod.fst) :=
      hL.comp (LipschitzWith.prod_fst : LipschitzWith 1 (Prod.fst : ℝ × Point N → ℝ))
    exact lipschitzOnWith_mul_exists (f := fun z : SpaceTime N => ζ z.1) (h := g)
      h1.lipschitzOnWith hg.lipschitzOnWith (Cf := Cζ) (Ch := Cg)
      (fun z hz => by simpa [Real.norm_eq_abs] using hCζ z hz)
      (fun z hz => by simpa [Real.norm_eq_abs] using hCg z hz)
  let ξ' : TestLip N a b T :=
    ⟨fun z => ζ z.1 * g z, hLip, fun x _ => by simp [hζT]⟩
  have e := hadm.equation ξ'
  have hmT : Integrable m (cylMeasure a b T) := hadm.integrable_m
  have hmg : Integrable (fun z => m z * g z) (cylMeasure a b T) :=
    integrable_cyl_mul_cont hmT hg.continuous
  have hbulk : Integrable (fun z => m z * lipDt g z + w z ⬝ lipDx g z) (cylMeasure a b T) :=
    integrable_bulk le_rfl hadm hg
  have hP1 : Integrable (fun z : SpaceTime N => deriv ζ z.1 * (m z * g z)) (cylMeasure a b T) :=
    hmg.bdd_mul (c := Cd) (hdcont.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => hCd z.1)
  have hP2 : Integrable (fun z : SpaceTime N => ζ z.1 * (m z * lipDt g z + w z ⬝ lipDx g z))
      (cylMeasure a b T) := by
    refine hbulk.bdd_mul (c := Cζ) (hζcont.comp continuous_fst).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    simpa [Real.norm_eq_abs] using hCζ z (cylinder_subset_closedCylinder a b T hz)
  have hlatI : Integrable (fun z => j z * (ζ z.1 * g z)) (lateralMeasure a b T) :=
    integrable_lateral_mul_cont (fun i => (hab i).le) hj
      ((hζcont.comp continuous_fst).mul hg.continuous)
  -- a.e. identity of the bulk integrand
  have hae : ∀ᵐ z ∂(cylMeasure a b T), (m z * ξ'.timeDeriv z + w z ⬝ ξ'.spaceGrad z) =
      deriv ζ z.1 * (m z * g z) + ζ z.1 * (m z * lipDt g z + w z ⬝ lipDx g z) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_differentiableAt_lip hg] with z hz
    have hζd : HasDerivAt ζ (deriv ζ z.1) z.1 :=
      (hζ.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hD := (hζd.hasFDerivAt.comp z hasFDerivAt_fst).mul hz.hasFDerivAt
    have hD' : HasFDerivAt (fun y : SpaceTime N => ζ y.1 * g y) _ z := hD
    have ht1 : ξ'.timeDeriv z = ζ z.1 * lipDt g z + g z * deriv ζ z.1 := by
      change fderiv ℝ (fun y : SpaceTime N => ζ y.1 * g y) z (1, 0) = _
      rw [hD'.fderiv]
      simp [lipDt]
    have hsg : ξ'.spaceGrad z = fun i => ζ z.1 * lipDx g z i := by
      funext i
      change fderiv ℝ (fun y : SpaceTime N => ζ y.1 * g y) z (0, Pi.single i 1) = _
      rw [hD'.fderiv]
      simp [lipDx]
    have hdot : (w z ⬝ fun i => ζ z.1 * lipDx g z i) = ζ z.1 * (w z ⬝ lipDx g z) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [ht1, hsg, hdot]
    ring
  have i1 : (∫ z, (m z * ξ'.timeDeriv z + w z ⬝ ξ'.spaceGrad z) ∂(cylMeasure a b T)) =
      (∫ s in Ioo 0 T, deriv ζ s * sliceMass m g a b s)
        + ∫ s in Ioo 0 T, ζ s * ∫ x, (m (s, x) * lipDt g (s, x) + w (s, x) ⬝ lipDx g (s, x))
          ∂(boxMeasure a b) := by
    rw [integral_congr_ae hae, integral_add hP1 hP2, integral_cyl_eq hP1, integral_cyl_eq hP2]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      change ∫ x, deriv ζ s * (m (s, x) * g (s, x)) ∂(boxMeasure a b) = _
      rw [integral_const_mul]; rfl
    · refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      change ∫ x, ζ s * (m (s, x) * lipDt g (s, x) + w (s, x) ⬝ lipDx g (s, x))
        ∂(boxMeasure a b) = _
      rw [integral_const_mul]
  have i2 : (∫ x, ξ'.toFun (0, x) * m0 x ∂(boxMeasure a b)) =
      ζ 0 * ∫ x, g (0, x) * m0 x ∂(boxMeasure a b) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ζ 0 * g (0, x) * m0 x = _
    ring
  have i3 : (∫ z, j z * ξ'.toFun z ∂(lateralMeasure a b T)) =
      ∫ s in Ioo 0 T, ζ s * ∫ y, j (s, y) * g (s, y) ∂(surfaceMeasure a b) := by
    change (∫ z, j z * (ζ z.1 * g z) ∂(lateralMeasure a b T)) = _
    rw [integral_lat_eq hlatI]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    change ∫ y, j (s, y) * (ζ s * g (s, y)) ∂(surfaceMeasure a b) = _
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [i1, i2, i3] at e
  -- integrability of the three slice functions on `(0,T)`
  have j1 : IntegrableOn (fun s => deriv ζ s * sliceMass m g a b s) (Ioo 0 T) := by
    refine (integrableOn_slice_cyl hP1).congr_fun (fun s _ => ?_) measurableSet_Ioo
    change ∫ x, deriv ζ s * (m (s, x) * g (s, x)) ∂(boxMeasure a b) = _
    rw [integral_const_mul]; rfl
  have j2 : IntegrableOn (fun s => ζ s * ∫ x, (m (s, x) * lipDt g (s, x) +
      w (s, x) ⬝ lipDx g (s, x)) ∂(boxMeasure a b)) (Ioo 0 T) := by
    refine (integrableOn_slice_cyl hP2).congr_fun (fun s _ => ?_) measurableSet_Ioo
    change ∫ x, ζ s * (m (s, x) * lipDt g (s, x) + w (s, x) ⬝ lipDx g (s, x))
      ∂(boxMeasure a b) = _
    rw [integral_const_mul]
  have j3 : IntegrableOn (fun s => ζ s * ∫ y, j (s, y) * g (s, y) ∂(surfaceMeasure a b))
      (Ioo 0 T) := by
    refine (integrableOn_slice_lat hlatI).congr_fun (fun s _ => ?_) measurableSet_Ioo
    change ∫ y, j (s, y) * (ζ s * g (s, y)) ∂(surfaceMeasure a b) = _
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hsum : (∫ s in Ioo 0 T, (deriv ζ s * sliceMass m g a b s + ζ s * sliceRate m w j g a b s))
      = (∫ s in Ioo 0 T, deriv ζ s * sliceMass m g a b s)
        + (∫ s in Ioo 0 T, ζ s * ∫ x, (m (s, x) * lipDt g (s, x) + w (s, x) ⬝ lipDx g (s, x))
          ∂(boxMeasure a b))
        + ∫ s in Ioo 0 T, ζ s * ∫ y, j (s, y) * g (s, y) ∂(surfaceMeasure a b) := by
    have hfun : (fun s => deriv ζ s * sliceMass m g a b s + ζ s * sliceRate m w j g a b s) =
        fun s => (deriv ζ s * sliceMass m g a b s + ζ s * ∫ x, (m (s, x) * lipDt g (s, x) +
          w (s, x) ⬝ lipDx g (s, x)) ∂(boxMeasure a b))
          + ζ s * ∫ y, j (s, y) * g (s, y) ∂(surfaceMeasure a b) := by
      funext s; simp only [sliceRate]; ring
    have h12 : IntegrableOn (fun s => deriv ζ s * sliceMass m g a b s + ζ s * ∫ x,
        (m (s, x) * lipDt g (s, x) + w (s, x) ⬝ lipDx g (s, x)) ∂(boxMeasure a b))
        (Ioo 0 T) := j1.add j2
    rw [hfun, integral_add h12 j3, integral_add j1 j2]
  rw [hsum]
  linarith

/-- **Identification of the pairing with the slices of `m`** (a.e. in time). For an admissible
pair and a test `ξ` Lipschitz on `Q̄_T`, for almost every `t ∈ (0,T)` the slice
`x ↦ m(t,x) ξ(t,x)` is integrable and
`∫_Ω m(t,x) ξ(t,x) dx = ⟨m(t), ξ(t,·)⟩`. The null set depends on `ξ`. -/
theorem slice_identification (hT : 0 < T) (hab : ∀ i, a i < b i)
    (hm0 : Integrable m0 (boxMeasure a b)) (hj : Integrable j (lateralMeasure a b T))
    (hadm : IsAdmissible a b T m0 j m w) {ξ : SpaceTime N → ℝ}
    (hξ : ∃ K : ℝ≥0, LipschitzOnWith K ξ (closedCylinder a b T)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => m (t, x) * ξ (t, x)) (boxMeasure a b) ∧
      (∫ x, m (t, x) * ξ (t, x) ∂(boxMeasure a b)) =
        slicePairing a b m0 j w t (fun x => ξ (t, x)) := by
  obtain ⟨K, hK⟩ := hξ
  obtain ⟨g, hg, hgeq⟩ := hK.extend_real
  have hmg : Integrable (fun z => m z * g z) (cylMeasure a b T) :=
    integrable_cyl_mul_cont hadm.integrable_m hg.continuous
  have hbulk : Integrable (fun z => m z * lipDt g z + w z ⬝ lipDx g z) (cylMeasure a b T) :=
    integrable_bulk le_rfl hadm hg
  have hlatg : Integrable (fun z => j z * g z) (lateralMeasure a b T) :=
    integrable_lateral_mul_cont (fun i => (hab i).le) hj hg.continuous
  have hF : IntegrableOn (sliceMass m g a b) (Ioo 0 T) := integrableOn_slice_cyl hmg
  have hB : IntegrableOn (sliceRate m w j g a b) (Ioo 0 T) :=
    (integrableOn_slice_cyl hbulk).add (integrableOn_slice_lat hlatg)
  have hprim := AnalysisBase.Sobolev.ae_eq_primitive_of_weak hT hF hB
    (F0 := ∫ x, g (0, x) * m0 x ∂(boxMeasure a b))
    (fun ζ hζ hc _ hζT => weak_time_equation hT hab hm0 hj hadm hg hζ hc hζT)
  have hprim' : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), sliceMass m g a b t =
      (∫ x, g (0, x) * m0 x ∂(boxMeasure a b)) + ∫ r in Ioo 0 t, sliceRate m w j g a b r :=
    (ae_restrict_iff' measurableSet_Ioo).2 (by
      filter_upwards [hprim] with t ht htm using ht htm)
  have hint : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Integrable (fun x => m (t, x) * g (t, x)) (boxMeasure a b) := by
    have := hmg
    rw [cylMeasure_eq_volume_prod] at this
    exact this.prod_right_ae
  filter_upwards [hint, hprim', ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht3
  have hae : ∀ᵐ x ∂(boxMeasure a b), m (t, x) * ξ (t, x) = m (t, x) * g (t, x) := by
    filter_upwards [ae_boxOpen a b] with x hx
    rw [hgeq (show (t, x) ∈ closedCylinder a b T from
      ⟨⟨ht3.1.le, ht3.2.le⟩, boxOpen_subset a b hx⟩)]
  refine ⟨ht1.congr (hae.mono fun x hx => hx.symm), ?_⟩
  rw [integral_congr_ae hae]
  have hform := generalformula_lip hT hab hm0 hj hadm hg ht3.1.le ht3.2.le
  have hbt := integrable_bulk ht3.2.le hadm hg (K := K)
  have hjt : Integrable j (lateralMeasure a b t) :=
    hj.mono_measure (lateralMeasure_mono a b ht3.2.le)
  have hlt : Integrable (fun z => j z * g z) (lateralMeasure a b t) :=
    integrable_lateral_mul_cont (fun i => (hab i).le) hjt hg.continuous
  have e1 := integral_cyl_eq hbt
  have e2 := integral_lat_eq hlt
  have e3 : (∫ r in Ioo 0 t, sliceRate m w j g a b r) =
      (∫ r in Ioo 0 t, ∫ x, (m (r, x) * lipDt g (r, x) + w (r, x) ⬝ lipDx g (r, x))
        ∂(boxMeasure a b)) + ∫ r in Ioo 0 t, ∫ y, j (r, y) * g (r, y) ∂(surfaceMeasure a b) :=
    integral_add (integrableOn_slice_cyl hbt) (integrableOn_slice_lat hlt)
  have e4 := slicePairing_congr (m0 := m0) (j := j) (w := w) (fun i => (hab i).le)
    (φ := fun x => ξ (t, x)) (ψ := fun x => g (t, x)) (fun x hx =>
      hgeq (show (t, x) ∈ closedCylinder a b T from ⟨⟨ht3.1.le, ht3.2.le⟩, hx⟩)) t
  rw [e4, ← hform]
  have : sliceMass m g a b t = ∫ x, m (t, x) * g (t, x) ∂(boxMeasure a b) := rfl
  rw [← this, ht2, e3, ← e1, ← e2]
  ring

end GomesRicciardiChallenge
end
