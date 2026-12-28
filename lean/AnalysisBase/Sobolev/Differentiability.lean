/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.Boundary
import AnalysisBase.Interface.Sobolev.Morrey
import AnalysisBase.Sobolev.DifferentiabilityLebesgue

/-!
# Almost everywhere differentiability of `W^{1,p}` functions for `p > n`

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015), Section 6.2,
Theorem 6.5 (p. 265). Statements are in `docs/proposals/EG-FINE-PROPERTIES-1.md`.
-/

open MeasureTheory Metric Set Filter Topology TopologicalSpace Module
open scoped ENNReal NNReal InnerProductSpace

namespace AnalysisBase.Sobolev

noncomputable section

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Subtracting an affine function.** For a bounded open `B`, an element `u` of `W^{1,q}(B)`, a
point `x`, a vector `a` and a constant `c`, the function `y ↦ u y - c - ⟪a, y - x⟫` is again in
`W^{1,q}(B)`, with weak gradient `∇u - a`. -/
theorem exists_w1p_sub_affine {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {B : Opens (EuclideanSpace ℝ (Fin n))}
        (hB : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p volume B q) (x a : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ∃ v : W1p volume B q,
      (⇑(TauCeti.W1p.value v) =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))]
        fun y => TauCeti.W1p.value u y - c - ⟪a, y - x⟫_ℝ) ∧
      (⇑(TauCeti.W1p.gradient v) =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))]
        fun y => TauCeti.W1p.gradient u y - a) := by
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by simpa using hB.measure_lt_top⟩
  obtain ⟨l, hl1, hl2⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (p := q) hB (innerSL ℝ a)
  refine ⟨u - l + TauCeti.W1p.const (innerSL ℝ a x - c), ?_, ?_⟩
  · filter_upwards [TauCeti.W1p.value_add_const_ae (u - l) (innerSL ℝ a x - c),
      TauCeti.W1p.value_sub_ae u l, hl1] with y h1 h2 h3
    rw [h1, h2, Pi.sub_apply, h3]
    simp only [innerSL_apply_apply, inner_sub_right]
    ring
  · rw [TauCeti.W1p.gradient_add_const, TauCeti.W1p.gradient_sub]
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient l), hl2] with
        y h1 h2
    rw [h1, Pi.sub_apply, h2]
    have : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (innerSL ℝ a) = a :=
      (LinearIsometryEquiv.symm_apply_eq _).2 rfl
    simp [this]

/-- **The exponent bookkeeping in Morrey's estimate.** If `E ≤ (ε ((2r)^n V))^{1/q}` with
`ε` chosen from `c`, `C`, `V` and `q > n`, then `C E r^{1 - n/q} ≤ c r`. -/
theorem exists_eps_morrey_algebra {C V c q : ℝ} (hC : 0 < C) (hV : 0 < V) (hc : 0 < c)
    (hq : (n : ℝ) < q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → ∀ E : ℝ, 0 ≤ E →
      E ≤ (ε * ((2 * r) ^ n * V)) ^ (1 / q) → C * E * r ^ (1 - (n : ℝ) / q) ≤ c * r := by
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.cast_nonneg n) hq
  set K : ℝ := C * 2 ^ ((n : ℝ) / q) * V ^ (1 / q) with hK
  have hKpos : 0 < K := by positivity
  refine ⟨(c / K) ^ q, by positivity, fun r hr E hE hEle => ?_⟩
  have h1 : (((c / K) ^ q) * ((2 * r) ^ n * V)) ^ (1 / q) =
      (c / K) * (2 ^ ((n : ℝ) / q) * r ^ ((n : ℝ) / q)) * V ^ (1 / q) := by
    have e1 : ((2 * r) ^ n) ^ (1 / q) = 2 ^ ((n : ℝ) / q) * r ^ ((n : ℝ) / q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num)
        hr.le]
      congr 2 <;> field_simp
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
      hV.le, ← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one, e1]
    ring
  rw [h1] at hEle
  have h2 : (c / K) * (2 ^ ((n : ℝ) / q) * r ^ ((n : ℝ) / q)) * V ^ (1 / q) =
      (c / C) * r ^ ((n : ℝ) / q) := by
    rw [hK]; field_simp
  rw [h2] at hEle
  calc C * E * r ^ (1 - (n : ℝ) / q) ≤ C * ((c / C) * r ^ ((n : ℝ) / q)) * r ^ (1 - (n : ℝ) /
      q) := by
        gcongr
    _ = c * (r ^ ((n : ℝ) / q) * r ^ (1 - (n : ℝ) / q)) := by field_simp
    _ = c * r := by
        rw [← Real.rpow_add hr]; simp

/-- **The core of Theorem 6.5 (a Lebesgue point is a point of differentiability).** Let
`n < q ≤ p < ∞` or `q ≤ p = ∞` with `n < q < ∞`, and `u ∈ W^{1,p}(Ω)`, `p > n`. If `x ∈ Ω` is a
Lebesgue point of the weak gradient in `L^q`, then the precise representative of `u` is Fréchet
differentiable at `x` with derivative `⟪·, ∇u x⟫`. -/
theorem hasFDerivAt_preciseRepresentative_of_lebesgue {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hp : (n : ℝ≥0∞) < p)
    (hqn : (n : ℝ≥0∞) < q) (hqp : q ≤ p) (hqt : q ≠ ⊤) (u : W1p volume Ω p)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set 𝔼))
    (hleb : ∀ ε : ℝ, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∫⁻ y in closedBall x ρ,
          ‖TauCeti.W1p.gradient u y - TauCeti.W1p.gradient u x‖ₑ ^ q.toReal ≤
        ENNReal.ofReal ε * volume (closedBall x ρ)) :
    HasFDerivAt (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u))
      (innerSL ℝ (TauCeti.W1p.gradient u x)) x := by
  classical
  set wstar := TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u) with hw
  set a : 𝔼 := TauCeti.W1p.gradient u x with ha
  have hfin : (finrank ℝ 𝔼 : ℝ≥0∞) = n := by simp
  have hqr : (n : ℝ) < q.toReal := by
    have := (ENNReal.toReal_lt_toReal (by simp) hqt).2 hqn
    simpa using this
  have hq0 : q ≠ 0 := (lt_of_le_of_lt zero_le hqn).ne'
  obtain ⟨C, hCpos, hC⟩ := w1p_exists_dist_preciseRepresentative_le (E := 𝔼) (mu := volume)
    (p := q) (by rwa [hfin])
  set V1 : ℝ≥0∞ := volume (closedBall (0 : 𝔼) 1) with hV1
  have hV1fin : V1 ≠ ⊤ := measure_closedBall_lt_top.ne
  set V : ℝ := V1.toReal with hV
  have hVpos : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos volume _ one_pos).ne' hV1fin
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  let B : Opens 𝔼 := ⟨ball x R, isOpen_ball⟩
  have hBΩ : B ≤ Ω := hRsub
  have hBset : (B : Set 𝔼) = ball x R := rfl
  have hBbdd : Bornology.IsBounded (B : Set 𝔼) := by rw [hBset]; exact isBounded_ball
  have : IsFiniteMeasure (volume.restrict (B : Set 𝔼)) := ⟨by simpa using hBbdd.measure_lt_top⟩
  have hxB : x ∈ B := mem_ball_self hR
  -- the function `v`
  let uB : W1p volume B p := TauCeti.W1p.restrictL hBΩ u
  let uq : W1p volume B q := TauCeti.W1p.ofExponentLE hqp uB
  obtain ⟨v, hv1, hv2⟩ := exists_w1p_sub_affine hBbdd uq x a (wstar x)
  have hvalq : ⇑(TauCeti.W1p.value uq) =ᵐ[volume.restrict (B : Set 𝔼)] TauCeti.W1p.value u :=
    (TauCeti.W1p.value_ofExponentLE_ae hqp uB).trans
      (TauCeti.W1p.value_restrictL_ae hBΩ u)
  have hgradq : ⇑(TauCeti.W1p.gradient uq) =ᵐ[volume.restrict (B : Set 𝔼)]
      TauCeti.W1p.gradient u :=
    (TauCeti.W1p.gradient_ofExponentLE_ae hqp uB).trans
      (TauCeti.W1p.gradient_restrictL_ae hBΩ u)
  have hstar : ⇑(TauCeti.W1p.value u) =ᵐ[volume.restrict (B : Set 𝔼)] wstar :=
    ae_restrict_of_ae_restrict_of_subset hRsub (TauCeti.W1p.ae_eq_preciseRepresentative u)
  have hcont : ContinuousOn wstar Ω := w1p_continuousOn_preciseRepresentative
    (by rwa [hfin]) u
  have hvrep : ∀ z ∈ B, TauCeti.MeasureTheory.preciseRepresentative volume
      (TauCeti.W1p.value v) z = wstar z - wstar x - ⟪a, z - x⟫_ℝ := by
    intro z hz
    refine TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt
      (g := fun z => wstar z - wstar x - ⟪a, z - x⟫_ℝ)
      (V := (B : Set 𝔼)) (B.isOpen.mem_nhds hz) ?_ ?_ ?_
    · have := (TauCeti.W1p.hasWeakFDerivOn v).locallyIntegrableOn z hz
      simpa [nhdsWithin_eq_nhds.2 (B.isOpen.mem_nhds hz)] using this
    · filter_upwards [hv1, hvalq, hstar] with y h1 h2 h3
      rw [h1, h2, h3]
    · have := (hcont.continuousAt (Ω.isOpen.mem_nhds (hBΩ hz)))
      fun_prop
  have hexp : (((1 : ℝ≥0∞) - (n : ℝ≥0∞) / q).toNNReal : ℝ) = 1 - (n : ℝ) / q.toReal := by
    have h1 : (n : ℝ≥0∞) / q ≤ 1 := by
      rw [ENNReal.div_le_iff hq0 hqt]; simpa using hqn.le
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top,
      ENNReal.toReal_div]
    simp
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  obtain ⟨ε, hε, hεalg⟩ := exists_eps_morrey_algebra (n := n) hCpos hVpos hc hqr
  obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hleb ε hε)
  have hδ' : 0 < δ := hδ
  filter_upwards [ball_mem_nhds x (show 0 < min (R / 4) (δ / 2) by positivity)] with y hy
  by_cases hyx : y = x
  · subst hyx; simp
  have hr : 0 < dist x y := dist_pos.2 (Ne.symm hyx)
  have hr' : dist x y < min (R / 4) (δ / 2) := by rw [dist_comm]; exact mem_ball.1 hy
  have hrR : dist x y < R / 4 := lt_of_lt_of_le hr' (min_le_left _ _)
  have hrδ : dist x y < δ / 2 := lt_of_lt_of_le hr' (min_le_right _ _)
  have h2r : 2 * dist x y < R := by linarith
  have hρ : 2 * dist x y ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
  have hyB : y ∈ B := mem_ball.2 (by rw [dist_comm]; linarith)
  have hsubB : closedBall x (2 * dist x y) ⊆ (B : Set 𝔼) := fun z hz =>
    mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz) h2r)
  have hsubB' : ball x (2 * dist x y) ⊆ (B : Set 𝔼) :=
    (ball_subset_closedBall).trans hsubB
  have hM := hC v hsubB
  rw [hvrep x hxB, hvrep y hyB, hfin, hexp] at hM
  -- the bound on the `L^q` norm of the gradient of `v`
  have hmeas : AEStronglyMeasurable (⇑(TauCeti.W1p.gradient v))
      (volume.restrict (ball x (2 * dist x y))) :=
    (Lp.aestronglyMeasurable (TauCeti.W1p.gradient v)).mono_measure
      (Measure.restrict_mono_set _ hsubB')
  have hae : ∀ᵐ z ∂(volume.restrict (ball x (2 * dist x y))),
      TauCeti.W1p.gradient v z = TauCeti.W1p.gradient u z - a := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubB' hv2,
      ae_restrict_of_ae_restrict_of_subset hsubB' hgradq] with z h1 h2
    rw [h1, h2]
  have hlint : ∫⁻ z in ball x (2 * dist x y), ‖TauCeti.W1p.gradient v z‖ₑ ^ q.toReal ≤
      ENNReal.ofReal ε * (ENNReal.ofReal ((2 * dist x y) ^ n) * V1) := by
    calc ∫⁻ z in ball x (2 * dist x y), ‖TauCeti.W1p.gradient v z‖ₑ ^ q.toReal
        = ∫⁻ z in ball x (2 * dist x y), ‖TauCeti.W1p.gradient u z - a‖ₑ ^ q.toReal :=
          lintegral_congr_ae (by filter_upwards [hae] with z hz; rw [hz])
      _ ≤ ∫⁻ z in closedBall x (2 * dist x y), ‖TauCeti.W1p.gradient u z - a‖ₑ ^ q.toReal :=
          lintegral_mono_set ball_subset_closedBall
      _ ≤ ENNReal.ofReal ε * volume (closedBall x (2 * dist x y)) := hδsub hρ
      _ = _ := by
          rw [Measure.addHaar_closedBall' volume x (by positivity), finrank_euclideanSpace_fin]
  have hE0 : (eLpNorm (TauCeti.W1p.gradient v) q
      (volume.restrict (ball x (2 * dist x y)))).toReal ≤
      (ε * ((2 * dist x y) ^ n * V)) ^ (1 / q.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt hmeas]
    have h1 := ENNReal.rpow_le_rpow hlint (show 0 ≤ 1 / q.toReal by positivity)
    have h2 : ((ENNReal.ofReal ε * (ENNReal.ofReal ((2 * dist x y) ^ n) * V1)) ^
        (1 / q.toReal)).toReal = (ε * ((2 * dist x y) ^ n * V)) ^ (1 / q.toReal) := by
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal (by positivity)]
    rw [← h2]
    refine ENNReal.toReal_mono ?_ h1
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV1fin)
  have hfinal := hεalg (dist x y) hr _ ENNReal.toReal_nonneg hE0
  have hlhs : dist (wstar x - wstar x - ⟪a, x - x⟫_ℝ) (wstar y - wstar x - ⟪a, y - x⟫_ℝ) =
      ‖wstar y - wstar x - (innerSL ℝ a) (y - x)‖ := by
    simp only [Real.dist_eq, innerSL_apply_apply, sub_self, inner_zero_right,
      zero_sub, abs_neg, Real.norm_eq_abs]
  rw [hlhs] at hM
  calc ‖wstar y - wstar x - (innerSL ℝ a) (y - x)‖ ≤ c * dist x y := hM.trans hfinal
    _ = c * ‖y - x‖ := by rw [dist_eq_norm', ]

/-- For `n < p ≤ ∞` there is a finite exponent `q` with `n < q ≤ p`, `1 ≤ q`. -/
private theorem exists_finite_exponent {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : (n : ℝ≥0∞) < p) :
    ∃ q : ℝ≥0∞, 1 ≤ q ∧ q ≠ ⊤ ∧ (n : ℝ≥0∞) < q ∧ q ≤ p := by
  by_cases hpt : p = ⊤
  · refine ⟨(n : ℝ≥0∞) + 1, ?_, ?_, ?_, by simp [hpt]⟩
    · simp
    · simp
    · exact ENNReal.lt_add_right (by simp) one_ne_zero
  · exact ⟨p, hp1, hpt, hp, le_rfl⟩

/-- **Theorem 6.5 on an open set** (Evans–Gariepy, Section 6.2, p. 265). For `n < p ≤ ∞` and
`u ∈ W^{1,p}(Ω)`, the precise representative of `u` (its continuous version) is Fréchet
differentiable at almost every point `x` of `Ω`, with derivative `⟪·, ∇u x⟫` given by the weak
gradient. -/
theorem w1p_ae_hasFDerivAt_preciseRepresentative {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hp : (n : ℝ≥0∞) < p) (u : W1p volume Ω p) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      HasFDerivAt (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u))
        (innerSL ℝ (TauCeti.W1p.gradient u x)) x := by
  obtain ⟨q, hq1, hqt, hqn, hqp⟩ := exists_finite_exponent (Fact.out : 1 ≤ p) hp
  have : Fact (1 ≤ q) := ⟨hq1⟩
  have hqr1 : 1 ≤ q.toReal := by
    have := (ENNReal.toReal_le_toReal (by simp) hqt).2 hq1
    simpa using this
  set Gc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (TauCeti.W1p.gradient u) with hGc
  have hGp : MemLp Gc p volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 (Lp.memLp _)
  have hF : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      MemLp Gc (ENNReal.ofReal q.toReal) (volume.restrict K) := by
    intro K hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    rw [ENNReal.ofReal_toReal hqt]
    exact (hGp.mono_measure Measure.restrict_le_self).mono_exponent hqp
  have hL := ae_eventually_lintegral_enorm_sub_le hqr1 hF
  refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
  filter_upwards [hL] with x hx hxΩ
  refine hasFDerivAt_preciseRepresentative_of_lebesgue hp hqn hqp hqt u hxΩ fun ε hε => ?_
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 Ω.isOpen x hxΩ
  filter_upwards [hx ε hε, Ioo_mem_nhdsGT hR] with ρ h1 h2
  have hsub : closedBall x ρ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun z hz =>
    hRsub (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz) h2.2))
  have hGcx : Gc x = TauCeti.W1p.gradient u x := Set.indicator_of_mem hxΩ _
  refine le_of_eq_of_le ?_ h1
  refine setLIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
  rw [hGcx, hGc, Set.indicator_of_mem (hsub hz)]

/-- A property that holds almost everywhere on each member of an open cover holds almost
everywhere. -/
theorem ae_of_forall_restrict_of_mem {P : 𝔼 → Prop} (U : 𝔼 → Opens 𝔼)
    (hxU : ∀ x, x ∈ U x) (h : ∀ x, ∀ᵐ y ∂(volume.restrict (U x : Set 𝔼)), P y) :
    ∀ᵐ y, P y := by
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x => (U x : Set 𝔼)) fun x => (U x).isOpen.mem_nhds (hxU x)
  have h2 : ∀ᵐ y ∂volume.restrict (⋃ x ∈ s, (U x : Set 𝔼)), P y :=
    (ae_restrict_biUnion_iff _ hs _).2 fun x _ => h x
  rwa [hcov, Measure.restrict_univ] at h2

/-- **Theorem 6.5** (Evans–Gariepy, Section 6.2, p. 265). Let `f` be locally in `W^{1,p}(ℝⁿ)`,
`n < p ≤ ∞`, with weak gradient `g`: every point has an open neighbourhood `U` and an element `w`
of `W^{1,p}(U)` whose value is `f` and whose gradient is `g` almost everywhere on `U`. Then `f` has
a continuous version `f'` which is Fréchet differentiable almost everywhere, with derivative
`⟪·, g x⟫` at almost every `x`. -/
theorem exists_continuous_ae_eq_hasFDerivAt_of_locally_w1p {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (n : ℝ≥0∞) < p) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hloc : ∀ x, ∃ U : Opens (EuclideanSpace ℝ (Fin n)), x ∈ U ∧ ∃ w : W1p volume U p,
      ⇑(TauCeti.W1p.value w) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] f ∧
        ⇑(TauCeti.W1p.gradient w) =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))] g) :
    ∃ f' : EuclideanSpace ℝ (Fin n) → ℝ, Continuous f' ∧ f' =ᵐ[volume] f ∧
      ∀ᵐ x, HasFDerivAt f' (innerSL ℝ (g x)) x := by
  choose U hxU w hw using hloc
  refine ⟨TauCeti.MeasureTheory.preciseRepresentative volume f, ?_, ?_, ?_⟩
  · -- the version `f'` is the precise representative, which equals `w x`'s on `U x`
    have heq : ∀ x, ∀ z ∈ (U x : Set (EuclideanSpace ℝ (Fin n))),
        TauCeti.MeasureTheory.preciseRepresentative volume f z =
        TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value (w x)) z :=
      fun x z hz => TauCeti.MeasureTheory.preciseRepresentative_congr_ae_nhds
        ((U x).isOpen.mem_nhds hz) (hw x).1.symm
    refine continuous_iff_continuousAt.2 fun z => ?_
    have hc := (w1p_continuousOn_preciseRepresentative (E := EuclideanSpace ℝ (Fin n))
      (mu := volume) (by simpa using hp) (w z)).continuousAt ((U z).isOpen.mem_nhds (hxU z))
    refine hc.congr ?_
    filter_upwards [(U z).isOpen.mem_nhds (hxU z)] with y hy using (heq z y hy).symm
  · refine ae_of_forall_restrict_of_mem U hxU fun x => ?_
    filter_upwards [(hw x).1, self_mem_ae_restrict (U x).isOpen.measurableSet,
      TauCeti.W1p.ae_eq_preciseRepresentative (w x)] with z h1 h2 h3
    rw [TauCeti.MeasureTheory.preciseRepresentative_congr_ae_nhds
        ((U x).isOpen.mem_nhds h2) (hw x).1.symm, ← h3, h1]
  · refine ae_of_forall_restrict_of_mem U hxU fun x => ?_
    filter_upwards [w1p_ae_hasFDerivAt_preciseRepresentative hp (w x), (hw x).2,
      self_mem_ae_restrict (U x).isOpen.measurableSet] with z h1 h2 h3
    rw [← h2]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(U x).isOpen.mem_nhds h3] with y hy
    exact TauCeti.MeasureTheory.preciseRepresentative_congr_ae_nhds
      ((U x).isOpen.mem_nhds hy) (hw x).1.symm

end

end AnalysisBase.Sobolev
