/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BVDifferentiabilityVariation

/-!
# The endpoint `n = 1`, `1* = ∞` of Theorem 6.1

Evans–Gariepy, revised edition, Section 6.1.1, Theorem 6.1 (printed p. 258), in dimension one,
where `1* = n / (n - 1)` is read as `∞` and the average is an essential supremum. This is the
solution of the challenge
`Challenges/AnalysisBase/BoundedVariation/BVDifferentiabilityLine.lean`.

The printed last step uses the Poincaré inequality of Theorem 5.10(ii), whose proof needs `n ≥ 2`.
On the line it is replaced by the bound of the oscillation by the variation. If `η` and `χ` are
continuous probability densities supported in a ball `B`, the primitive of `η - χ` is a test field
bounded by one, so `∫ u η - ∫ u χ` is at most the variation of `u` in `B`. Letting `η` shrink to a
point `y`, and taking for `χ` a fixed mollifier of half the radius of `B`, bounds `|u y|` by the
variation of `u` in `B` plus `4` times the average of `|u|` over `B`, for almost every `y ∈ B`.

## Main results

* `exists_unitField_div_eq_sub`: the test field with divergence `η - χ`.
* `ae_enorm_le_variation_add_average`: the pointwise bound.
* `bv_ae_linfty_differentiable_dim_one`: the endpoint of Theorem 6.1.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

/-- The coordinate `E 1 → ℝ` preserves Lebesgue measure. -/
theorem measurePreserving_line : MeasurePreserving (fun y : E 1 => y 0) volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

theorem line_eq_smul (y : E 1) : (y 0) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : E 1) = y := by
  ext i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simp

theorem dist_line (x y : E 1) : dist y x = |y 0 - x 0| := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- Two continuous probability densities `η`, `χ` on the line, both supported in a closed ball
inside `B(x, r)`: their difference is the divergence of a test field bounded by one, the
difference of the distribution functions. -/
theorem exists_unitField_div_eq_sub {x : E 1} {ρ r : ℝ} (hρr : ρ < r) {η χ : E 1 → ℝ}
    (hη : Continuous η) (hχ : Continuous χ) (hη0 : ∀ y, 0 ≤ η y) (hχ0 : ∀ y, 0 ≤ χ y)
    (hηs : ∀ y, ρ < dist y x → η y = 0) (hχs : ∀ y, ρ < dist y x → χ y = 0)
    (hη1 : ∫ y, η y = 1) (hχ1 : ∫ y, χ y = 1) :
    ∃ φ : UnitField 1 (ball x r), ∀ y, div φ.val y = η y - χ y := by
  set e1 : E 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ) with he1
  let e : E 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  -- facts on one density
  have key : ∀ ζ : E 1 → ℝ, Continuous ζ → (∀ y, 0 ≤ ζ y) → (∀ y, ρ < dist y x → ζ y = 0) →
      (∫ y, ζ y = 1) → Continuous (fun t : ℝ => ζ (t • e1)) ∧
        Integrable (fun t : ℝ => ζ (t • e1)) ∧
        (∀ t : ℝ, ρ < |t - x 0| → ζ (t • e1) = 0) ∧ ∫ t : ℝ, ζ (t • e1) = 1 := by
    intro ζ hζ _ hζs hζ1
    have hc : Continuous (fun t : ℝ => ζ (t • e1)) := hζ.comp (by fun_prop)
    have hs : ∀ t : ℝ, ρ < |t - x 0| → ζ (t • e1) = 0 := fun t ht => by
      refine hζs _ ?_
      rw [dist_line]
      simpa [he1] using ht
    refine ⟨hc, ?_, hs, ?_⟩
    · refine hc.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (x 0) ρ) fun t ht => hs t ?_)
      simpa [Real.dist_eq] using ht
    · have h1 := integral_map (μ := (volume : Measure (E 1)))
        measurePreserving_line.measurable.aemeasurable
        (f := fun t : ℝ => ζ (t • e1)) hc.aestronglyMeasurable
      rw [measurePreserving_line.map_eq] at h1
      rw [h1, ← hζ1]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only [he1, line_eq_smul])
  obtain ⟨hac, hai, has, ha1⟩ := key η hη hη0 hηs hη1
  obtain ⟨hbc, hbi, hbs, hb1⟩ := key χ hχ hχ0 hχs hχ1
  set a : ℝ → ℝ := fun t => η (t • e1) with ha
  set b : ℝ → ℝ := fun t => χ (t • e1) with hb
  set Φ : ℝ → ℝ := fun s => (∫ t in Iic s, a t) - ∫ t in Iic s, b t with hΦ
  have hder : ∀ ζ : ℝ → ℝ, Continuous ζ → Integrable ζ → ∀ s,
      HasDerivAt (fun s => ∫ t in Iic s, ζ t) (ζ s) s := by
    intro ζ hζ hζi s
    have h1 : (fun s => ∫ t in Iic s, ζ t) =
        fun s => (∫ t in (0 : ℝ)..s, ζ t) + ∫ t in Iic (0 : ℝ), ζ t := by
      funext s
      rw [← intervalIntegral.integral_Iic_sub_Iic hζi.integrableOn hζi.integrableOn]
      ring
    rw [h1]
    exact ((hζ.integral_hasStrictDerivAt 0 s).hasDerivAt).add_const _
  have hΦd : ∀ s, HasDerivAt Φ (a s - b s) s := fun s =>
    (hder a hac hai s).sub (hder b hbc hbi s)
  have hΦ1 : ContDiff ℝ 1 Φ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s => (hΦd s).differentiableAt, ?_⟩
    rw [show deriv Φ = fun s => a s - b s from funext fun s => (hΦd s).deriv]
    exact hac.sub hbc
  -- distribution functions lie in `[0, 1]`
  have hcdf : ∀ ζ : ℝ → ℝ, (∀ t, 0 ≤ ζ t) → Integrable ζ → (∫ t, ζ t = 1) → ∀ s,
      0 ≤ ∫ t in Iic s, ζ t ∧ ∫ t in Iic s, ζ t ≤ 1 := fun ζ h0 hi h1 s =>
    ⟨integral_nonneg h0, h1 ▸ setIntegral_le_integral hi (Eventually.of_forall h0)⟩
  have hΦb : ∀ s, |Φ s| ≤ 1 := fun s => by
    have h1 := hcdf a (fun t => hη0 _) hai ha1 s
    have h2 := hcdf b (fun t => hχ0 _) hbi hb1 s
    rw [abs_le]
    constructor <;> simp only [hΦ] <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- `Φ` vanishes outside the interval of radius `ρ`
  have hout : ∀ ζ : ℝ → ℝ, (∀ t, ρ < |t - x 0| → ζ t = 0) → (∫ t, ζ t = 1) → ∀ s,
      (s < x 0 - ρ → ∫ t in Iic s, ζ t = 0) ∧ (x 0 + ρ < s → ∫ t in Iic s, ζ t = 1) := by
    intro ζ h0 h1 s
    refine ⟨fun hs => setIntegral_eq_zero_of_forall_eq_zero fun t ht => h0 t ?_, fun hs => ?_⟩
    · have : t ≤ s := ht
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    · rw [← h1]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => h0 t ?_
      have : s < t := not_le.1 ht
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have hΦ0 : ∀ s, ρ < |s - x 0| → Φ s = 0 := fun s hs => by
    rcases lt_abs.1 hs with h | h
    · simp only [hΦ]
      rw [(hout a has ha1 s).2 (by linarith), (hout b hbs hb1 s).2 (by linarith), sub_self]
    · simp only [hΦ]
      rw [(hout a has ha1 s).1 (by linarith), (hout b hbs hb1 s).1 (by linarith), sub_self]
  set ψ : E 1 → E 1 := fun y => Φ (y 0) • e1 with hψ
  have hψ0 : ∀ y, y ∉ closedBall x ρ → ψ y = 0 := fun y hy => by
    simp only [hψ]
    rw [hΦ0 (y 0) (by rw [← dist_line]; simpa using hy), zero_smul]
  have hψt : tsupport ψ ⊆ closedBall x ρ :=
    closure_minimal (fun y hy => by_contra fun h => hy (hψ0 y h)) isClosed_closedBall
  refine ⟨⟨ψ, (hΦ1.comp e.contDiff).smul contDiff_const,
    HasCompactSupport.intro (isCompact_closedBall x ρ) hψ0,
    hψt.trans (closedBall_subset_ball hρr), fun y => ?_⟩, fun y => ?_⟩
  · simp only [hψ, norm_smul, Real.norm_eq_abs]
    simpa [he1] using hΦb (y 0)
  · have hdx : HasFDerivAt (fun z : E 1 => Φ (z 0)) ((a (y 0) - b (y 0)) • e) y :=
      (hΦd (e y)).comp_hasFDerivAt y e.hasFDerivAt
    have h1 : (fun z : E 1 => ψ z 0) = fun z => Φ (z 0) := by
      funext z; simp [hψ, he1]
    unfold div coordDeriv
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [h1, hdx.fderiv]
    simp [e, ha, hb, he1, line_eq_smul]

/-- The difference of the means of `u` against two probability densities supported in a ball is at
most the variation of `u` in the ball. -/
theorem ofReal_integral_sub_le_variation {x : E 1} {ρ r : ℝ} (hρr : ρ < r) {η χ : E 1 → ℝ}
    (hη : Continuous η) (hχ : Continuous χ) (hη0 : ∀ y, 0 ≤ η y) (hχ0 : ∀ y, 0 ≤ χ y)
    (hηs : ∀ y, ρ < dist y x → η y = 0) (hχs : ∀ y, ρ < dist y x → χ y = 0)
    (hη1 : ∫ y, η y = 1) (hχ1 : ∫ y, χ y = 1) {u : E 1 → ℝ} (hu : LocallyIntegrable u volume) :
    ENNReal.ofReal ((∫ y, u y * η y) - ∫ y, u y * χ y) ≤ variation (ball x r) u := by
  obtain ⟨φ, hφ⟩ := exists_unitField_div_eq_sub hρr hη hχ hη0 hχ0 hηs hχs hη1 hχ1
  have hI : ∀ ζ : E 1 → ℝ, Continuous ζ → (∀ y, ρ < dist y x → ζ y = 0) →
      Integrable (fun y => u y * ζ y) volume := fun ζ hζ hζs => by
    have hcs : HasCompactSupport ζ :=
      HasCompactSupport.intro (isCompact_closedBall x ρ) fun y hy => hζs y (by simpa using hy)
    simpa [smul_eq_mul, mul_comm] using hu.integrable_smul_left_of_hasCompactSupport hζ hcs
  have h1 : ∫ y in ball x r, u y * div φ.val y = (∫ y, u y * η y) - ∫ y, u y * χ y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← integral_sub (hI η hη hηs) (hI χ hχ hχs)]
    · exact integral_congr_ae (Eventually.of_forall fun y => by simp only [hφ]; ring)
    · intro y hy
      have hy' : ρ < dist y x := hρr.trans_le (by simpa using hy)
      rw [hφ, hηs y hy', hχs y hy']; simp
  rw [← h1]
  exact le_iSup (fun φ : UnitField 1 (ball x r) =>
    ENNReal.ofReal (∫ y in ball x r, u y * div φ.val y)) φ

/-- **The oscillation bound on the line**: for almost every `y ∈ B(x, r)`, `|u y|` is at most the
variation of `u` in `B(x, r)` plus `4` times the average of `|u|` over `B(x, r)`. -/
theorem ae_enorm_le_variation_add_average {u : E 1 → ℝ} (hu : LocallyIntegrable u volume)
    (x : E 1) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ y : E 1, y ∈ ball x r → ‖u y‖ₑ ≤ variation (ball x r) u +
      4 / volume (ball x r) * ∫⁻ z in ball x r, ‖u z‖ₑ := by
  -- a mollifier centred at `c`
  have hmol : ∀ (c : E 1) {ε : ℝ}, 0 < ε →
      Continuous (fun z => molKer 1 ε (c - z)) ∧ (∀ z, 0 ≤ molKer 1 ε (c - z)) ∧
        (∀ z, ε ≤ dist z c → molKer 1 ε (c - z) = 0) ∧ ∫ z, molKer 1 ε (c - z) = 1 := by
    intro c ε hε
    refine ⟨(continuous_molKer ε).comp (by fun_prop), fun z => molKer_nonneg _ _,
      fun z hz => ?_, ?_⟩
    · exact molKer_eq_zero hε (by rwa [← dist_eq_norm, dist_comm])
    · rw [integral_sub_left_eq_self (fun z => molKer 1 ε z) volume c]
      exact integral_molKer ε
  filter_upwards [ae_tendsto_convolution hu] with y hy hyB
  have hyx : dist y x < r := hyB
  have hr2 : 0 < r / 2 := by linarith
  obtain ⟨hχc, hχ0, hχs, hχ1⟩ := hmol x hr2
  -- the fixed mean
  have hmean : ‖∫ z, u z * molKer 1 (r / 2) (x - z)‖ₑ ≤
      4 / volume (ball x r) * ∫⁻ z in ball x r, ‖u z‖ₑ := by
    have hV : volume (ball x r) = 2 * ballVol 1 (r / 2) := by
      rw [volume_ball_eq_closedBall x hr]
      have h2 := ballVol_double (d := 1) hr2.le
      rw [mul_div_cancel₀ r two_ne_zero, pow_one] at h2
      rw [← h2, ballVol, volume_closedBall_eq x hr.le, volume_closedBall_eq 0 hr.le]
    have hc : (2 : ℝ≥0∞) ^ 1 / ballVol 1 (r / 2) = 4 / volume (ball x r) := by
      rw [hV, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top, pow_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ (by
      rw [← hc]; exact ENNReal.div_ne_top (by norm_num) (ballVol_pos hr2).ne'),
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ ball x r
    · rw [indicator_of_mem hz, enorm_mul, mul_comm]
      refine mul_le_mul' ?_ le_rfl
      rw [Real.enorm_eq_ofReal (hχ0 z), ← hc]
      exact ofReal_molKer_le hr2 _
    · have : r ≤ dist z x := by simpa using hz
      rw [indicator_of_notMem hz, hχs z (by linarith)]; simp
  -- the bound along the mollification
  refine le_of_tendsto hy.enorm ?_
  set ρ : ℝ := max (r / 2) ((r + dist y x) / 2) with hρ
  have hρr : ρ < r := max_lt (by linarith) (by linarith)
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < (r - dist y x) / 2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (by linarith)
  filter_upwards [hsmall] with n hn
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨hηc, hη0, hηs, hη1⟩ := hmol y hε
  have hηs' : ∀ z, ρ < dist z x → molKer 1 (1 / ((n : ℝ) + 1)) (y - z) = 0 := fun z hz => by
    refine hηs z ?_
    have h1 := dist_triangle z y x
    have h2 : (r + dist y x) / 2 ≤ ρ := le_max_right _ _
    linarith
  have hχs' : ∀ z, ρ < dist z x → molKer 1 (r / 2) (x - z) = 0 := fun z hz =>
    hχs z ((le_max_left _ _).trans hz.le)
  have hconv : (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] molSeq 1 n) y =
      ∫ z, u z * molKer 1 (1 / ((n : ℝ) + 1)) (y - z) := by
    simp [convolution_def, molSeq]
  have h1 := ofReal_integral_sub_le_variation hρr hηc hχc hη0 hχ0 hηs' hχs' hη1 hχ1 hu
  have h2 := ofReal_integral_sub_le_variation hρr hχc hηc hχ0 hη0 hχs' hηs' hχ1 hη1 hu
  rw [hconv]
  set p := ∫ z, u z * molKer 1 (1 / ((n : ℝ) + 1)) (y - z)
  set q := ∫ z, u z * molKer 1 (r / 2) (x - z)
  have h3 : ‖p - q‖ₑ ≤ variation (ball x r) u := by
    rcases le_total 0 (p - q) with h | h
    · rwa [Real.enorm_eq_ofReal h]
    · rw [← enorm_neg, neg_sub, Real.enorm_eq_ofReal (by linarith)]
      exact h2
  calc ‖p‖ₑ = ‖(p - q) + q‖ₑ := by rw [sub_add_cancel]
    _ ≤ ‖p - q‖ₑ + ‖q‖ₑ := enorm_add_le _ _
    _ ≤ _ := add_le_add h3 hmean

/-- The endpoint `n = 1`, `1* = ∞` of **Theorem 6.1** (Evans–Gariepy, p. 258) for a `BVDecomp`. -/
theorem BVDecomp.ae_linfty_differentiable_line {f : E 1 → ℝ} {μ : Measure (E 1)}
    {σ g : E 1 → E 1} {N : Set (E 1)} (h : BVDecomp f μ σ g N) :
    ∀ᵐ x : E 1, Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ *
      eLpNorm (fun y => f y - f x - inner ℝ (g x) (y - x)) ⊤ (volume.restrict (ball x r)))
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [h.ae_isBVGoodPoint, ae_tendsto_convolution h.hfloc] with x hx hfx
  set c : ℝ≥0∞ := volume (ball (0 : E 1) 1) with hc
  have hct : c ≠ ⊤ := measure_ball_lt_top.ne
  set K : ℝ≥0∞ := 2 * c + 8 with hK
  have hKt : K ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hct, ENNReal.ofNat_ne_top⟩
  have hu : LocallyIntegrable (fun y => f y - f x - inner ℝ (g x) (y - x)) volume := by
    have h2 : LocallyIntegrable (fun y : E 1 => f x + inner ℝ (g x) (y - x)) volume :=
      (by fun_prop : Continuous fun y : E 1 => f x + inner ℝ (g x) (y - x)).locallyIntegrable
    convert h.hfloc.sub h2 using 1
    funext y; simp only [Pi.sub_apply]; ring
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hδ : 0 < ε / K := ENNReal.div_pos hε.ne' hKt
  set δ : ℝ≥0∞ := ε / K with hδdef
  have hKδ : K * δ ≤ ε := ENNReal.mul_div_le
  filter_upwards [h.eventually_lintegral_le hx hfx hδ, ENNReal.tendsto_nhds_zero.1 hx.gb δ hδ,
    ENNReal.tendsto_nhds_zero.1 hx.sc δ hδ, self_mem_nhdsWithin] with r hr c1 c2 hr0
  have hr0' : (0 : ℝ) < r := hr0
  set V := volume (ball x r) with hV
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hV0 : V ≠ 0 := (measure_ball_pos _ _ hr0').ne'
  have hVr : V = ENNReal.ofReal r * c := by
    rw [hV, Measure.addHaar_ball_of_pos volume x hr0', finrank_euclideanSpace_fin, pow_one]
  have hvc : volume (closedBall x r) = V := (volume_ball_eq_closedBall x hr0').symm
  rw [ENNReal.div_le_iff (volume_closedBall_pos' x hr0').ne' (volume_closedBall_ne_top x r),
    hvc] at c1 c2
  -- the variation
  have hvar : variation (ball x r) (fun y => f y - f x - inner ℝ (g x) (y - x)) ≤
      2 * δ * V := by
    refine (h.variation_le measurableSet_ball (f x) (g x) x).trans ?_
    calc (∫⁻ y in ball x r, ‖g y - g x‖ₑ) + μ (ball x r ∩ N) ≤ δ * V + δ * V :=
          add_le_add ((lintegral_mono_set ball_subset_closedBall).trans c1)
            ((measure_mono (inter_subset_inter_left _ ball_subset_closedBall)).trans c2)
      _ = 2 * δ * V := by ring
  -- the essential supremum
  have hsup : eLpNorm (fun y => f y - f x - inner ℝ (g x) (y - x)) ⊤ (volume.restrict (ball x r)) ≤
      2 * δ * V + 4 / V * (ENNReal.ofReal r * (2 * δ * V)) := by
    rw [eLpNorm_exponent_top hu.aestronglyMeasurable.restrict]
    refine eLpNormEssSup_le_of_ae_enorm_bound ?_
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [ae_enorm_le_variation_add_average hu x hr0'] with y hy hyB
    refine (hy hyB).trans ?_
    gcongr
  have hinv : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr0'.ne']; simp
  have hVV : 4 / V * V = 4 := ENNReal.div_mul_cancel hV0 hVt
  calc ENNReal.ofReal r⁻¹ * eLpNorm (fun y => f y - f x - inner ℝ (g x) (y - x)) ⊤
        (volume.restrict (ball x r))
      ≤ ENNReal.ofReal r⁻¹ * (2 * δ * V + 4 / V * (ENNReal.ofReal r * (2 * δ * V))) := by gcongr
    _ = ENNReal.ofReal r⁻¹ * (2 * δ * V + (4 / V * V) * (ENNReal.ofReal r * (2 * δ))) := by ring
    _ = (ENNReal.ofReal r⁻¹ * ENNReal.ofReal r) * (2 * δ * c + 4 * (2 * δ)) := by
        rw [hVV, hVr]; ring
    _ = K * δ := by rw [hinv, one_mul, hK]; ring
    _ ≤ ε := hKδ

/-- **Theorem 6.1** (Evans–Gariepy, Section 6.1.1, p. 258) at the endpoint `n = 1`, `1* = ∞`. For
`f ∈ BV_loc(ℝ)` with derivative measure `σ μ = ℒ¹ g + σ (μ restricted to N)` (see the module
docstring of the challenge), for almost every `x`,
`ess sup_{y ∈ B(x,r)} |f(y) - f(x) - g(x) · (y - x)| = o(r)` as `r → 0⁺`. -/
theorem bv_ae_linfty_differentiable_dim_one {f : E 1 → ℝ}
    (hf : ∀ V : Set (E 1), IsOpen V → IsCompact (closure V) → MemBV V f)
    {μ : Measure (E 1)} {σ g : E 1 → E 1} {N : Set (E 1)}
    (hμK : ∀ K : Set (E 1), IsCompact K → μ K < ⊤)
    (hσm : AEStronglyMeasurable σ μ) (hσ : ∀ᵐ x ∂μ, ‖σ x‖ = 1)
    (hrep : ∀ φ : E 1 → E 1, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, f x * div φ x) = -∫ x, inner ℝ (φ x) (σ x) ∂μ)
    (hN : MeasurableSet N) (hN0 : volume N = 0) (hac : μ.restrict Nᶜ ≪ volume)
    (hg : LocallyIntegrable g volume)
    (hdec : ∀ K : Set (E 1), IsCompact K → ∀ A : Set (E 1), MeasurableSet A → A ⊆ K →
      (∫ x in A ∩ Nᶜ, σ x ∂μ) = ∫ x in A, g x) :
    ∀ᵐ x : E 1, Tendsto (fun r : ℝ => ENNReal.ofReal r⁻¹ *
      eLpNorm (fun y => f y - f x - inner ℝ (g x) (y - x)) ⊤ (volume.restrict (ball x r)))
      (𝓝[>] 0) (𝓝 0) := by
  exact (BVDecomp.of_bvLoc hf hμK hσm hσ hrep hN hN0 hac hg hdec).ae_linfty_differentiable_line

end AnalysisBase.BoundedVariation
