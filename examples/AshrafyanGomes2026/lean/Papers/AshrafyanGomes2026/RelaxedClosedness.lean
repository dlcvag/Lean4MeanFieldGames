/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedRiesz
import Papers.AshrafyanGomes2026.RelaxedRepresent
import Papers.AshrafyanGomes2026.RelaxedEnergy

/-!
# Lemma 5.1: limits of sequences with bounded energy

Lines 1177–1231 of `main_lipschitz_final.tex`. If `ψₙ ∈ ℬ`, `ψₙ → ψ` in `W^{1,1}(Ω)` and
`sup 𝒥[ψₙ] < ∞`, then `ψ ∈ ℬ`, `TD²ψₙ ⇀* TD²ψ` and `𝒥[ψ] ≤ liminf 𝒥[ψₙ]`.

The proof follows the paper, with two changes of route that the Lean setting suggests.

* The paper first extracts a weak-* convergent subsequence (Banach–Alaoglu) and identifies the
  limit with `TD²ψ`. Here the measure representing `TD²ψ` is produced directly by the Riesz
  theorem (`representsTD2_iff`) once the lower semicontinuity `|TD²ψ|(Ω) ≤ liminf |TD²ψₙ|(Ω)`
  is known, and that lower semicontinuity is proved first, from the pairing with a fixed test
  field, which is continuous for `L¹` convergence of `ψ`. No compactness is used.
* The weak-* convergence is proved for the whole sequence directly: it holds against test
  fields by `L¹` convergence, and against continuous fields with compact support in `Ω` by
  approximation with test fields and the uniform bound of the masses.

`W^{1,1}_0` is closed in `W^{1,1}` (the paper's one-line argument) by a diagonal sequence; it
needs the uniqueness of weak gradients.
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

variable {Ω : Set (ℝ × ℝ)}

/-! ### `L¹` consequences of `TendstoW11` -/

theorem tendstoW11_l1 {ψs : ℕ → ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} (h : TendstoW11 Ω ψs ψ) :
    IntegrableOn ψ Ω ∧ (∀ n, IntegrableOn (ψs n) Ω) ∧
      Tendsto (fun n => ∫ p in Ω, |ψs n p - ψ p|) atTop (𝓝 0) := by
  obtain ⟨g₁, g₂, h₁, h₂, ⟨hψ, hh₁, hh₂, -⟩, hn, hlim⟩ := h
  refine ⟨hψ, fun n => (hn n).1, ?_⟩
  refine squeeze_zero (fun n => integral_nonneg fun p => abs_nonneg _) (fun n => ?_) hlim
  have i1 : IntegrableOn (fun p => |ψs n p - ψ p|) Ω := ((hn n).1.sub hψ).abs
  have i2 : IntegrableOn (fun p => |g₁ n p - h₁ p|) Ω := ((hn n).2.1.sub hh₁).abs
  have i3 : IntegrableOn (fun p => |g₂ n p - h₂ p|) Ω := ((hn n).2.2.1.sub hh₂).abs
  refine integral_mono i1 ((i1.add i2).add i3) fun p => ?_
  have := abs_nonneg (g₁ n p - h₁ p)
  have := abs_nonneg (g₂ n p - h₂ p)
  simp only
  linarith

/-- The pairing with a fixed test field converges along an `L¹` convergent sequence. -/
theorem tendsto_TD2Pairing {ψs : ℕ → ℝ × ℝ → ℝ} {ψ Φ₁ Φ₂ : ℝ × ℝ → ℝ}
    (hψ : IntegrableOn ψ Ω) (hψs : ∀ n, IntegrableOn (ψs n) Ω)
    (hl : Tendsto (fun n => ∫ p in Ω, |ψs n p - ψ p|) atTop (𝓝 0))
    (h1 : IsTestFn Ω Φ₁) (h2 : IsTestFn Ω Φ₂) :
    Tendsto (fun n => TD2Pairing Ω (ψs n) Φ₁ Φ₂) atTop (𝓝 (TD2Pairing Ω ψ Φ₁ Φ₂)) := by
  obtain ⟨C, hC0, hC⟩ := abs_TD2Pairing_sub_le (Ω := Ω) h1 h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hl.const_mul C)
  rw [Real.norm_eq_abs]
  exact hC _ _ (hψs n) hψ

/-! ### Lower semicontinuity of `|TD²ψ|(Ω)` -/

theorem TD2Variation_le_liminf {ψs : ℕ → ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ}
    (hψ : IntegrableOn ψ Ω) (hψs : ∀ n, IntegrableOn (ψs n) Ω)
    (hl : Tendsto (fun n => ∫ p in Ω, |ψs n p - ψ p|) atTop (𝓝 0)) :
    TD2Variation Ω ψ ≤ liminf (fun n => TD2Variation Ω (ψs n)) atTop := by
  conv_lhs => rw [TD2Variation]
  refine iSup_le fun Φ₁ => iSup_le fun Φ₂ => iSup_le fun h1 => iSup_le fun h2 =>
    iSup_le fun hn => ?_
  have hT := ENNReal.tendsto_ofReal (tendsto_TD2Pairing hψ hψs hl h1 h2)
  calc ENNReal.ofReal (TD2Pairing Ω ψ Φ₁ Φ₂)
      = liminf (fun n => ENNReal.ofReal (TD2Pairing Ω (ψs n) Φ₁ Φ₂)) atTop := hT.liminf_eq.symm
    _ ≤ liminf (fun n => TD2Variation Ω (ψs n)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        exact le_iSup_of_le Φ₁ (le_iSup_of_le Φ₂ (le_iSup_of_le h1 (le_iSup_of_le h2
          (le_iSup_of_le hn le_rfl))))

/-! ### Weak gradients -/

/-- A function of `L¹(Ω)` orthogonal to `C_c^∞(Ω)` vanishes a.e. on `Ω`. -/
theorem ae_eq_zero_of_test' (hΩ : IsOpen Ω) {G : ℝ × ℝ → ℝ} (hG : IntegrableOn G Ω)
    (h : ∀ Φ, IsTestFn Ω Φ → ∫ p in Ω, G p * Φ p = 0) : ∀ᵐ p ∂volume.restrict Ω, G p = 0 := by
  have := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hG.locallyIntegrableOn
    (fun φ hs hc ht => ?_)
  · rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [this] with p hp hpΩ using hp hpΩ
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (ht h))]), ← h φ ⟨hs, hc, ht⟩]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [smul_eq_mul, mul_comm]

/-- Integration by parts of two test functions: `∫_Ω φ ∂_x χ = -∫_Ω ∂_xφ χ`, and the same in `y`. -/
theorem integral_ibp {φ χ : ℝ × ℝ → ℝ} (hφ : IsTestFn Ω φ) (hχ : IsTestFn Ω χ) (v : ℝ × ℝ) :
    ∫ p in Ω, φ p * fderiv ℝ χ p v = -∫ p in Ω, fderiv ℝ φ p v * χ p := by
  have cφ := hφ.1.continuous
  have cχ := hχ.1.continuous
  have cφ' : Continuous fun x => fderiv ℝ φ x v :=
    (contDiff_infty_iff_fderiv.mp hφ.1).2.continuous.clm_apply continuous_const
  have cχ' : Continuous fun x => fderiv ℝ χ x v :=
    (contDiff_infty_iff_fderiv.mp hχ.1).2.continuous.clm_apply continuous_const
  have h1 : Integrable (fun x => φ x * fderiv ℝ χ x v) :=
    (cφ.mul cχ').integrable_of_hasCompactSupport hφ.2.1.mul_right
  have h2 : Integrable (fun x => fderiv ℝ φ x v * χ x) :=
    (cφ'.mul cχ).integrable_of_hasCompactSupport
      (hχ.2.1.mul_left (f := fun x => fderiv ℝ φ x v))
  have h3 : Integrable (fun x => φ x * χ x) :=
    (cφ.mul cχ).integrable_of_hasCompactSupport hφ.2.1.mul_right
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hχ.2.2 h))])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
    (fun x _ => (hφ.1.differentiable (by simp)) x) (fun x _ => (hχ.1.differentiable (by simp)) x)

/-- `L¹` convergence of `fₙ → f` gives convergence of `∫_Ω fₙ χ` for a bounded measurable `χ`. -/
theorem tendsto_integral_mul {f : ℝ × ℝ → ℝ} {fs : ℕ → ℝ × ℝ → ℝ} {χ : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : IntegrableOn f Ω) (hfs : ∀ n, IntegrableOn (fs n) Ω)
    (hl : Tendsto (fun n => ∫ p in Ω, |fs n p - f p|) atTop (𝓝 0))
    (hχm : AEStronglyMeasurable χ (volume.restrict Ω)) (hχ : ∀ p, |χ p| ≤ C) :
    Tendsto (fun n => ∫ p in Ω, fs n p * χ p) atTop (𝓝 (∫ p in Ω, f p * χ p)) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hχ 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hl.const_mul C)
  have i1 := hfs n |>.mul_bdd hχm (ae_of_all _ fun p => by simpa using hχ p)
  have i2 := hf.mul_bdd hχm (ae_of_all _ fun p => by simpa using hχ p)
  rw [Real.norm_eq_abs, ← integral_sub i1 i2, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (i1.sub i2).abs
    (((hfs n).sub hf).abs.const_mul C) fun p => ?_)
  simp only
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hχ p) (abs_nonneg _)

theorem W110_components {u g₁ g₂ : ℝ × ℝ → ℝ} {φ : ℕ → ℝ × ℝ → ℝ}
    (hu : IntegrableOn u Ω) (h₁ : IntegrableOn g₁ Ω) (h₂ : IntegrableOn g₂ Ω)
    (hφ : ∀ n, IsTestFn Ω (φ n))
    (hl : Tendsto (fun n => ∫ p in Ω,
      (|φ n p - u p| + |dx (φ n) p - g₁ p| + |dy (φ n) p - g₂ p|)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p in Ω, |φ n p - u p|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p in Ω, |dx (φ n) p - g₁ p|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p in Ω, |dy (φ n) p - g₂ p|) atTop (𝓝 0) := by
  have i0 : ∀ n, IntegrableOn (fun p => |φ n p - u p|) Ω := fun n =>
    ((tf_integrable (hφ n)).integrableOn.sub hu).abs
  have i1 : ∀ n, IntegrableOn (fun p => |dx (φ n) p - g₁ p|) Ω := fun n =>
    ((tf_integrable (isTestFn_dx (hφ n))).integrableOn.sub h₁).abs
  have i2 : ∀ n, IntegrableOn (fun p => |dy (φ n) p - g₂ p|) Ω := fun n =>
    ((tf_integrable (isTestFn_dy (hφ n))).integrableOn.sub h₂).abs
  have hs : ∀ n, ∫ p in Ω, (|φ n p - u p| + |dx (φ n) p - g₁ p| + |dy (φ n) p - g₂ p|) =
      (∫ p in Ω, |φ n p - u p|) + (∫ p in Ω, |dx (φ n) p - g₁ p|) +
        ∫ p in Ω, |dy (φ n) p - g₂ p| := fun n => by
    have s01 : IntegrableOn (fun p => |φ n p - u p| + |dx (φ n) p - g₁ p|) Ω :=
      (i0 n).add (i1 n)
    rw [integral_add s01 (i2 n), integral_add (i0 n) (i1 n)]
  have n0 : ∀ n, 0 ≤ ∫ p in Ω, |φ n p - u p| := fun n => integral_nonneg fun p => abs_nonneg _
  have n1 : ∀ n, 0 ≤ ∫ p in Ω, |dx (φ n) p - g₁ p| := fun n =>
    integral_nonneg fun p => abs_nonneg _
  have n2 : ∀ n, 0 ≤ ∫ p in Ω, |dy (φ n) p - g₂ p| := fun n =>
    integral_nonneg fun p => abs_nonneg _
  refine ⟨squeeze_zero n0 (fun n => ?_) hl, squeeze_zero n1 (fun n => ?_) hl,
    squeeze_zero n2 (fun n => ?_) hl⟩ <;> rw [hs n] <;> linarith [n0 n, n1 n, n2 n]

/-- The gradient of a `W^{1,1}_0` function in the definition is a weak gradient. -/
theorem MemW110_weakGrad {u g₁ g₂ : ℝ × ℝ → ℝ} {φ : ℕ → ℝ × ℝ → ℝ}
    (hu : IntegrableOn u Ω) (h₁ : IntegrableOn g₁ Ω) (h₂ : IntegrableOn g₂ Ω)
    (hφ : ∀ n, IsTestFn Ω (φ n))
    (hl : Tendsto (fun n => ∫ p in Ω,
      (|φ n p - u p| + |dx (φ n) p - g₁ p| + |dy (φ n) p - g₂ p|)) atTop (𝓝 0)) :
    HasWeakGrad Ω u g₁ g₂ := by
  have i0 : ∀ n, IntegrableOn (φ n) Ω := fun n => (tf_integrable (hφ n)).integrableOn
  have i1 : ∀ n, IntegrableOn (dx (φ n)) Ω := fun n =>
    (tf_integrable (isTestFn_dx (hφ n))).integrableOn
  have i2 : ∀ n, IntegrableOn (dy (φ n)) Ω := fun n =>
    (tf_integrable (isTestFn_dy (hφ n))).integrableOn
  obtain ⟨hl0, hl1, hl2⟩ := W110_components hu h₁ h₂ hφ hl
  intro χ hχ
  obtain ⟨C, hC⟩ := tf_bounded hχ
  obtain ⟨Cx, hCx⟩ := tf_bounded (isTestFn_dx hχ)
  obtain ⟨Cy, hCy⟩ := tf_bounded (isTestFn_dy hχ)
  constructor
  · have t1 := tendsto_integral_mul hu i0 hl0
      (isTestFn_dx hχ).1.continuous.aestronglyMeasurable hCx
    have t2 := tendsto_integral_mul h₁ i1 hl1 hχ.1.continuous.aestronglyMeasurable hC
    have e : ∀ n, ∫ p in Ω, φ n p * dx χ p = -∫ p in Ω, dx (φ n) p * χ p := fun n =>
      integral_ibp (hφ n) hχ (1, 0)
    have t3 : Tendsto (fun n => ∫ p in Ω, φ n p * dx χ p) atTop
        (𝓝 (-∫ p in Ω, g₁ p * χ p)) := by
      simp_rw [e]; exact t2.neg
    exact tendsto_nhds_unique t1 t3
  · have t1 := tendsto_integral_mul hu i0 hl0
      (isTestFn_dy hχ).1.continuous.aestronglyMeasurable hCy
    have t2 := tendsto_integral_mul h₂ i2 hl2 hχ.1.continuous.aestronglyMeasurable hC
    have e : ∀ n, ∫ p in Ω, φ n p * dy χ p = -∫ p in Ω, dy (φ n) p * χ p := fun n =>
      integral_ibp (hφ n) hχ (0, 1)
    have t3 : Tendsto (fun n => ∫ p in Ω, φ n p * dy χ p) atTop
        (𝓝 (-∫ p in Ω, g₂ p * χ p)) := by
      simp_rw [e]; exact t2.neg
    exact tendsto_nhds_unique t1 t3

/-- Weak gradients are unique a.e. -/
theorem weakGrad_unique (hΩ : IsOpen Ω) {u g₁ g₂ k₁ k₂ : ℝ × ℝ → ℝ}
    (hg₁ : IntegrableOn g₁ Ω) (hg₂ : IntegrableOn g₂ Ω) (hk₁ : IntegrableOn k₁ Ω)
    (hk₂ : IntegrableOn k₂ Ω) (hg : HasWeakGrad Ω u g₁ g₂) (hk : HasWeakGrad Ω u k₁ k₂) :
    g₁ =ᵐ[volume.restrict Ω] k₁ ∧ g₂ =ᵐ[volume.restrict Ω] k₂ := by
  have key : ∀ (G K : ℝ × ℝ → ℝ), IntegrableOn G Ω → IntegrableOn K Ω →
      (∀ χ, IsTestFn Ω χ → ∫ p in Ω, G p * χ p = ∫ p in Ω, K p * χ p) →
      G =ᵐ[volume.restrict Ω] K := by
    intro G K hG hK h
    have := ae_eq_zero_of_test' hΩ (hG.sub hK) fun χ hχ => by
      simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub (tf_integrableOn_mul hχ hG) (tf_integrableOn_mul hχ hK), h χ hχ, sub_self]
    filter_upwards [this] with p hp
    exact sub_eq_zero.mp hp
  exact ⟨key _ _ hg₁ hk₁ fun χ hχ => by linarith [(hg χ hχ).1, (hk χ hχ).1],
    key _ _ hg₂ hk₂ fun χ hχ => by linarith [(hg χ hχ).2, (hk χ hχ).2]⟩

theorem hasWeakGrad_sub {u v g₁ g₂ k₁ k₂ : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω)
    (hv : IntegrableOn v Ω) (hg₁ : IntegrableOn g₁ Ω) (hg₂ : IntegrableOn g₂ Ω)
    (hk₁ : IntegrableOn k₁ Ω) (hk₂ : IntegrableOn k₂ Ω)
    (hgu : HasWeakGrad Ω u g₁ g₂) (hgv : HasWeakGrad Ω v k₁ k₂) :
    HasWeakGrad Ω (fun p => u p - v p) (fun p => g₁ p - k₁ p) (fun p => g₂ p - k₂ p) := by
  intro χ hχ
  obtain ⟨a1, a2⟩ := hgu χ hχ
  obtain ⟨b1, b2⟩ := hgv χ hχ
  have tx := isTestFn_dx hχ
  have ty := isTestFn_dy hχ
  simp only [sub_mul]
  constructor
  · rw [integral_sub (tf_integrableOn_mul tx hu) (tf_integrableOn_mul tx hv),
      integral_sub (tf_integrableOn_mul hχ hg₁) (tf_integrableOn_mul hχ hk₁), a1, b1]
    ring
  · rw [integral_sub (tf_integrableOn_mul ty hu) (tf_integrableOn_mul ty hv),
      integral_sub (tf_integrableOn_mul hχ hg₂) (tf_integrableOn_mul hχ hk₂), a2, b2]
    ring

/-! ### `W^{1,1}_0` is closed in `W^{1,1}` -/

theorem memW110_of_tendstoW11 (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ} {ψs : ℕ → ℝ × ℝ → ℝ}
    (hconv : TendstoW11 Ω ψs ψ) (hψs : ∀ n, MemW110 Ω (fun p => ψs n p - ψb p)) :
    MemW110 Ω (fun p => ψ p - ψb p) := by
  obtain ⟨g₁, g₂, h₁, h₂, ⟨hψ, hh₁, hh₂, -⟩, hn, hlim⟩ := hconv
  unfold MemW110 at hψs
  choose hu a₁ a₂ ha₁ ha₂ φ hφ hφl using hψs
  have wg : ∀ n, HasWeakGrad Ω (fun p => ψs n p - ψb p) (a₁ n) (a₂ n) := fun n =>
    MemW110_weakGrad (hu n) (ha₁ n) (ha₂ n) (hφ n) (hφl n)
  -- `a n - a 0 = g n - g 0` a.e.
  have hdiff : ∀ n, (fun p => a₁ n p - a₁ 0 p) =ᵐ[volume.restrict Ω] (fun p => g₁ n p - g₁ 0 p) ∧
      (fun p => a₂ n p - a₂ 0 p) =ᵐ[volume.restrict Ω] (fun p => g₂ n p - g₂ 0 p) := fun n => by
    have w1 := hasWeakGrad_sub (hu n) (hu 0) (ha₁ n) (ha₂ n) (ha₁ 0) (ha₂ 0) (wg n) (wg 0)
    have w2 := hasWeakGrad_sub (hn n).1 (hn 0).1 (hn n).2.1 (hn n).2.2.1 (hn 0).2.1
      (hn 0).2.2.1 (hn n).2.2.2 (hn 0).2.2.2
    have e : (fun p => (fun p => ψs n p - ψb p) p - (fun p => ψs 0 p - ψb p) p) =
        fun p => ψs n p - ψs 0 p := by funext p; ring
    rw [e] at w1
    exact weakGrad_unique hΩ ((ha₁ n).sub (ha₁ 0)) ((ha₂ n).sub (ha₂ 0))
      ((hn n).2.1.sub (hn 0).2.1) ((hn n).2.2.1.sub (hn 0).2.2.1) w1 w2
  -- the gradient of `ψb`
  set b₁ : ℝ × ℝ → ℝ := fun p => g₁ 0 p - a₁ 0 p with hb₁
  set b₂ : ℝ × ℝ → ℝ := fun p => g₂ 0 p - a₂ 0 p with hb₂
  have hb₁i : IntegrableOn b₁ Ω := (hn 0).2.1.sub (ha₁ 0)
  have hb₂i : IntegrableOn b₂ Ω := (hn 0).2.2.1.sub (ha₂ 0)
  have hae : ∀ n, (a₁ n =ᵐ[volume.restrict Ω] fun p => g₁ n p - b₁ p) ∧
      (a₂ n =ᵐ[volume.restrict Ω] fun p => g₂ n p - b₂ p) := fun n => by
    obtain ⟨d1, d2⟩ := hdiff n
    constructor
    · filter_upwards [d1] with p hp
      simp only [hb₁]; linarith
    · filter_upwards [d2] with p hp
      simp only [hb₂]; linarith
  -- a diagonal sequence of test functions
  have hk : ∀ n : ℕ, ∃ k, ∫ p in Ω, (|φ n k p - (ψs n p - ψb p)| + |dx (φ n k) p - a₁ n p| +
      |dy (φ n k) p - a₂ n p|) < 1 / ((n : ℝ) + 1) := fun n =>
    ((hφl n).eventually (Iio_mem_nhds (by positivity))).exists
  choose k hk using hk
  have hψbi : IntegrableOn (fun p => ψ p - ψb p) Ω := by
    have e : (fun p => ψ p - ψb p) = fun p => (ψ p - ψs 0 p) + (ψs 0 p - ψb p) := by
      funext p; ring
    rw [e]
    exact (hψ.sub (hn 0).1).add (hu 0)
  refine ⟨hψbi, fun p => h₁ p - b₁ p, fun p => h₂ p - b₂ p, hh₁.sub hb₁i, hh₂.sub hb₂i,
    fun n => φ n (k n), fun n => hφ n (k n), ?_⟩
  have hS : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + ∫ p in Ω,
      (|ψs n p - ψ p| + |g₁ n p - h₁ p| + |g₂ n p - h₂ p|)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add hlim
  refine squeeze_zero (fun n => integral_nonneg fun p => by positivity) (fun n => ?_) hS
  have t0 : IntegrableOn (φ n (k n)) Ω := (tf_integrable (hφ n (k n))).integrableOn
  have t1 : IntegrableOn (dx (φ n (k n))) Ω :=
    (tf_integrable (isTestFn_dx (hφ n (k n)))).integrableOn
  have t2 : IntegrableOn (dy (φ n (k n))) Ω :=
    (tf_integrable (isTestFn_dy (hφ n (k n)))).integrableOn
  have i0 : IntegrableOn (fun p => |φ n (k n) p - (ψs n p - ψb p)| + |dx (φ n (k n)) p - a₁ n p| +
      |dy (φ n (k n)) p - a₂ n p|) Ω :=
    ((t0.sub (hu n)).abs.add (t1.sub (ha₁ n)).abs).add (t2.sub (ha₂ n)).abs
  have i1 : IntegrableOn (fun p => |ψs n p - ψ p| + |g₁ n p - h₁ p| + |g₂ n p - h₂ p|) Ω :=
    (((hn n).1.sub hψ).abs.add ((hn n).2.1.sub hh₁).abs).add ((hn n).2.2.1.sub hh₂).abs
  have i2 : IntegrableOn (fun p => |φ n (k n) p - (ψ p - ψb p)| +
      |dx (φ n (k n)) p - (h₁ p - b₁ p)| + |dy (φ n (k n)) p - (h₂ p - b₂ p)|) Ω :=
    ((t0.sub hψbi).abs.add (t1.sub (hh₁.sub hb₁i)).abs).add (t2.sub (hh₂.sub hb₂i)).abs
  calc ∫ p in Ω, (|φ n (k n) p - (ψ p - ψb p)| + |dx (φ n (k n)) p - (h₁ p - b₁ p)| +
        |dy (φ n (k n)) p - (h₂ p - b₂ p)|)
      ≤ ∫ p in Ω, ((|φ n (k n) p - (ψs n p - ψb p)| + |dx (φ n (k n)) p - a₁ n p| +
          |dy (φ n (k n)) p - a₂ n p|) +
          (|ψs n p - ψ p| + |g₁ n p - h₁ p| + |g₂ n p - h₂ p|)) := by
        refine integral_mono_ae i2 (i0.add i1) ?_
        filter_upwards [(hae n).1, (hae n).2] with p e1 e2
        have c0 := abs_sub_le (φ n (k n) p) (ψs n p - ψb p) (ψ p - ψb p)
        have c1 := abs_sub_le (dx (φ n (k n)) p) (a₁ n p) (h₁ p - b₁ p)
        have c2 := abs_sub_le (dy (φ n (k n)) p) (a₂ n p) (h₂ p - b₂ p)
        have d1 : |a₁ n p - (h₁ p - b₁ p)| ≤ |g₁ n p - h₁ p| := by
          rw [e1]; apply le_of_eq; congr 1; ring
        have d2 : |a₂ n p - (h₂ p - b₂ p)| ≤ |g₂ n p - h₂ p| := by
          rw [e2]; apply le_of_eq; congr 1; ring
        have d0 : |ψs n p - ψb p - (ψ p - ψb p)| = |ψs n p - ψ p| := by
          congr 1; ring
        linarith
    _ = (∫ p in Ω, (|φ n (k n) p - (ψs n p - ψb p)| + |dx (φ n (k n)) p - a₁ n p| +
          |dy (φ n (k n)) p - a₂ n p|)) +
        ∫ p in Ω, (|ψs n p - ψ p| + |g₁ n p - h₁ p| + |g₂ n p - h₂ p|) := integral_add i0 i1
    _ ≤ _ := by
        have := hk n
        linarith

/-! ### Weak-* convergence -/

/-- A continuous field with compact support in `Ω` is a uniform limit of test fields. -/
theorem exists_test_approx (hΩ : IsOpen Ω) {Φ : ℝ × ℝ → ℝ} (hc : Continuous Φ)
    (hk : HasCompactSupport Φ) (hs : tsupport Φ ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ψ, IsTestFn Ω Ψ ∧ ∀ x, |Ψ x - Φ x| ≤ ε := by
  have huc : UniformContinuous Φ :=
    hc.uniformContinuous_of_tendsto_cocompact hk.is_zero_at_infty
  obtain ⟨g, hg, hgd⟩ := huc.exists_contDiff_dist_le hε
  obtain ⟨χ, hχ, hχc, hχs, hχb, hχ1⟩ := compact_cutoff hk.isCompact hΩ hs
  refine ⟨fun x => χ x * g x, ⟨hχ.mul hg, hχc.mul_right,
    (tsupport_mul_subset_left).trans hχs⟩, fun x => ?_⟩
  have hΦ : Φ x = χ x * Φ x := by
    by_cases hx : x ∈ tsupport Φ
    · rw [hχ1 x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx]; ring
  calc |χ x * g x - Φ x| = |χ x * (g x - Φ x)| := by rw [mul_sub, ← hΦ]
    _ ≤ |g x - Φ x| := by
        rw [abs_mul, abs_of_nonneg (hχb x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hχb x).2
    _ ≤ ε := le_of_lt (by simpa [Real.dist_eq] using hgd x)

theorem tendsto_of_approx {a : ℕ → ℝ} {b : ℝ}
    (h : ∀ ε > 0, ∃ (c : ℕ → ℝ) (c₀ : ℝ), Tendsto c atTop (𝓝 c₀) ∧ (∀ n, |a n - c n| ≤ ε) ∧
      |c₀ - b| ≤ ε) : Tendsto a atTop (𝓝 b) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨c, c₀, hc, h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  have e1 := h1 n
  have t1 := abs_sub_le (a n) (c n) b
  have t2 := abs_sub_le (c n) c₀ b
  linarith

theorem measurePairing_sub (μ : VectorMeasure (ℝ × ℝ) Plane) [IsFiniteMeasure μ.variation]
    {Φ₁ Φ₂ Ψ₁ Ψ₂ : ℝ × ℝ → ℝ} (c₁ : Continuous Φ₁) (k₁ : HasCompactSupport Φ₁)
    (c₂ : Continuous Φ₂) (k₂ : HasCompactSupport Φ₂) (d₁ : Continuous Ψ₁)
    (l₁ : HasCompactSupport Ψ₁) (d₂ : Continuous Ψ₂) (l₂ : HasCompactSupport Ψ₂) :
    measurePairing μ (fun x => Φ₁ x - Ψ₁ x) (fun x => Φ₂ x - Ψ₂ x) =
      measurePairing μ Φ₁ Φ₂ - measurePairing μ Ψ₁ Ψ₂ := by
  unfold measurePairing
  rw [VectorMeasure.integral_fun_sub (c₁.integrable_of_hasCompactSupport k₁)
      (d₁.integrable_of_hasCompactSupport l₁),
    VectorMeasure.integral_fun_sub (c₂.integrable_of_hasCompactSupport k₂)
      (d₂.integrable_of_hasCompactSupport l₂)]
  simp only [PiLp.sub_apply]
  ring

theorem abs_measurePairing_sub_le (μ : VectorMeasure (ℝ × ℝ) Plane)
    [IsFiniteMeasure μ.variation] {M δ : ℝ} (hδ : 0 ≤ δ) (hM : μ.variation univ ≤ ENNReal.ofReal M)
    (hM0 : 0 ≤ M) {Φ₁ Φ₂ Ψ₁ Ψ₂ : ℝ × ℝ → ℝ} (c₁ : Continuous Φ₁) (k₁ : HasCompactSupport Φ₁)
    (c₂ : Continuous Φ₂) (k₂ : HasCompactSupport Φ₂) (d₁ : Continuous Ψ₁)
    (l₁ : HasCompactSupport Ψ₁) (d₂ : Continuous Ψ₂) (l₂ : HasCompactSupport Ψ₂)
    (e₁ : ∀ x, |Ψ₁ x - Φ₁ x| ≤ δ) (e₂ : ∀ x, |Ψ₂ x - Φ₂ x| ≤ δ) :
    |measurePairing μ Φ₁ Φ₂ - measurePairing μ Ψ₁ Ψ₂| ≤ 2 * δ * M := by
  rw [← measurePairing_sub μ c₁ k₁ c₂ k₂ d₁ l₁ d₂ l₂]
  have hb := abs_measurePairing_le μ (c₁.sub d₁) (k₁.sub l₁) (c₂.sub d₂) (k₂.sub l₂)
    (C := 2 * δ) (fun x => by
      simp only [Pi.sub_apply]
      have a1 := e₁ x
      have a2 := e₂ x
      rw [abs_le] at a1 a2
      nlinarith [a1.1, a1.2, a2.1, a2.2, sq_nonneg δ]) (by positivity)
  refine hb.trans ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hM0 hM) (by positivity)

/-- Weak-* convergence of the measures representing `TD²ψₙ`, from `L¹` convergence of `ψₙ` and
a uniform bound of the masses. -/
theorem weakStar_of_l1 (hΩ : IsOpen Ω) {ψs : ℕ → ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ}
    (hψ : IntegrableOn ψ Ω) (hψs : ∀ n, IntegrableOn (ψs n) Ω)
    (hl : Tendsto (fun n => ∫ p in Ω, |ψs n p - ψ p|) atTop (𝓝 0))
    {μs : ℕ → VectorMeasure (ℝ × ℝ) Plane} {μ : VectorMeasure (ℝ × ℝ) Plane}
    (hμs : ∀ n, RepresentsTD2 Ω (ψs n) (μs n)) (hμ : RepresentsTD2 Ω ψ μ)
    {M : ℝ} (hM : 0 ≤ M) (hMs : ∀ n, (μs n).variation univ ≤ ENNReal.ofReal M)
    (hMμ : μ.variation univ ≤ ENNReal.ofReal M) :
    ∀ Φ₁ Φ₂ : ℝ × ℝ → ℝ, Continuous Φ₁ → Continuous Φ₂ → HasCompactSupport Φ₁ →
      HasCompactSupport Φ₂ → tsupport Φ₁ ⊆ Ω → tsupport Φ₂ ⊆ Ω →
        Tendsto (fun n => measurePairing (μs n) Φ₁ Φ₂) atTop (𝓝 (measurePairing μ Φ₁ Φ₂)) := by
  intro Φ₁ Φ₂ c₁ c₂ k₁ k₂ s₁ s₂
  haveI : IsFiniteMeasure μ.variation := ⟨hμ.1⟩
  have hfs : ∀ n, IsFiniteMeasure (μs n).variation := fun n => ⟨(hμs n).1⟩
  apply tendsto_of_approx
  intro ε hε
  set δ : ℝ := ε / (4 * M + 4) with hδ
  have hpos : 0 < 4 * M + 4 := by positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδε : 2 * δ * M ≤ ε := by
    have : δ * (4 * M + 4) = ε := by rw [hδ]; exact div_mul_cancel₀ _ hpos.ne'
    nlinarith [mul_nonneg hδ0.le hM]
  obtain ⟨Ψ₁, t₁, e₁⟩ := exists_test_approx hΩ c₁ k₁ s₁ hδ0
  obtain ⟨Ψ₂, t₂, e₂⟩ := exists_test_approx hΩ c₂ k₂ s₂ hδ0
  refine ⟨fun n => measurePairing (μs n) Ψ₁ Ψ₂, measurePairing μ Ψ₁ Ψ₂, ?_, fun n => ?_, ?_⟩
  · have := tendsto_TD2Pairing hψ hψs hl t₁ t₂
    have e : ∀ n, measurePairing (μs n) Ψ₁ Ψ₂ = TD2Pairing Ω (ψs n) Ψ₁ Ψ₂ := fun n =>
      ((hμs n).2.2 Ψ₁ Ψ₂ t₁ t₂).symm
    have e0 : measurePairing μ Ψ₁ Ψ₂ = TD2Pairing Ω ψ Ψ₁ Ψ₂ := (hμ.2.2 Ψ₁ Ψ₂ t₁ t₂).symm
    rw [show (fun n => measurePairing (μs n) Ψ₁ Ψ₂) = fun n => TD2Pairing Ω (ψs n) Ψ₁ Ψ₂ from
      funext e, e0]
    exact this
  · haveI := hfs n
    exact (abs_measurePairing_sub_le (μs n) hδ0.le (hMs n) hM c₁ k₁ c₂ k₂ t₁.1.continuous
      t₁.2.1 t₂.1.continuous t₂.2.1 e₁ e₂).trans hδε
  · rw [abs_sub_comm]
    exact (abs_measurePairing_sub_le μ hδ0.le hMμ hM c₁ k₁ c₂ k₂ t₁.1.continuous
      t₁.2.1 t₂.1.continuous t₂.2.1 e₁ e₂).trans hδε

end Relaxed

open Real Filter in
/-- **Lemma 5.1** (`lem:relaxed_dense_closedness`, line 1177). If `ψₙ ∈ ℬ`, `ψₙ → ψ` in
`W^{1,1}(Ω)` and `sup_n 𝒥[ψₙ] < ∞`, then `ψ ∈ ℬ`, `TD²ψₙ ⇀* TD²ψ` in `𝓜(Ω; ℝ²)` for the whole
sequence, and `𝒥[ψ] ≤ liminf 𝒥[ψₙ]`. -/
theorem relaxed_closedness {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    {ψs : ℕ → ℝ × ℝ → ℝ} (hψs : ∀ n, ψs n ∈ classB Ω ψb) (hconv : TendstoW11 Ω ψs ψ)
    (hbd : ∃ M : ENNReal, M < ⊤ ∧ ∀ n, energyB Ω (ψs n) ≤ M) :
    ψ ∈ classB Ω ψb ∧ TD2WeakStar Ω ψs ψ ∧
      energyB Ω ψ ≤ liminf (fun n => energyB Ω (ψs n)) atTop := by
  obtain ⟨M, hMtop, hM⟩ := hbd
  obtain ⟨hψint, hψsint, hl⟩ := Relaxed.tendstoW11_l1 hconv
  have hW : MemW11 Ω ψ := by
    obtain ⟨g₁, g₂, h₁, h₂, ⟨-, hh₁, hh₂, hw⟩, -⟩ := hconv
    exact ⟨hψint, h₁, h₂, hh₁, hh₂, hw⟩
  have hWs : ∀ n, MemW11 Ω (ψs n) := fun n => (hψs n).1
  -- the bound on the variations
  set c : ENNReal := ENNReal.ofReal π⁻¹ with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  set M' : ENNReal := ENNReal.ofReal π * M with hM'
  have hM'top : M' < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMtop
  have hcπ : ENNReal.ofReal π * c = 1 := by
    rw [hc, ← ENNReal.ofReal_mul Real.pi_pos.le, mul_inv_cancel₀ Real.pi_pos.ne',
      ENNReal.ofReal_one]
  have hvar : ∀ n, TD2Variation Ω (ψs n) ≤ M' := fun n => by
    calc TD2Variation Ω (ψs n) = ENNReal.ofReal π * (c * TD2Variation Ω (ψs n)) := by
          rw [← mul_assoc, hcπ, one_mul]
      _ ≤ M' := mul_le_mul' le_rfl (hM n)
  have hlsc := Relaxed.TD2Variation_le_liminf hψint hψsint hl
  have hψvar : TD2Variation Ω ψ ≤ M' :=
    hlsc.trans (liminf_le_of_frequently_le' (Eventually.of_forall hvar).frequently)
  have hψfin : TD2Variation Ω ψ < ⊤ := hψvar.trans_lt hM'top
  -- the class
  have hclass : ψ ∈ classB Ω ψb :=
    ⟨hW, hψfin, Relaxed.memW110_of_tendstoW11 hΩ hconv fun n => (hψs n).2.2⟩
  refine ⟨hclass, ?_, ?_⟩
  · -- weak-* convergence
    have hrepn : ∀ n, ∃ μ, RepresentsTD2 Ω (ψs n) μ := fun n =>
      ((representsTD2_iff hΩ (hWs n)).1.1 ((hvar n).trans_lt hM'top))
    choose μs hμs using hrepn
    obtain ⟨μ, hμ⟩ := (representsTD2_iff hΩ hW).1.1 hψfin
    refine ⟨μs, μ, hμs, hμ, ⟨M', hM'top, fun n => ?_⟩, ?_⟩
    · rw [(representsTD2_iff hΩ (hWs n)).2.1 _ (hμs n)]
      exact hvar n
    refine Relaxed.weakStar_of_l1 hΩ hψint hψsint hl hμs hμ (M := M'.toReal)
      ENNReal.toReal_nonneg (fun n => ?_) ?_
    · rw [ENNReal.ofReal_toReal hM'top.ne, (representsTD2_iff hΩ (hWs n)).2.1 _ (hμs n)]
      exact hvar n
    · rw [ENNReal.ofReal_toReal hM'top.ne, (representsTD2_iff hΩ hW).2.1 _ hμ]
      exact hψvar
  · -- the energy inequality
    calc energyB Ω ψ = c * TD2Variation Ω ψ := rfl
      _ ≤ c * liminf (fun n => TD2Variation Ω (ψs n)) atTop := mul_le_mul' le_rfl hlsc
      _ = liminf (fun n => c * TD2Variation Ω (ψs n)) atTop :=
          (ENNReal.liminf_const_mul_of_ne_top hctop).symm

end CrowdCollision
