/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.RelaxedClosedness
import Papers.AshrafyanGomes2026.Normalization
import Papers.AshrafyanGomes2026.Spec.Definitions

/-!
# The Poincaré inequality for `W^{1,1}_0`

On a bounded open set of the plane, `‖u‖_{L¹} ≤ K ‖∂ₓu‖_{L¹}` for `u ∈ W^{1,1}_0(Ω)`
(Proposition 4.4, line 1010, and Proposition 5.2, line 1274 of
`main_lipschitz_final.tex`: "Poincaré's inequality"). For `φ ∈ C_c^∞(Ω)` the inequality follows
from the fundamental theorem of calculus in the `x` direction on each horizontal line, with
`K = 2R` when `Ω ⊆ {|x| ≤ R}`; the closure defining `W^{1,1}_0` then carries it to every `u`,
and weak gradients are unique.
-/

noncomputable section

namespace CrowdCollision

namespace Coerc

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

variable {Ω : Set (ℝ × ℝ)}

theorem testFn_vanish {φ : ℝ × ℝ → ℝ} (hφ : IsTestFn Ω φ) {R : ℝ} (hR : ∀ p ∈ Ω, |p.1| ≤ R)
    {p : ℝ × ℝ} (hp : R < |p.1|) : φ p = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => absurd (hR p (hφ.2.2 h)) (not_le.2 hp))

/-- On a horizontal line, `∫ |φ(·, y)| ≤ 2R ∫ |∂ₓφ(·, y)|`. -/
theorem line_bound {φ : ℝ × ℝ → ℝ} (hφ : IsTestFn Ω φ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ p ∈ Ω, |p.1| ≤ R) (y : ℝ) :
    ∫ x, |φ (x, y)| ≤ 2 * R * ∫ t, |dx φ (t, y)| := by
  have hdφ : IsTestFn Ω (dx φ) := Relaxed.isTestFn_dx hφ
  set G := ∫ t, |dx φ (t, y)| with hG
  have hF : ∀ t, HasDerivAt (fun s => φ (s, y)) (dx φ (t, y)) t := by
    intro t
    have h1 : HasFDerivAt φ (fderiv ℝ φ (t, y)) (t, y) :=
      ((hφ.1.differentiable (by simp)) (t, y)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact h1.comp_hasDerivAt t h2
  have hFc : Continuous fun s => φ (s, y) := hφ.1.continuous.comp (by fun_prop)
  have hdc : Continuous fun s => dx φ (s, y) :=
    (Relaxed.contDiff_dx hφ.1).continuous.comp (by fun_prop)
  have hsupp : ∀ s, R < |s| → dx φ (s, y) = 0 := fun s hs => testFn_vanish hdφ hR (p := (s, y)) hs
  have hdint : Integrable fun s => |dx φ (s, y)| := by
    have : IntegrableOn (fun s => |dx φ (s, y)|) (Icc (-R) R) :=
      (hdc.abs).continuousOn.integrableOn_Icc
    refine (integrableOn_iff_integrable_of_support_subset ?_).mp this
    intro s hs
    by_contra hns
    simp only [mem_Icc, not_and_or, not_le] at hns
    have : R < |s| := by
      rcases hns with h | h
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs s)
      · exact lt_of_lt_of_le h (le_abs_self s)
    exact hs (by simp [hsupp s this])
  have hG0 : 0 ≤ G := integral_nonneg fun _ => abs_nonneg _
  have hptw : ∀ x ∈ Icc (-R) R, |φ (x, y)| ≤ G := by
    intro x hx
    have hz : φ (-R - 1, y) = 0 := testFn_vanish hφ hR (p := (-R - 1, y)) (by
      change R < |(-R - 1)|
      rw [abs_of_neg (by linarith)]; linarith)
    have hint : ∫ s in (-R - 1)..x, dx φ (s, y) = φ (x, y) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
        (hdc.intervalIntegrable _ _), hz, sub_zero]
    have hle : -R - 1 ≤ x := by linarith [hx.1]
    calc |φ (x, y)| = |∫ s in (-R - 1)..x, dx φ (s, y)| := by rw [hint]
      _ ≤ ∫ s in (-R - 1)..x, |dx φ (s, y)| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ G := by
          rw [intervalIntegral.integral_of_le hle]
          exact setIntegral_le_integral hdint (Eventually.of_forall fun _ => abs_nonneg _)
  have hzero : ∀ x ∉ Icc (-R) R, |φ (x, y)| = 0 := by
    intro x hx
    have : R < |x| := by
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with h | h
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
      · exact lt_of_lt_of_le h (le_abs_self x)
    rw [testFn_vanish hφ hR (p := (x, y)) this, abs_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hIcc : IntegrableOn (fun x => |φ (x, y)|) (Icc (-R) R) :=
    hFc.abs.continuousOn.integrableOn_Icc
  calc ∫ x in Icc (-R) R, |φ (x, y)| ≤ ∫ _ in Icc (-R) R, G := by
        refine setIntegral_mono_on hIcc (integrableOn_const (by simp)) measurableSet_Icc hptw
    _ = 2 * R * G := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
        simp only [smul_eq_mul]
        ring

/-- The Poincaré inequality for a test function: `∫_Ω |φ| ≤ 2R ∫_Ω |∂ₓφ|`. -/
theorem testFn_poincare {φ : ℝ × ℝ → ℝ} (hφ : IsTestFn Ω φ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ p ∈ Ω, |p.1| ≤ R) :
    ∫ p in Ω, |φ p| ≤ 2 * R * ∫ p in Ω, |dx φ p| := by
  have hdφ : IsTestFn Ω (dx φ) := Relaxed.isTestFn_dx hφ
  have h1 : ∫ p in Ω, |φ p| = ∫ p, |φ p| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hφ.2.2 h)), abs_zero]
  have h2 : ∫ p in Ω, |dx φ p| = ∫ p, |dx φ p| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hdφ.2.2 h)), abs_zero]
  rw [h1, h2]
  have i1 : Integrable fun p => |φ p| := (Relaxed.tf_integrable hφ).abs
  have i2 : Integrable fun p => |dx φ p| := (Relaxed.tf_integrable hdφ).abs
  rw [Measure.volume_eq_prod] at i1 i2 ⊢
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_const_mul]
  refine integral_mono i1.integral_prod_right (i2.integral_prod_right.const_mul _) fun y => ?_
  exact line_bound hφ hR0 hR y

/-- **Poincaré's inequality** for `W^{1,1}_0(Ω)` on a set contained in a strip `|x| ≤ R`: for a
weak gradient `(g₁, g₂)` of `u ∈ W^{1,1}_0(Ω)`, `‖u‖_{L¹} ≤ 2R ‖g₁‖_{L¹}`. -/
theorem poincare_W110 (hΩ : IsOpen Ω) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ p ∈ Ω, |p.1| ≤ R)
    {u g₁ g₂ : ℝ × ℝ → ℝ} (hu : MemW110 Ω u) (h₁ : IntegrableOn g₁ Ω)
    (h₂ : IntegrableOn g₂ Ω) (hg : HasWeakGrad Ω u g₁ g₂) :
    ∫ p in Ω, |u p| ≤ 2 * R * ∫ p in Ω, |g₁ p| := by
  obtain ⟨hui, k₁, k₂, hk₁, hk₂, φ, hφ, hl⟩ := hu
  have hkg : HasWeakGrad Ω u k₁ k₂ := Relaxed.MemW110_weakGrad hui hk₁ hk₂ hφ hl
  have hae := (Relaxed.weakGrad_unique hΩ hk₁ hk₂ h₁ h₂ hkg hg).1
  have hnorm : ∫ p in Ω, |k₁ p| = ∫ p in Ω, |g₁ p| := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [hp]
  obtain ⟨l0, l1, l2⟩ := Relaxed.W110_components hui hk₁ hk₂ hφ hl
  have hφi : ∀ n, IntegrableOn (φ n) Ω := fun n => (hφ n).integrableOn
  -- the bound along the sequence
  have hseq : ∀ n, ∫ p in Ω, |u p| ≤
      2 * R * (∫ p in Ω, |g₁ p|) +
        ((∫ p in Ω, |φ n p - u p|) + 2 * R * ∫ p in Ω, |dx (φ n) p - k₁ p|) := by
    intro n
    have a1 : ∫ p in Ω, |u p| ≤ (∫ p in Ω, |φ n p|) + ∫ p in Ω, |φ n p - u p| := by
      have hs : IntegrableOn (fun p => |φ n p - u p|) Ω := ((hφi n).sub hui).abs
      calc ∫ p in Ω, |u p| ≤ ∫ p in Ω, (|φ n p| + |φ n p - u p|) := by
            refine integral_mono hui.abs ((hφi n).abs.add hs) fun p => ?_
            calc |u p| = |φ n p - (φ n p - u p)| := by ring_nf
              _ ≤ |φ n p| + |φ n p - u p| := abs_sub _ _
        _ = _ := integral_add (hφi n).abs hs
    have a2 := testFn_poincare (hφ n) hR0 hR
    have hdφi : IntegrableOn (dx (φ n)) Ω := (Relaxed.isTestFn_dx (hφ n)).integrableOn
    have a3 : ∫ p in Ω, |dx (φ n) p| ≤
        (∫ p in Ω, |k₁ p|) + ∫ p in Ω, |dx (φ n) p - k₁ p| := by
      have hs : IntegrableOn (fun p => |dx (φ n) p - k₁ p|) Ω := (hdφi.sub hk₁).abs
      calc ∫ p in Ω, |dx (φ n) p| ≤ ∫ p in Ω, (|k₁ p| + |dx (φ n) p - k₁ p|) := by
            refine integral_mono hdφi.abs (hk₁.abs.add hs) fun p => ?_
            calc |dx (φ n) p| = |k₁ p + (dx (φ n) p - k₁ p)| := by ring_nf
              _ ≤ |k₁ p| + |dx (φ n) p - k₁ p| := abs_add_le _ _
        _ = _ := integral_add hk₁.abs hs
    rw [hnorm] at a3
    nlinarith
  have hlim : Tendsto (fun n => 2 * R * (∫ p in Ω, |g₁ p|) +
      ((∫ p in Ω, |φ n p - u p|) + 2 * R * ∫ p in Ω, |dx (φ n) p - k₁ p|)) atTop
      (𝓝 (2 * R * (∫ p in Ω, |g₁ p|) + (0 + 2 * R * 0))) :=
    tendsto_const_nhds.add (l0.add (l1.const_mul _))
  simp only [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hseq

end Coerc

end CrowdCollision
