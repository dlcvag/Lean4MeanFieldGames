/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.Spec.Definitions
import Papers.AshrafyanGomes2026.RelaxedBasic
import Papers.AshrafyanGomes2026.RelaxedClosedness
import Papers.AshrafyanGomes2026.RecoveryProduct
import Papers.AshrafyanGomes2026.RecoveryAux

/-!
# Theorem 5.5: `W^{1,1}` calculus for the series `Σ φᵢ (ψ_{nᵢ} - ψ)`

Weak gradients of sums and of products with a test function, sums in `W^{1,1}_0`, passing weak
gradients to `L¹` limits, and the absolutely convergent locally finite series of the paper
(lines 1469–1492): if the terms `uᵢ` have `Σ ‖uᵢ‖_{L¹} < ∞` and are locally finite, then the sum
is in `L¹` and the partial sums converge to it in `L¹` with the tail bound.
-/

noncomputable section

namespace CrowdCollision

namespace Relaxed

open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

variable {Ω : Set (ℝ × ℝ)}

/-! ### Weak gradients -/

theorem hasWeakGrad_add {u v g₁ g₂ k₁ k₂ : ℝ × ℝ → ℝ} (hu : IntegrableOn u Ω)
    (hv : IntegrableOn v Ω) (hg₁ : IntegrableOn g₁ Ω) (hg₂ : IntegrableOn g₂ Ω)
    (hk₁ : IntegrableOn k₁ Ω) (hk₂ : IntegrableOn k₂ Ω)
    (hgu : HasWeakGrad Ω u g₁ g₂) (hgv : HasWeakGrad Ω v k₁ k₂) :
    HasWeakGrad Ω (fun p => u p + v p) (fun p => g₁ p + k₁ p) (fun p => g₂ p + k₂ p) := by
  intro χ hχ
  obtain ⟨a1, a2⟩ := hgu χ hχ
  obtain ⟨b1, b2⟩ := hgv χ hχ
  have tx := isTestFn_dx hχ
  have ty := isTestFn_dy hχ
  simp only [add_mul]
  constructor
  · rw [integral_add (tf_integrableOn_mul tx hu) (tf_integrableOn_mul tx hv),
      integral_add (tf_integrableOn_mul hχ hg₁) (tf_integrableOn_mul hχ hk₁), a1, b1]
    ring
  · rw [integral_add (tf_integrableOn_mul ty hu) (tf_integrableOn_mul ty hv),
      integral_add (tf_integrableOn_mul hχ hg₂) (tf_integrableOn_mul hχ hk₂), a2, b2]
    ring

theorem hasWeakGrad_zero : HasWeakGrad Ω (fun _ => 0) (fun _ => 0) (fun _ => 0) := fun χ _ => by
  simp

theorem integrableOn_finsum {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ i, IntegrableOn (f i) Ω volume)
    (N : ℕ) : IntegrableOn (fun p => ∑ i ∈ Finset.range N, f i p) Ω volume :=
  integrable_finset_sum (Finset.range N) fun i _ => hf i

theorem hasWeakGrad_finsum {u a₁ a₂ : ℕ → ℝ × ℝ → ℝ} (hu : ∀ i, IntegrableOn (u i) Ω)
    (h₁ : ∀ i, IntegrableOn (a₁ i) Ω) (h₂ : ∀ i, IntegrableOn (a₂ i) Ω)
    (hg : ∀ i, HasWeakGrad Ω (u i) (a₁ i) (a₂ i)) (N : ℕ) :
    HasWeakGrad Ω (fun p => ∑ i ∈ Finset.range N, u i p) (fun p => ∑ i ∈ Finset.range N, a₁ i p)
      (fun p => ∑ i ∈ Finset.range N, a₂ i p) := by
  induction N with
  | zero => simpa using (hasWeakGrad_zero (Ω := Ω))
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact hasWeakGrad_add (integrableOn_finsum hu N) (hu N) (integrableOn_finsum h₁ N)
      (integrableOn_finsum h₂ N) (h₁ N) (h₂ N) ih (hg N)

/-- The weak gradient of `φ q`. -/
theorem hasWeakGrad_mul_test {q q₁ q₂ φ : ℝ × ℝ → ℝ} (hq : IntegrableOn q Ω)
    (hq₁ : IntegrableOn q₁ Ω) (hq₂ : IntegrableOn q₂ Ω) (hg : HasWeakGrad Ω q q₁ q₂)
    (hφ : IsTestFn Ω φ) :
    HasWeakGrad Ω (fun p => φ p * q p) (fun p => dx φ p * q p + φ p * q₁ p)
      (fun p => dy φ p * q p + φ p * q₂ p) := by
  intro χ hχ
  have t := isTestFn_mul hφ hχ
  have dφ := tf_differentiable hφ
  have dχ := tf_differentiable hχ
  have hx : ∫ p in Ω, q p * (dx φ p * χ p + φ p * dx χ p) = -∫ p in Ω, q₁ p * (φ p * χ p) := by
    have := (hg _ t).1
    rwa [dx_mul dφ dχ] at this
  have hy : ∫ p in Ω, q p * (dy φ p * χ p + φ p * dy χ p) = -∫ p in Ω, q₂ p * (φ p * χ p) := by
    have := (hg _ t).2
    rwa [dy_mul dφ dχ] at this
  have s1 := isTestFn_mul (isTestFn_dx hφ) hχ
  have s2 := isTestFn_mul hφ (isTestFn_dx hχ)
  have r1 := isTestFn_mul (isTestFn_dy hφ) hχ
  have r2 := isTestFn_mul hφ (isTestFn_dy hχ)
  constructor
  · have e1 : ∫ p in Ω, q p * (dx φ p * χ p + φ p * dx χ p) =
        (∫ p in Ω, q p * (dx φ p * χ p)) + ∫ p in Ω, q p * (φ p * dx χ p) := by
      rw [← integral_add (tf_integrableOn_mul s1 hq) (tf_integrableOn_mul s2 hq)]
      exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
    have e2 : ∫ p in Ω, (dx φ p * q p + φ p * q₁ p) * χ p =
        (∫ p in Ω, q p * (dx φ p * χ p)) + ∫ p in Ω, q₁ p * (φ p * χ p) := by
      rw [← integral_add (tf_integrableOn_mul s1 hq) (tf_integrableOn_mul t hq₁)]
      exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
    have e3 : ∫ p in Ω, φ p * q p * dx χ p = ∫ p in Ω, q p * (φ p * dx χ p) :=
      integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
    rw [e3, e2]
    linarith
  · have e1 : ∫ p in Ω, q p * (dy φ p * χ p + φ p * dy χ p) =
        (∫ p in Ω, q p * (dy φ p * χ p)) + ∫ p in Ω, q p * (φ p * dy χ p) := by
      rw [← integral_add (tf_integrableOn_mul r1 hq) (tf_integrableOn_mul r2 hq)]
      exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
    have e2 : ∫ p in Ω, (dy φ p * q p + φ p * q₂ p) * χ p =
        (∫ p in Ω, q p * (dy φ p * χ p)) + ∫ p in Ω, q₂ p * (φ p * χ p) := by
      rw [← integral_add (tf_integrableOn_mul r1 hq) (tf_integrableOn_mul t hq₂)]
      exact integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
    have e3 : ∫ p in Ω, φ p * q p * dy χ p = ∫ p in Ω, q p * (φ p * dy χ p) :=
      integral_congr_ae (ae_of_all _ fun p => by simp only; ring)
    rw [e3, e2]
    linarith

/-- A weak gradient passes to `W^{1,1}` limits. -/
theorem hasWeakGrad_of_tendsto {u g₁ g₂ : ℝ × ℝ → ℝ} {us a₁ a₂ : ℕ → ℝ × ℝ → ℝ}
    (hu : IntegrableOn u Ω) (h₁ : IntegrableOn g₁ Ω) (h₂ : IntegrableOn g₂ Ω)
    (hus : ∀ n, IntegrableOn (us n) Ω) (ha₁ : ∀ n, IntegrableOn (a₁ n) Ω)
    (ha₂ : ∀ n, IntegrableOn (a₂ n) Ω) (hg : ∀ n, HasWeakGrad Ω (us n) (a₁ n) (a₂ n))
    (l₀ : Tendsto (fun n => ∫ p in Ω, |us n p - u p|) atTop (𝓝 0))
    (l₁ : Tendsto (fun n => ∫ p in Ω, |a₁ n p - g₁ p|) atTop (𝓝 0))
    (l₂ : Tendsto (fun n => ∫ p in Ω, |a₂ n p - g₂ p|) atTop (𝓝 0)) :
    HasWeakGrad Ω u g₁ g₂ := by
  intro χ hχ
  obtain ⟨C, hC⟩ := tf_bounded hχ
  obtain ⟨Cx, hCx⟩ := tf_bounded (isTestFn_dx hχ)
  obtain ⟨Cy, hCy⟩ := tf_bounded (isTestFn_dy hχ)
  constructor
  · have t1 := tendsto_integral_mul hu hus l₀
      (isTestFn_dx hχ).1.continuous.aestronglyMeasurable hCx
    have t2 := tendsto_integral_mul h₁ ha₁ l₁ hχ.1.continuous.aestronglyMeasurable hC
    have t3 : Tendsto (fun n => ∫ p in Ω, us n p * dx χ p) atTop
        (𝓝 (-∫ p in Ω, g₁ p * χ p)) := by
      simp_rw [(hg _ χ hχ).1]; exact t2.neg
    exact tendsto_nhds_unique t1 t3
  · have t1 := tendsto_integral_mul hu hus l₀
      (isTestFn_dy hχ).1.continuous.aestronglyMeasurable hCy
    have t2 := tendsto_integral_mul h₂ ha₂ l₂ hχ.1.continuous.aestronglyMeasurable hC
    have t3 : Tendsto (fun n => ∫ p in Ω, us n p * dy χ p) atTop
        (𝓝 (-∫ p in Ω, g₂ p * χ p)) := by
      simp_rw [(hg _ χ hχ).2]; exact t2.neg
    exact tendsto_nhds_unique t1 t3

/-! ### `W^{1,1}_0` under sums -/

theorem memW110_add {u v : ℝ × ℝ → ℝ} (hu : MemW110 Ω u) (hv : MemW110 Ω v) :
    MemW110 Ω (fun p => u p + v p) := by
  obtain ⟨hui, g₁, g₂, h₁, h₂, φ, hφ, hl⟩ := hu
  obtain ⟨hvi, k₁, k₂, k₁i, k₂i, χ, hχ, hl'⟩ := hv
  refine ⟨hui.add hvi, fun p => g₁ p + k₁ p, fun p => g₂ p + k₂ p, h₁.add k₁i,
    h₂.add k₂i, fun n p => φ n p + χ n p, fun n => isTestFn_add (hφ n) (hχ n), ?_⟩
  refine squeeze_zero (g := fun n => (∫ p in Ω, (|φ n p - u p| + |dx (φ n) p - g₁ p| +
      |dy (φ n) p - g₂ p|)) + ∫ p in Ω, (|χ n p - v p| + |dx (χ n) p - k₁ p| +
      |dy (χ n) p - k₂ p|)) (fun n => integral_nonneg fun p => by positivity) (fun n => ?_)
    (by simpa using hl.add hl')
  have mk : ∀ {a b c : ℝ × ℝ → ℝ} (ht : IsTestFn Ω a) (hi : IntegrableOn b Ω)
      (hi₁ : IntegrableOn c Ω) , IntegrableOn (fun p => |a p - b p|) Ω :=
    fun ht hi _ => ((tf_integrable ht).integrableOn.sub hi).abs
  have i1 : IntegrableOn (fun p => |φ n p - u p| + |dx (φ n) p - g₁ p| +
      |dy (φ n) p - g₂ p|) Ω :=
    ((mk (hφ n) hui h₁).add (mk (isTestFn_dx (hφ n)) h₁ h₁)).add (mk (isTestFn_dy (hφ n)) h₂ h₂)
  have i2 : IntegrableOn (fun p => |χ n p - v p| + |dx (χ n) p - k₁ p| +
      |dy (χ n) p - k₂ p|) Ω :=
    ((mk (hχ n) hvi k₁i).add (mk (isTestFn_dx (hχ n)) k₁i k₁i)).add
      (mk (isTestFn_dy (hχ n)) k₂i k₂i)
  rw [← integral_add i1 i2]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => by positivity) (i1.add i2)
    (ae_of_all _ fun p => ?_)
  have d1 := tf_differentiable (hφ n)
  have d2 := tf_differentiable (hχ n)
  show |φ n p + χ n p - (u p + v p)| + |dx (fun q => φ n q + χ n q) p - (g₁ p + k₁ p)| +
    |dy (fun q => φ n q + χ n q) p - (g₂ p + k₂ p)| ≤ _
  rw [congrFun (dx_add d1 d2) p, congrFun (dy_add d1 d2) p]
  have a1 := abs_add_le (φ n p - u p) (χ n p - v p)
  have a2 := abs_add_le (dx (φ n) p - g₁ p) (dx (χ n) p - k₁ p)
  have a3 := abs_add_le (dy (φ n) p - g₂ p) (dy (χ n) p - k₂ p)
  have e1 : φ n p + χ n p - (u p + v p) = (φ n p - u p) + (χ n p - v p) := by ring
  have e2 : dx (φ n) p + dx (χ n) p - (g₁ p + k₁ p) =
      (dx (φ n) p - g₁ p) + (dx (χ n) p - k₁ p) := by ring
  have e3 : dy (φ n) p + dy (χ n) p - (g₂ p + k₂ p) =
      (dy (φ n) p - g₂ p) + (dy (χ n) p - k₂ p) := by ring
  rw [e1, e2, e3]
  simp only [Pi.add_apply]
  linarith

theorem memW110_zero : MemW110 Ω (fun _ => (0 : ℝ)) :=
  ⟨integrableOn_zero, fun _ => 0, fun _ => 0, integrableOn_zero, integrableOn_zero,
    fun _ _ => 0, fun _ => isTestFn_zero, by
      simpa [dx, dy] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))⟩

theorem memW110_finsum {u : ℕ → ℝ × ℝ → ℝ} (hu : ∀ i, MemW110 Ω (u i)) (N : ℕ) :
    MemW110 Ω (fun p => ∑ i ∈ Finset.range N, u i p) := by
  induction N with
  | zero => simpa using (memW110_zero (Ω := Ω))
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact memW110_add ih (hu N)

end Relaxed

end CrowdCollision
