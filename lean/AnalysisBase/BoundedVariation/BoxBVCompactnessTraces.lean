/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVCompactness
import AnalysisBase.BoundedVariation.BoxBVPullbackTest

/-!
# Compactness on the box: the endpoint defect

Let `uₖ` be `HasBoxBV` with total variation of the time measures bounded, converging in `L¹(Q_T)`
to a function `v` which itself has the box structure (`HasBoxBV a b T v hg τv v0 vEnd vLat`). By
`exists_subseq_boxMeasure_limit` a subsequence of the time measures converges weakly-star on the
closed cylinder to a measure `σ`. Both `uₖ` and `v` satisfy the time Green identity for every `C¹`
test, with *different* terms at the two time faces, and the identities pass to the limit:

* `boxBV_green_limit`: for every `C¹` test `ρ`,
  `∫ uEnd_k ρ(T) - ∫ u0_k ρ(0) → (∫ vEnd ρ(T) - ∫ v0 ρ(0)) + (∫ ρ dσ - ∫ ρ dτv)`.
* `boxBV_endpoint_defect`: with `ρ = (t/T) f(y)` and `ρ = (1 - t/T) f(y)`: for every `C¹` function
  `f` of the space variable, `∫ uEnd_k f → ∫ vEnd f + ∫ (t/T) f d(σ - τv)` and
  `∫ u0_k f → ∫ v0 f - ∫ (1 - t/T) f d(σ - τv)`.

The measure `D = σ - τv` annihilates every `C¹` test vanishing at the two time faces
(`boxBV_time_limit` and `HasBoxBV.time_weak`), so it is carried by the time faces and the lateral
boundary. It does not say that `σ` does not charge the terminal face: **the weak limit of the
terminal traces is `vEnd` plus the mass of `σ - τv` on the terminal face**, and the two agree
exactly when this mass vanishes. Compactness alone does not give that (`gap:terminal-trace`).

The hypothesis `HasBoxBV` of the limit `v` is **not derived here**: it needs the limit to be shown
to be `HasBoxBV` (see `GR-BV-3`, "Compactness").
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}
  {u : ℕ → ℝ × (Fin N → ℝ) → ℝ} {g : ℕ → ℝ × (Fin N → ℝ) → Fin N → ℝ}
  {τ : ℕ → SignedMeasure (ℝ × (Fin N → ℝ))} {u0 uEnd : ℕ → (Fin N → ℝ) → ℝ}
  {uLat : ℕ → ℝ × (Fin N → ℝ) → ℝ} {v : ℝ × (Fin N → ℝ) → ℝ}
  {hg : ℝ × (Fin N → ℝ) → Fin N → ℝ} {τv : SignedMeasure (ℝ × (Fin N → ℝ))}
  {v0 vEnd : (Fin N → ℝ) → ℝ} {vLat : ℝ × (Fin N → ℝ) → ℝ}

/-- **The time Green identity in the limit.** -/
theorem boxBV_green_limit (hab : a ≤ b) (hT : 0 ≤ T)
    (h : ∀ k, HasBoxBV a b T (u k) (g k) (τ k) (u0 k) (uEnd k) (uLat k)) {C : ℝ}
    (hC : ∀ k, ((τ k).variation univ).toReal ≤ C)
    (hv : HasBoxBV a b T v hg τv v0 vEnd vLat)
    (hL1 : Tendsto (fun k => ∫ z, |u k z - v z| ∂boxCylinderMeasure a b T) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (σ : SignedMeasure (ℝ × (Fin N → ℝ))), StrictMono k ∧
      σ.variation (closedBoxCylinder a b T)ᶜ = 0 ∧
      (∀ f : ℝ × (Fin N → ℝ) → ℝ, Continuous f →
        Tendsto (fun n => ∫ᵛ z, f z ∂•(τ (k n))) atTop (𝓝 (∫ᵛ z, f z ∂•σ))) ∧
      ∀ ρ : ℝ × (Fin N → ℝ) → ℝ, ContDiff ℝ 1 ρ →
        Tendsto (fun n => (∫ x, uEnd (k n) x * ρ (T, x) ∂boxMeasure a b) -
            ∫ x, u0 (k n) x * ρ (0, x) ∂boxMeasure a b) atTop
          (𝓝 (((∫ x, vEnd x * ρ (T, x) ∂boxMeasure a b) -
            ∫ x, v0 x * ρ (0, x) ∂boxMeasure a b) +
            ((∫ᵛ z, ρ z ∂•σ) - ∫ᵛ z, ρ z ∂•τv))) := by
  obtain ⟨k, σ, hk, hσ, hlim⟩ := exists_subseq_boxMeasure_limit hab hT τ
    (fun n => (h n).variation_compl_eq_zero) hC
  refine ⟨k, σ, hk, hσ, hlim, fun ρ hρ => ?_⟩
  have hd : Continuous fun z => fderiv ℝ ρ z ((1 : ℝ), (0 : Fin N → ℝ)) :=
    (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := boxCylinder_ae_bound (a := a) (b := b) (T := T) hd
  have h2 := tendsto_integral_mul_of_L1 (fun n => (h (k n)).integrable_u) hv.integrable_u
    hd.aestronglyMeasurable hM (hL1.comp hk.tendsto_atTop)
  have e : ∀ n, (∫ x, uEnd (k n) x * ρ (T, x) ∂boxMeasure a b) -
      ∫ x, u0 (k n) x * ρ (0, x) ∂boxMeasure a b =
      (∫ z, u (k n) z * fderiv ℝ ρ z (1, 0) ∂boxCylinderMeasure a b T) +
        ∫ᵛ z, ρ z ∂•(τ (k n)) := fun n => by
    have := (h (k n)).green_time ρ hρ
    linarith
  have hvg : (∫ x, vEnd x * ρ (T, x) ∂boxMeasure a b) - ∫ x, v0 x * ρ (0, x) ∂boxMeasure a b =
      (∫ z, v z * fderiv ℝ ρ z (1, 0) ∂boxCylinderMeasure a b T) + ∫ᵛ z, ρ z ∂•τv := by
    have := hv.green_time ρ hρ
    linarith
  have h3 := h2.add (hlim ρ hρ.continuous)
  have h4 : (∫ z, v z * fderiv ℝ ρ z (1, 0) ∂boxCylinderMeasure a b T) + ∫ᵛ z, ρ z ∂•σ =
      ((∫ x, vEnd x * ρ (T, x) ∂boxMeasure a b) - ∫ x, v0 x * ρ (0, x) ∂boxMeasure a b) +
        ((∫ᵛ z, ρ z ∂•σ) - ∫ᵛ z, ρ z ∂•τv) := by linarith
  rw [h4] at h3
  exact h3.congr fun n => (e n).symm

/-- **The endpoint defect on the box.** In the situation of `boxBV_green_limit` with `T > 0`, for
every `C¹` function `f` of the space variable,

* `∫ uEnd_k f → ∫ vEnd f + (∫ (t/T) f dσ - ∫ (t/T) f dτv)`,
* `∫ u0_k f → ∫ v0 f - (∫ (1 - t/T) f dσ - ∫ (1 - t/T) f dτv)`.

The limit of the terminal traces is the terminal trace of `v` plus the part at the terminal face of
the defect measure `σ - τv`, which vanishes on every `C¹` test vanishing at both time faces. -/
theorem boxBV_endpoint_defect (hab : a ≤ b) (hT : 0 < T)
    (h : ∀ k, HasBoxBV a b T (u k) (g k) (τ k) (u0 k) (uEnd k) (uLat k)) {C : ℝ}
    (hC : ∀ k, ((τ k).variation univ).toReal ≤ C)
    (hv : HasBoxBV a b T v hg τv v0 vEnd vLat)
    (hL1 : Tendsto (fun k => ∫ z, |u k z - v z| ∂boxCylinderMeasure a b T) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (σ : SignedMeasure (ℝ × (Fin N → ℝ))), StrictMono k ∧
      σ.variation (closedBoxCylinder a b T)ᶜ = 0 ∧
      (∀ f : ℝ × (Fin N → ℝ) → ℝ, Continuous f →
        Tendsto (fun n => ∫ᵛ z, f z ∂•(τ (k n))) atTop (𝓝 (∫ᵛ z, f z ∂•σ))) ∧
      (∀ f : (Fin N → ℝ) → ℝ, ContDiff ℝ 1 f →
        Tendsto (fun n => ∫ x, uEnd (k n) x * f x ∂boxMeasure a b) atTop
          (𝓝 ((∫ x, vEnd x * f x ∂boxMeasure a b) +
            ((∫ᵛ z, (z.1 / T) * f z.2 ∂•σ) - ∫ᵛ z, (z.1 / T) * f z.2 ∂•τv)))) ∧
      (∀ f : (Fin N → ℝ) → ℝ, ContDiff ℝ 1 f →
        Tendsto (fun n => ∫ x, u0 (k n) x * f x ∂boxMeasure a b) atTop
          (𝓝 ((∫ x, v0 x * f x ∂boxMeasure a b) -
            ((∫ᵛ z, (1 - z.1 / T) * f z.2 ∂•σ) - ∫ᵛ z, (1 - z.1 / T) * f z.2 ∂•τv)))) := by
  obtain ⟨k, σ, hk, hσ, hw, hG⟩ := boxBV_green_limit hab hT.le h hC hv hL1
  refine ⟨k, σ, hk, hσ, hw, fun f hf => ?_, fun f hf => ?_⟩
  · have hρ : ContDiff ℝ 1 (fun z : ℝ × (Fin N → ℝ) => z.1 / T * f z.2) :=
      (contDiff_fst.div_const T).mul (hf.comp contDiff_snd)
    have key := hG _ hρ
    have e1 : ∀ x : Fin N → ℝ, (fun z : ℝ × (Fin N → ℝ) => z.1 / T * f z.2) (T, x) = f x :=
      fun x => by simp [div_self hT.ne']
    have e0 : ∀ x : Fin N → ℝ, (fun z : ℝ × (Fin N → ℝ) => z.1 / T * f z.2) (0, x) = 0 :=
      fun x => by simp
    simp only [e1, e0, mul_zero, integral_zero, sub_zero] at key
    exact key
  · have hρ : ContDiff ℝ 1 (fun z : ℝ × (Fin N → ℝ) => (1 - z.1 / T) * f z.2) :=
      (contDiff_const.sub (contDiff_fst.div_const T)).mul (hf.comp contDiff_snd)
    have key := hG _ hρ
    have e1 : ∀ x : Fin N → ℝ, (fun z : ℝ × (Fin N → ℝ) => (1 - z.1 / T) * f z.2) (T, x) = 0 :=
      fun x => by simp [div_self hT.ne']
    have e0 : ∀ x : Fin N → ℝ, (fun z : ℝ × (Fin N → ℝ) => (1 - z.1 / T) * f z.2) (0, x) = f x :=
      fun x => by simp
    simp only [e1, e0, mul_zero, integral_zero, zero_sub] at key
    have key2 := key.neg
    rw [show -(-(∫ x, v0 x * f x ∂boxMeasure a b) +
        ((∫ᵛ z, (1 - z.1 / T) * f z.2 ∂•σ) - ∫ᵛ z, (1 - z.1 / T) * f z.2 ∂•τv)) =
        (∫ x, v0 x * f x ∂boxMeasure a b) -
        ((∫ᵛ z, (1 - z.1 / T) * f z.2 ∂•σ) - ∫ᵛ z, (1 - z.1 / T) * f z.2 ∂•τv) by ring] at key2
    simpa using key2

end

end AnalysisBase.BoundedVariation
