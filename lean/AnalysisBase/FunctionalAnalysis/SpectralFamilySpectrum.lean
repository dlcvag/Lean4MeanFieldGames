/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.SpectralIntegral
import AnalysisBase.FunctionalAnalysis.SpectralFamilyRightLimit
import AnalysisBase.FunctionalAnalysis.SpectralFamilySpectrumEstimates

/-! # The spectrum read from the spectral family

Following Friedman, *Foundations of Modern Analysis* (Dover 1982), Section 6.8 (pp. 234–236),
for a bounded self-adjoint operator `A` on a Hilbert space `H` over `𝕜` (`ℝ` or `ℂ`, via
`RCLike 𝕜`) with spectral representation `A = ∫_m^{M+ε} λ dE_λ`:

* `SpectralFamily.rightLimit`: the strong right limit `E(μ + 0)` as `λ ↘ μ` (Friedman §6.7–6.8).
* `mem_resolventSet_and_resolvent_eq_spectralIntegral`,
  `mem_resolventSet_of_spectralFamily_const_on_Ioo`: **Theorem 6.8.1 (p. 234)** — if `E` is
  constant on an open interval `(α, β)` containing `λ₀`, then `λ₀ ∈ ρ(A)` and
  `R(λ₀; A) = ∫_m^{M+ε} ψ(λ) dE_λ` for any continuous `ψ` equal to `(λ₀ - λ)⁻¹` outside `(α, β)`.
* `exists_const_Ioo_of_mem_resolventSet`: **Theorem 6.8.2 (p. 235)** — conversely, if
  `λ₀ ∈ ρ(A)`, then `E` is constant on an open interval `(α, β)` containing `λ₀`.
* `mem_spectrum_iff_not_exists_const_Ioo`: **§6.8 remark (p. 235)** — `λ₀ ∈ σ(A)` iff `E` is
  not constant on any open interval containing `λ₀`.
* `apply_eq_smul_iff_rightLimit_sub_apply_eq`, `ker_sub_smul_eq_range_rightLimit_sub`:
  **Corollary 6.8.4 (p. 236)** — the eigenspace `ker(A - λ₀ I)` coincides with the range of the
  jump projection `E(λ₀ + 0) - E(λ₀)`.
* `exists_eigenvector_iff_rightLimit_ne`: **Theorem 6.8.3 (pp. 235–236)** — `λ₀` is an
  eigenvalue of `A` iff `E` is discontinuous from the right at `λ₀`, i.e., `E(λ₀ + 0) ≠ E(λ₀)`.

Note on Friedman eq. (6.8.1) & (6.8.3) (p. 234): Friedman defines `R(λ; A) = (λ I - A)⁻¹` at the
top of p. 234 yet prints `ψ(λ) = 1 / (λ - λ₀)` in (6.8.1) and (6.8.3), which differs by a minus
sign; below we state the true identity `ψ(λ) = (λ₀ - λ)⁻¹`. -/

open scoped InnerProductSpace Topology

open Filter Set

namespace AnalysisBase.FunctionalAnalysis
open AnalysisBase.FunctionalAnalysis.SpectralFamilySpectrum

section MainTheorems

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {A : H →L[𝕜] H} {m M : ℝ}

/-- **Friedman, Theorem 6.8.1 (p. 234)**: if `E : SpectralFamily 𝕜 H m M` (`m ≤ M`) represents `A`,
`E` is constant on an open interval `(α, β)` containing `lam₀`, and `ψ : ℝ → 𝕜` is continuous on
`[m, M]` with `ψ t = (lam₀ - t)⁻¹` on `[m, M]` outside `(α, β)`, then
`(lam₀ : 𝕜) ∈ resolventSet 𝕜 A` and `resolvent A (lam₀ : 𝕜) = spectralIntegral E hmM ψ hψ`.

Note on Friedman's eq. (6.8.1) & (6.8.3) (p. 234): Friedman defines `R(λ; A) = (λ I - A)⁻¹` at
the top of p. 234 yet prints `ψ(λ) = 1 / (λ - λ₀)`, which differs by a minus sign; here we state
the true identity with `ψ(λ) = (λ₀ - λ)⁻¹`. -/
theorem mem_resolventSet_and_resolvent_eq_spectralIntegral
    (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    (hA_eq : A = spectralIntegral E hmM (fun t : ℝ => (t : 𝕜))
      RCLike.continuous_ofReal.continuousOn)
    {lam₀ α β : ℝ} (hα : α < lam₀) (hβ : lam₀ < β)
    (hconst : ∀ s ∈ Set.Ioo α β, ∀ t ∈ Set.Ioo α β, E s = E t)
    {ψ : ℝ → 𝕜} (hψ : ContinuousOn ψ (Set.Icc m M))
    (hψ_eq : ∀ t ∈ Set.Icc m M, t ≤ α ∨ β ≤ t → ψ t = ((lam₀ : 𝕜) - (t : 𝕜))⁻¹) :
    (lam₀ : 𝕜) ∈ resolventSet 𝕜 A ∧
      resolvent A (lam₀ : 𝕜) = spectralIntegral E hmM ψ hψ := by
  let R := spectralIntegral E hmM ψ hψ
  let lin : ℝ → 𝕜 := fun t => (lam₀ : 𝕜) - (t : 𝕜)
  have hlin : ContinuousOn lin (Set.Icc m M) :=
    (continuous_const.sub RCLike.continuous_ofReal).continuousOn
  have hL : (lam₀ : 𝕜) • (1 : H →L[𝕜] H) - A = spectralIntegral E hmM lin hlin := by
    have hsub : ContinuousOn (fun t : ℝ => (t : 𝕜) - (lam₀ : 𝕜)) (Set.Icc m M) :=
      (RCLike.continuous_ofReal.sub continuous_const).continuousOn
    have hneg := sub_ofReal_smul_one_eq_spectralIntegral E hmM hA_eq lam₀
    have hsmul := spectralIntegral_smul E hmM (-1 : 𝕜) hsub
    rw [← hneg, neg_one_smul, neg_sub] at hsmul
    refine hsmul.symm.trans (spectralIntegral_congr E hmM _ hlin fun t _ => ?_)
    dsimp only [lin]
    ring
  have hprod_eq : spectralIntegral E hmM (fun t => lin t * ψ t) (hlin.mul hψ) = 1 := by
    have hagree : ∀ t ∈ Set.Icc m M, t ≤ α ∨ β ≤ t → lin t * ψ t = (1 : 𝕜) := by
      intro t ht hside
      rw [hψ_eq t ht hside]
      have hne : (lam₀ : 𝕜) - (t : 𝕜) ≠ 0 := by
        have hneR : lam₀ - t ≠ 0 := by rcases hside with h1 | h2 <;> linarith
        intro h0
        apply hneR
        exact RCLike.ofReal_injective (K := 𝕜)
          (by rw [RCLike.ofReal_sub, RCLike.ofReal_zero]; exact h0)
      exact mul_inv_cancel₀ hne
    have hmul_eq : spectralIntegral E hmM (fun t => lin t * ψ t) (hlin.mul hψ) =
        spectralIntegral E hmM (fun _ => (1 : 𝕜)) continuousOn_const :=
      spectralIntegral_eq_of_eqOn_compl_Ioo E hmM (hα.trans hβ) hconst (hlin.mul hψ)
        continuousOn_const hagree
    rw [hmul_eq, spectralIntegral_one]
  have hLR : ((lam₀ : 𝕜) • (1 : H →L[𝕜] H) - A) * R = 1 := by
    rw [hL, ← spectralIntegral_mul E hmM hlin hψ]
    exact (spectralIntegral_congr E hmM _ (hlin.mul hψ) fun _ _ => rfl).trans hprod_eq
  have hRL : R * ((lam₀ : 𝕜) • (1 : H →L[𝕜] H) - A) = 1 := by
    rw [hL, ← spectralIntegral_mul E hmM hψ hlin]
    exact (spectralIntegral_congr E hmM _ (hlin.mul hψ) fun t _ => mul_comm _ _).trans hprod_eq
  have hL_alg : algebraMap 𝕜 (H →L[𝕜] H) (lam₀ : 𝕜) - A = (lam₀ : 𝕜) • (1 : H →L[𝕜] H) - A := by
    rw [Algebra.algebraMap_eq_smul_one]
  refine ⟨spectrum.mem_resolventSet_of_left_right_inverse (hL_alg ▸ hLR) (hL_alg ▸ hRL), ?_⟩
  let u : (H →L[𝕜] H)ˣ :=
    ⟨algebraMap 𝕜 (H →L[𝕜] H) (lam₀ : 𝕜) - A, R, hL_alg ▸ hLR, hL_alg ▸ hRL⟩
  rw [resolvent]
  exact Ring.inverse_unit u

/-- **Friedman, Theorem 6.8.1 (p. 234), resolvent membership**: if `E` is constant on an open
interval `(α, β)` containing `lam₀`, then `(lam₀ : 𝕜) ∈ resolventSet 𝕜 A`. -/
theorem mem_resolventSet_of_spectralFamily_const_on_Ioo
    (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    (hA_eq : A = spectralIntegral E hmM (fun t : ℝ => (t : 𝕜))
      RCLike.continuous_ofReal.continuousOn)
    {lam₀ α β : ℝ} (hα : α < lam₀) (hβ : lam₀ < β)
    (hconst : ∀ s ∈ Set.Ioo α β, ∀ t ∈ Set.Ioo α β, E s = E t) :
    (lam₀ : 𝕜) ∈ resolventSet 𝕜 A := by
  let s : ℝ → ℝ := fun t => (max α (min β t) - α) / (β - α)
  let ψℝ : ℝ → ℝ := fun t =>
    (lam₀ - min t α)⁻¹ - (lam₀ - α)⁻¹ +
      (1 - s t) * (lam₀ - α)⁻¹ + s t * (lam₀ - β)⁻¹ +
      ((lam₀ - max t β)⁻¹ - (lam₀ - β)⁻¹)
  have hcont_min : Continuous fun t => lam₀ - min t α :=
    continuous_const.sub (continuous_id.min continuous_const)
  have hne_min : ∀ t : ℝ, lam₀ - min t α ≠ 0 := fun t => by
    have : min t α ≤ α := min_le_right t α
    linarith
  have hcont_max : Continuous fun t => lam₀ - max t β :=
    continuous_const.sub (continuous_id.max continuous_const)
  have hne_max : ∀ t : ℝ, lam₀ - max t β ≠ 0 := fun t => by
    have : β ≤ max t β := le_max_right t β
    linarith
  have hs_cont : Continuous s :=
    ((continuous_const.max (continuous_const.min continuous_id)).sub continuous_const).div_const _
  have hψ_cont : Continuous fun t => (ψℝ t : 𝕜) := by
    refine RCLike.continuous_ofReal.comp ?_
    refine ((((hcont_min.inv₀ hne_min).sub continuous_const).add
      ((continuous_const.sub hs_cont).mul continuous_const)).add
        (hs_cont.mul continuous_const)).add ((hcont_max.inv₀ hne_max).sub continuous_const)
  have hψ_eq : ∀ t ∈ Set.Icc m M, t ≤ α ∨ β ≤ t →
      (ψℝ t : 𝕜) = ((lam₀ : 𝕜) - (t : 𝕜))⁻¹ := by
    intro t _ hside
    have hβα : β - α ≠ 0 := sub_ne_zero.mpr (hα.trans hβ).ne'
    have hψR : ψℝ t = (lam₀ - t)⁻¹ := by
      rcases hside with h1 | h2
      · have hs0 : s t = 0 := by
          dsimp only [s]
          rw [min_eq_right (h1.trans (hα.trans hβ).le), max_eq_left h1, sub_self, zero_div]
        dsimp only [ψℝ]
        rw [hs0, min_eq_left h1, max_eq_right (h1.trans (hα.trans hβ).le)]
        ring
      · have hs1 : s t = 1 := by
          dsimp only [s]
          rw [min_eq_left h2, max_eq_right (hα.trans hβ).le, div_self hβα]
        dsimp only [ψℝ]
        rw [hs1, min_eq_right ((hα.trans hβ).le.trans h2), max_eq_left h2]
        ring
    rw [hψR]
    simp only [RCLike.ofReal_inv, RCLike.ofReal_sub]
  exact (mem_resolventSet_and_resolvent_eq_spectralIntegral E hmM hA_eq hα hβ hconst
    hψ_cont.continuousOn hψ_eq).1

/-- **Friedman, Theorem 6.8.2 (p. 235)**: if `(lam₀ : 𝕜) ∈ resolventSet 𝕜 A`, then the spectral
family `E` of `A` is constant on an open interval `(α, β)` containing `lam₀`. -/
theorem exists_const_Ioo_of_mem_resolventSet
    (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    (hA_eq : A = spectralIntegral E hmM (fun t : ℝ => (t : 𝕜))
      RCLike.continuous_ofReal.continuousOn)
    {lam₀ : ℝ} (hres : (lam₀ : 𝕜) ∈ resolventSet 𝕜 A) :
    ∃ α β : ℝ, α < lam₀ ∧ lam₀ < β ∧ ∀ s ∈ Set.Ioo α β, ∀ t ∈ Set.Ioo α β, E s = E t := by
  let r : ℝ := (2 * (‖resolvent A (lam₀ : 𝕜)‖ + 1))⁻¹
  have hr_pos : 0 < r := by positivity
  let α : ℝ := lam₀ - r
  let β : ℝ := lam₀ + r
  have hαβ : α ≤ β := by linarith
  have hunit := hres
  rw [spectrum.mem_resolventSet_iff] at hunit
  have hR_inv : resolvent A (lam₀ : 𝕜) * ((lam₀ : 𝕜) • (1 : H →L[𝕜] H) - A) = 1 := by
    rw [resolvent, ← Algebra.algebraMap_eq_smul_one]
    exact Ring.inverse_mul_cancel _ hunit
  let lin : ℝ → 𝕜 := fun t => (t : 𝕜) - (lam₀ : 𝕜)
  have hlin : ContinuousOn lin (Set.Icc m M) :=
    (RCLike.continuous_ofReal.sub continuous_const).continuousOn
  have hA_sub := sub_ofReal_smul_one_eq_spectralIntegral E hmM hA_eq lam₀
  have hE_eq : E β = E α := by
    rw [← sub_eq_zero]
    ext x
    let Δx := (E β - E α) x
    have hnorm_lin : ‖spectralIntegral E hmM lin hlin Δx‖ ≤ r * ‖Δx‖ := by
      refine (norm_spectralIntegral_apply_sub_bounds E hmM hlin hαβ x).1 r hr_pos.le ?_
      intro t ht _
      have : ‖lin t‖ = |t - lam₀| := by
        dsimp only [lin]
        rw [← map_sub, RCLike.norm_ofReal]
      rw [this, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hΔx_eq : Δx = -resolvent A (lam₀ : 𝕜) (spectralIntegral E hmM lin hlin Δx) := by
      rw [← hA_sub]
      have : -resolvent A (lam₀ : 𝕜) ((A - (lam₀ : 𝕜) • (1 : H →L[𝕜] H)) Δx) =
          (resolvent A (lam₀ : 𝕜) * ((lam₀ : 𝕜) • (1 : H →L[𝕜] H) - A)) Δx := by
        simp [mul_apply_eq_comp, sub_apply]
      rw [this, hR_inv, one_apply_eq_self]
    have hnorm_Δx : ‖Δx‖ ≤ (1 / 2 : ℝ) * ‖Δx‖ := by
      calc ‖Δx‖ = ‖-resolvent A (lam₀ : 𝕜) (spectralIntegral E hmM lin hlin Δx)‖ := by
              rw [← hΔx_eq]
        _ = ‖resolvent A (lam₀ : 𝕜) (spectralIntegral E hmM lin hlin Δx)‖ := norm_neg _
        _ ≤ ‖resolvent A (lam₀ : 𝕜)‖ * ‖spectralIntegral E hmM lin hlin Δx‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖resolvent A (lam₀ : 𝕜)‖ * (r * ‖Δx‖) := by gcongr
        _ = (‖resolvent A (lam₀ : 𝕜)‖ * r) * ‖Δx‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖Δx‖ := by
              gcongr
              dsimp only [r]
              rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) zero_lt_two]
              linarith
    have h0 : ‖Δx‖ = 0 := by nlinarith [norm_nonneg Δx]
    simpa only [Δx, zero_apply] using norm_eq_zero.mp h0
  refine ⟨α, β, by dsimp [α]; linarith, by dsimp [β]; linarith, fun s hs t ht => ?_⟩
  have hE_s : E s = E α := by
    refine le_antisymm ?_ (E.mono hs.1.le)
    rw [← hE_eq]
    exact E.mono hs.2.le
  have hE_t : E t = E α := by
    refine le_antisymm ?_ (E.mono ht.1.le)
    rw [← hE_eq]
    exact E.mono ht.2.le
  exact hE_s.trans hE_t.symm

/-- **Friedman, §6.8 remark (p. 235)**: a real number `lam₀` belongs to `spectrum 𝕜 A` iff there
is no open interval `(α, β)` containing `lam₀` on which `E` is constant. -/
theorem mem_spectrum_iff_not_exists_const_Ioo
    (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    (hA_eq : A = spectralIntegral E hmM (fun t : ℝ => (t : 𝕜))
      RCLike.continuous_ofReal.continuousOn)
    (lam₀ : ℝ) :
    (lam₀ : 𝕜) ∈ spectrum 𝕜 A ↔
      ¬ ∃ α β : ℝ, α < lam₀ ∧ lam₀ < β ∧
        ∀ s ∈ Set.Ioo α β, ∀ t ∈ Set.Ioo α β, E s = E t := by
  change (lam₀ : 𝕜) ∉ resolventSet 𝕜 A ↔ _
  refine not_congr ⟨exists_const_Ioo_of_mem_resolventSet E hmM hA_eq, ?_⟩
  rintro ⟨α, β, hα, hβ, hconst⟩
  exact mem_resolventSet_of_spectralFamily_const_on_Ioo E hmM hA_eq hα hβ hconst

/-- **Friedman, Corollary 6.8.4 (p. 236), vector form**: `x : H` is an eigenvector of `A` for
eigenvalue `lam₀ : ℝ` (or `0`) iff `(E.rightLimit lam₀ - E lam₀) x = x`. -/
theorem apply_eq_smul_iff_rightLimit_sub_apply_eq
    (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    (hA_eq : A = spectralIntegral E hmM (fun t : ℝ => (t : 𝕜))
      RCLike.continuous_ofReal.continuousOn)
    (lam₀ : ℝ) (x : H) :
    A x = (lam₀ : 𝕜) • x ↔ (E.rightLimit lam₀ - E lam₀) x = x := by
  let lin : ℝ → 𝕜 := fun t => (t : 𝕜) - (lam₀ : 𝕜)
  have hlin : ContinuousOn lin (Set.Icc m M) :=
    (RCLike.continuous_ofReal.sub continuous_const).continuousOn
  have hA_sub := sub_ofReal_smul_one_eq_spectralIntegral E hmM hA_eq lam₀
  constructor
  · intro hAx
    have hAx0 : (A - (lam₀ : 𝕜) • (1 : H →L[𝕜] H)) x = 0 := by
      rw [sub_apply, smul_apply, one_apply_eq_self, hAx, sub_self]
    have hright : ∀ η > 0, E (lam₀ + η) x = x := by
      intro η hη
      by_cases hM_lt : M < lam₀ + η
      · rw [E.eq_one_of_gt _ hM_lt, one_apply_eq_self]
      push Not at hM_lt
      have hle : lam₀ + η ≤ M + 1 := by linarith
      have hlo := (norm_spectralIntegral_apply_sub_bounds E hmM hlin hle x).2 η hη.le
        fun t ht _ => by
          have : ‖lin t‖ = |t - lam₀| := by
            dsimp only [lin]; rw [← map_sub, RCLike.norm_ofReal]
          rw [this, abs_of_nonneg (by linarith [ht.1])]
          linarith [ht.1]
      have hzero_S : spectralIntegral E hmM lin hlin ((E (M + 1) - E (lam₀ + η)) x) = 0 := by
        have hcomm : Commute (E (M + 1) - E (lam₀ + η)) (spectralIntegral E hmM lin hlin) :=
          (spectralIntegral_commute_proj E hmM lin hlin (M + 1)).sub_left
            (spectralIntegral_commute_proj E hmM lin hlin (lam₀ + η))
        rw [← mul_apply_eq_comp, ← hcomm.eq, mul_apply_eq_comp, ← hA_sub, hAx0, map_zero]
      rw [hzero_S, norm_zero] at hlo
      have hnorm0 : ‖(E (M + 1) - E (lam₀ + η)) x‖ = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hlo hη) (norm_nonneg _)
      have hsub0 := norm_eq_zero.mp hnorm0
      rw [E.eq_one_of_gt (M + 1) (by linarith), sub_apply, one_apply_eq_self, sub_eq_zero] at hsub0
      exact hsub0.symm
    have hleft : ∀ η > 0, E (lam₀ - η) x = 0 := by
      intro η hη
      by_cases hm_lt : lam₀ - η < m
      · rw [E.eq_zero_of_lt _ hm_lt, zero_apply]
      push Not at hm_lt
      let α : ℝ := m - 1
      have hle : α ≤ lam₀ - η := by dsimp [α]; linarith
      have hlo := (norm_spectralIntegral_apply_sub_bounds E hmM hlin hle x).2 η hη.le
        fun t ht _ => by
          have : ‖lin t‖ = |t - lam₀| := by
            dsimp only [lin]; rw [← map_sub, RCLike.norm_ofReal]
          rw [this, abs_of_nonpos (by linarith [ht.2])]
          linarith [ht.2]
      have hzero_S : spectralIntegral E hmM lin hlin ((E (lam₀ - η) - E α) x) = 0 := by
        have hcomm : Commute (E (lam₀ - η) - E α) (spectralIntegral E hmM lin hlin) :=
          (spectralIntegral_commute_proj E hmM lin hlin (lam₀ - η)).sub_left
            (spectralIntegral_commute_proj E hmM lin hlin α)
        rw [← mul_apply_eq_comp, ← hcomm.eq, mul_apply_eq_comp, ← hA_sub, hAx0, map_zero]
      rw [hzero_S, norm_zero] at hlo
      have hnorm0 : ‖(E (lam₀ - η) - E α) x‖ = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hlo hη) (norm_nonneg _)
      have hsub0 := norm_eq_zero.mp hnorm0
      rw [E.eq_zero_of_lt α (by dsimp [α]; linarith), sub_zero] at hsub0
      exact hsub0
    have hR : E.rightLimit lam₀ x = x := by
      refine tendsto_nhds_unique (E.tendsto_rightLimit lam₀ x) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have := hright (t - lam₀) (sub_pos.mpr ht)
      simpa only [add_sub_cancel] using this.symm
    have hL : E lam₀ x = 0 := by
      refine tendsto_nhds_unique (E.tendsto_left lam₀ x) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have := hleft (lam₀ - t) (sub_pos.mpr ht)
      simpa only [sub_sub_cancel] using this.symm
    rw [sub_apply, hR, hL, sub_zero]
  · intro hjmp
    have hdiff_eq : ∀ η > 0, (E (lam₀ + η) - E lam₀) x = x := by
      intro η hη
      have hP₀ := E.isStarProjection lam₀
      have hPη := E.isStarProjection (lam₀ + η)
      have hR := E.isStarProjection_rightLimit lam₀
      have h1 := mul_eq_of_isStarProjection_le hR hPη (E.rightLimit_le_of_lt (by linarith))
      have h2 := E.mul_eq_of_le (show lam₀ ≤ lam₀ + η by linarith)
      have h3 := mul_eq_of_isStarProjection_le hP₀ hR (E.le_rightLimit le_rfl)
      have hprod : (E (lam₀ + η) - E lam₀) * (E.rightLimit lam₀ - E lam₀) =
          E.rightLimit lam₀ - E lam₀ := by
        rw [sub_mul, mul_sub (E (lam₀ + η)), mul_sub (E lam₀), h1.1, h2.1, h3.2,
          hP₀.isIdempotentElem.eq]
        abel
      calc (E (lam₀ + η) - E lam₀) x
          = (E (lam₀ + η) - E lam₀) ((E.rightLimit lam₀ - E lam₀) x) := by rw [hjmp]
        _ = ((E (lam₀ + η) - E lam₀) * (E.rightLimit lam₀ - E lam₀)) x := rfl
        _ = (E.rightLimit lam₀ - E lam₀) x := by rw [hprod]
        _ = x := hjmp
    have hnorm_le : ∀ η > 0, ‖(A - (lam₀ : 𝕜) • (1 : H →L[𝕜] H)) x‖ ≤ η * ‖x‖ := by
      intro η hη
      rw [hA_sub, ← hdiff_eq η hη]
      refine (norm_spectralIntegral_apply_sub_bounds E hmM hlin (by linarith) x).1 η hη.le
        (fun t ht _ => ?_) |>.trans_eq (by rw [hdiff_eq η hη])
      have : ‖lin t‖ = |t - lam₀| := by dsimp only [lin]; rw [← map_sub, RCLike.norm_ofReal]
      rw [this, abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.2]
    have h0 : ‖(A - (lam₀ : 𝕜) • (1 : H →L[𝕜] H)) x‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 := hnorm_le (ε / (‖x‖ + 1)) (by positivity)
      calc ‖(A - (lam₀ : 𝕜) • (1 : H →L[𝕜] H)) x‖
          ≤ ε / (‖x‖ + 1) * ‖x‖ := h1
        _ ≤ ε / (‖x‖ + 1) * (‖x‖ + 1) := by gcongr; linarith
        _ = ε := div_mul_cancel₀ _ (by positivity)
        _ = 0 + ε := (zero_add ε).symm
    have hAx0 := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hAx0
    exact hAx0

/-- **Friedman, Corollary 6.8.4 (p. 236), subspace form**: the eigenspace `ker (A - λ₀ I)`
coincides with the range of the jump projection `E(λ₀ + 0) - E(λ₀)`. -/
theorem ker_sub_smul_eq_range_rightLimit_sub
    (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    (hA_eq : A = spectralIntegral E hmM (fun t : ℝ => (t : 𝕜))
      RCLike.continuous_ofReal.continuousOn)
    (lam₀ : ℝ) :
    LinearMap.ker ((A - (lam₀ : 𝕜) • (1 : H →L[𝕜] H) : H →L[𝕜] H) : H →ₗ[𝕜] H) =
      LinearMap.range ((E.rightLimit lam₀ - E lam₀ : H →L[𝕜] H) : H →ₗ[𝕜] H) := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero,
    apply_eq_smul_iff_rightLimit_sub_apply_eq E hmM hA_eq lam₀ x]
  constructor
  · intro h; exact ⟨x, h⟩
  · rintro ⟨y, rfl⟩
    have hP := E.isStarProjection_rightLimit_sub lam₀
    simpa only [mul_apply_eq_comp] using congrArg (fun U => U y) hP.isIdempotentElem.eq

/-- **Friedman, Theorem 6.8.3 (pp. 235–236)**: a real number `lam₀` is an eigenvalue of `A` iff
`E` is discontinuous from the right at `lam₀`, i.e., `E.rightLimit lam₀ ≠ E lam₀`. -/
theorem exists_eigenvector_iff_rightLimit_ne
    (E : SpectralFamily 𝕜 H m M) (hmM : m ≤ M)
    (hA_eq : A = spectralIntegral E hmM (fun t : ℝ => (t : 𝕜))
      RCLike.continuous_ofReal.continuousOn)
    (lam₀ : ℝ) :
    (∃ x : H, x ≠ 0 ∧ A x = (lam₀ : 𝕜) • x) ↔ E.rightLimit lam₀ ≠ E lam₀ := by
  constructor
  · rintro ⟨x, hx0, hAx⟩ hEq
    have hjmp := (apply_eq_smul_iff_rightLimit_sub_apply_eq E hmM hA_eq lam₀ x).mp hAx
    rw [hEq, sub_self, zero_apply] at hjmp
    exact hx0 hjmp.symm
  · intro hne
    have hsub_ne : E.rightLimit lam₀ - E lam₀ ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨y, hy⟩ : ∃ y : H, (E.rightLimit lam₀ - E lam₀) y ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hsub_ne (ContinuousLinearMap.ext h0)
    refine ⟨(E.rightLimit lam₀ - E lam₀) y, hy, ?_⟩
    rw [apply_eq_smul_iff_rightLimit_sub_apply_eq E hmM hA_eq lam₀]
    have hP := E.isStarProjection_rightLimit_sub lam₀
    simpa only [mul_apply_eq_comp] using congrArg (fun U => U y) hP.isIdempotentElem.eq

end MainTheorems

end AnalysisBase.FunctionalAnalysis
