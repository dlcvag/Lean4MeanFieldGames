/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.HamiltonJacobi.RadialWellsReflection
import PDEBase.HamiltonJacobi.RadialWellsDeformation

/-!
# The effective Hamiltonian of a radial Hamiltonian with two wells (Lemma 4.34)

Formalizes Lemma 4.34 (`thm:rep2`, `chapter-periodic.tex`, lines 1882–2003) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*:
* `effectiveHamiltonian_eq_max_min_of_radial_twoWells`: the two representation formulas for `H̄(p)`
  with `H(p) = φ(|p|)` having two wells (`0 < φ 0`, `φ 2 = 0`, `φ → ∞`).
* `effectiveHamiltonian_neg_of_radial_twoWells`: evenness of `H̄` and of cell constants `k` of `K`.
-/

set_option autoImplicit false

open Set Filter AnalysisBase.Domains

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma twoWells_phi_ge_phi₁ {φ φ₁ : ℝ → ℝ}
    (hφ0 : 0 < φ 0) (hφ2 : φ 2 = 0)
    (hφ_mono₁ : StrictMonoOn φ (Icc 0 1)) (hφ_mono₂ : StrictMonoOn φ (Ici 2))
    (hφ_anti : StrictAntiOn φ (Icc 1 2))
    (hφ₁_eq : EqOn φ₁ φ (Ici 2)) (hφ₁_mono : StrictMonoOn φ₁ (Icc 0 2))
    {r : ℝ} (hr : 0 ≤ r) :
    (0 ≤ φ r ∧ (φ r = 0 ↔ r = 2)) ∧ (φ₁ r ≤ φ r) := by
  have hphi_02 : ∀ x ∈ Icc (0 : ℝ) 2, 0 ≤ φ x ∧ (x < 2 → 0 < φ x) := by
    intro x hx
    rcases le_or_gt x 1 with hx1 | hx1
    · have h0x := hφ_mono₁.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨hx.1, hx1⟩ hx.1
      exact ⟨by linarith, fun _ => by linarith⟩
    · have hlt := hφ_anti ⟨hx1.le, hx.2⟩ ⟨one_le_two, le_rfl⟩
      rcases lt_or_eq_of_le hx.2 with hx2 | rfl
      · have hpos := hlt hx2
        rw [hφ2] at hpos
        exact ⟨hpos.le, fun _ => hpos⟩
      · rw [hφ2]
        exact ⟨le_rfl, fun h => absurd h (lt_irrefl 2)⟩
  have hphi_nn : 0 ≤ φ r ∧ (φ r = 0 ↔ r = 2) := by
    rcases lt_trichotomy r 2 with hlt | rfl | hgt
    · obtain ⟨hle, hpos⟩ := hphi_02 r ⟨hr, hlt.le⟩
      exact ⟨hle, ⟨fun h => absurd h (hpos hlt).ne', fun h => absurd h hlt.ne⟩⟩
    · rw [hφ2]; exact ⟨le_rfl, by simp⟩
    · have hgt' := hφ_mono₂ (mem_Ici.mpr le_rfl) hgt.le hgt
      rw [hφ2] at hgt'
      exact ⟨hgt'.le, ⟨fun h => absurd h hgt'.ne', fun h => absurd h hgt.ne'⟩⟩
  have hle₁ : φ₁ r ≤ φ r := by
    rcases le_or_gt r 2 with hr2 | hr2
    · have h1 := hφ₁_mono.monotoneOn ⟨hr, hr2⟩ ⟨zero_le_two, le_rfl⟩ hr2
      rw [hφ₁_eq (mem_Ici.mpr le_rfl), hφ2] at h1
      exact h1.trans hphi_nn.1
    · rw [hφ₁_eq hr2.le]
  exact ⟨hphi_nn, hle₁⟩

private lemma twoWells_phi_properties {φ φ₁ φ₂ φ₃ : ℝ → ℝ}
    (hφ0 : 0 < φ 0) (hφ2 : φ 2 = 0)
    (hφ_mono₁ : StrictMonoOn φ (Icc 0 1)) (hφ_mono₂ : StrictMonoOn φ (Ici 2))
    (hφ_anti : StrictAntiOn φ (Icc 1 2))
    (hφ₁_eq : EqOn φ₁ φ (Ici 2)) (hφ₁_mono : StrictMonoOn φ₁ (Icc 0 2))
    (hφ₂_eq : EqOn φ₂ φ (Icc 1 2))
    (hφ₂_anti₁ : StrictAntiOn φ₂ (Icc 0 1)) (hφ₂_anti₂ : StrictAntiOn φ₂ (Ici 2))
    (hφ₃_eq : EqOn φ₃ φ (Icc 0 1)) (hφ₃_mono : StrictMonoOn φ₃ (Ici 1))
    (hφ₃_gt : ∀ r, 1 < r → φ r < φ₃ r) :
    (∀ r, 0 ≤ r → φ r = max (φ₁ r) (min (φ₂ r) (φ₃ r))) ∧
      (∀ r, 0 ≤ r → r < 2 → φ₁ r < 0) ∧
      (∀ r, 0 ≤ r → r ≤ 2 → min (φ₂ r) (φ₃ r) = φ r) ∧
      (∀ r, 0 ≤ r → 0 ≤ min (φ₂ r) (φ 1) → φ r ≤ min (φ₂ r) (φ 1)) ∧
      (∀ r, 0 ≤ r → φ r ≤ φ₃ r) ∧
      StrictMonoOn φ₁ (Ici 0) ∧ AntitoneOn φ₂ (Ici 0) ∧ StrictMonoOn φ₃ (Ici 0) := by
  have hφ₂_anti_0 : StrictAntiOn φ₂ (Ici 0) := by
    have h12 : StrictAntiOn φ₂ (Icc 0 2) :=
      strictAntiOn_glue_Icc_Icc zero_le_one one_le_two hφ₂_anti₁
        (hφ_anti.congr fun x hx => (hφ₂_eq hx).symm)
    exact strictAntiOn_glue_Icc_Ici zero_le_two h12 hφ₂_anti₂
  have hφ₁_mono_0 : StrictMonoOn φ₁ (Ici 0) :=
    strictMonoOn_glue_Icc_Ici zero_le_two hφ₁_mono
      (hφ_mono₂.congr fun x hx => (hφ₁_eq hx).symm)
  have hφ₃_mono_0 : StrictMonoOn φ₃ (Ici 0) :=
    strictMonoOn_glue_Icc_Ici zero_le_one
      (hφ_mono₁.congr fun x hx => (hφ₃_eq hx).symm) hφ₃_mono
  have hφ₁_neg : ∀ r, 0 ≤ r → r < 2 → φ₁ r < 0 := fun r hr hr2 => by
    have h := hφ₁_mono ⟨hr, hr2.le⟩ ⟨zero_le_two, le_rfl⟩ hr2
    rwa [hφ₁_eq (mem_Ici.mpr le_rfl), hφ2] at h
  have hK_eq_Icc : ∀ r, 0 ≤ r → r ≤ 2 → min (φ₂ r) (φ₃ r) = φ r := fun r hr hr2 => by
    rcases le_or_gt r 1 with hr1 | hr1
    · have h3 : φ₃ r = φ r := hφ₃_eq ⟨hr, hr1⟩
      have h2 : φ r ≤ φ₂ r := by
        have ha := hφ₂_anti₁.antitoneOn ⟨hr, hr1⟩ ⟨zero_le_one, le_rfl⟩ hr1
        rw [hφ₂_eq ⟨le_rfl, one_le_two⟩] at ha
        exact (hφ_mono₁.monotoneOn ⟨hr, hr1⟩ ⟨zero_le_one, le_rfl⟩ hr1).trans ha
      rw [h3, min_eq_right h2]
    · have h2 : φ₂ r = φ r := hφ₂_eq ⟨hr1.le, hr2⟩
      have h3 : φ r ≤ φ₃ r := (hφ₃_gt r hr1).le
      rw [h2, min_eq_left h3]
  have hmax : ∀ r, 0 ≤ r → φ r = max (φ₁ r) (min (φ₂ r) (φ₃ r)) := fun r hr => by
    rcases le_or_gt r 2 with hr2 | hr2
    · rw [hK_eq_Icc r hr hr2]
      have hnn := (twoWells_phi_ge_phi₁ hφ0 hφ2 hφ_mono₁ hφ_mono₂ hφ_anti hφ₁_eq hφ₁_mono hr).1.1
      have hle₁ := (twoWells_phi_ge_phi₁ hφ0 hφ2 hφ_mono₁ hφ_mono₂ hφ_anti hφ₁_eq hφ₁_mono hr).2
      exact (max_eq_right hle₁).symm
    · have h2le : φ₂ r ≤ 0 := by
        have ha := hφ₂_anti₂.antitoneOn (mem_Ici.mpr le_rfl) hr2.le hr2.le
        rwa [hφ₂_eq ⟨one_le_two, le_rfl⟩, hφ2] at ha
      have hnn := (twoWells_phi_ge_phi₁ hφ0 hφ2 hφ_mono₁ hφ_mono₂ hφ_anti hφ₁_eq hφ₁_mono hr).1.1
      rw [hφ₁_eq hr2.le]
      exact (max_eq_left ((min_le_left _ _).trans (h2le.trans hnn))).symm
  have hH₂tilde : ∀ r, 0 ≤ r → 0 ≤ min (φ₂ r) (φ 1) → φ r ≤ min (φ₂ r) (φ 1) := by
    intro r hr hnn
    have hφ₂_nn : 0 ≤ φ₂ r := hnn.trans (min_le_left _ _)
    have hr2 : r ≤ 2 := by
      by_contra hgt
      have hlt := hφ₂_anti₂ (mem_Ici.mpr le_rfl) (not_le.mp hgt).le (not_le.mp hgt)
      rw [hφ₂_eq ⟨one_le_two, le_rfl⟩, hφ2] at hlt
      linarith
    rcases le_or_gt r 1 with hr1 | hr1
    · have h1le : φ 1 ≤ φ₂ r := by
        have := hφ₂_anti₁.antitoneOn ⟨hr, hr1⟩ ⟨zero_le_one, le_rfl⟩ hr1
        rwa [hφ₂_eq ⟨le_rfl, one_le_two⟩] at this
      rw [min_eq_right h1le]
      exact hφ_mono₁.monotoneOn ⟨hr, hr1⟩ ⟨zero_le_one, le_rfl⟩ hr1
    · have hle1 : φ₂ r ≤ φ 1 := by
        rw [hφ₂_eq ⟨hr1.le, hr2⟩]
        exact hφ_anti.antitoneOn ⟨le_rfl, one_le_two⟩ ⟨hr1.le, hr2⟩ hr1.le
      rw [min_eq_left hle1, hφ₂_eq ⟨hr1.le, hr2⟩]
  have hle3 : ∀ r, 0 ≤ r → φ r ≤ φ₃ r := fun r hr => by
    rcases le_or_gt r 1 with hr1 | hr1
    · exact (hφ₃_eq ⟨hr, hr1⟩).ge
    · exact (hφ₃_gt r hr1).le
  exact ⟨hmax, hφ₁_neg, hK_eq_Icc, hH₂tilde, hle3, hφ₁_mono_0, hφ₂_anti_0.antitoneOn,
    hφ₃_mono_0⟩

/-- **Lemma 4.34, the two formulas** (Tran, `thm:rep2`, `chapter-periodic.tex`, statement
lines 1882–1904, with the conditions `eq: H bar nonconvex radial 1` and
`eq: H bar nonconvex radial 2`, lines 1819–1840). -/
theorem effectiveHamiltonian_eq_max_min_of_radial_twoWells {n : ℕ}
    {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (Ici 0)) (hφ0 : 0 < φ 0) (hφ2 : φ 2 = 0)
    (hφ_lim : Tendsto φ atTop atTop) (hφ_mono₁ : StrictMonoOn φ (Icc 0 1))
    (hφ_mono₂ : StrictMonoOn φ (Ici 2)) (hφ_anti : StrictAntiOn φ (Icc 1 2))
    (hφ₁ : ContinuousOn φ₁ (Ici 0)) (hφ₁_eq : EqOn φ₁ φ (Ici 2))
    (hφ₁_mono : StrictMonoOn φ₁ (Icc 0 2))
    (hφ₂ : ContinuousOn φ₂ (Ici 0)) (hφ₂_eq : EqOn φ₂ φ (Icc 1 2))
    (hφ₂_anti₁ : StrictAntiOn φ₂ (Icc 0 1)) (hφ₂_anti₂ : StrictAntiOn φ₂ (Ici 2))
    (hφ₂_lim : Tendsto φ₂ atTop atBot)
    (hφ₃ : ContinuousOn φ₃ (Ici 0)) (hφ₃_eq : EqOn φ₃ φ (Icc 0 1))
    (hφ₃_mono : StrictMonoOn φ₃ (Ici 1)) (hφ₃_gt : ∀ r, 1 < r → φ r < φ₃ r)
    (hV : Continuous V) (hVp : IsPeriodic V) (hVnn : ∀ y, 0 ≤ V y)
    {y₀ y₁ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0) (hy₁ : ∀ y, V y ≤ V y₁)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y q => φ ‖q‖ - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y q => φ₁ ‖q‖ - V y))
    (hH₃V : IsPeriodicCoerciveHamiltonian (fun y q => φ₃ ‖q‖ - V y))
    (p : EuclideanSpace ℝ (Fin n)) {c₂ k : ℝ}
    (hc₂ : IsCellConstant (fun y q => φ₂ ‖q‖ - V y) p c₂)
    (hk : IsCellConstant (fun y q => min (φ₂ ‖q‖) (φ₃ ‖q‖) - V y) p k) :
    effectiveHamiltonian hHV p = max 0 (max (effectiveHamiltonian hH₁V p) k) ∧
      effectiveHamiltonian hHV p = max 0 (max (effectiveHamiltonian hH₁V p)
        (min (min c₂ (effectiveHamiltonian hH₃V p)) (φ 1 - V y₁))) := by
  let _ := hφ
  let _ := hφ₁
  obtain ⟨hmax, hφ₁_neg, hK_eq_Icc, hH₂tilde, hle3, hφ₁_mono_0, hφ₂_anti_0, _⟩ :=
    twoWells_phi_properties hφ0 hφ2 hφ_mono₁ hφ_mono₂ hφ_anti hφ₁_eq hφ₁_mono hφ₂_eq hφ₂_anti₁
      hφ₂_anti₂ hφ₃_eq hφ₃_mono hφ₃_gt
  have hK_cont : Continuous (fun q : E n => min (φ₂ ‖q‖) (φ₃ ‖q‖)) :=
    (continuous_radial_of_continuousOn hφ₂).min (continuous_radial_of_continuousOn hφ₃)
  have hK_lim : Tendsto (fun q : E n => min (φ₂ ‖q‖) (φ₃ ‖q‖)) (cocompact (E n)) atBot :=
    tendsto_atBot_mono (fun q => min_le_left _ _) (tendsto_radial_atBot hφ₂_lim)
  have hctilde₂_ex : ∃ ctilde₂, IsCellConstant (fun y q => min (φ₂ ‖q‖) (φ 1) - V y) p ctilde₂ := by
    have hcont : Continuous (fun q : E n => min (φ₂ ‖q‖) (φ 1)) :=
      (continuous_radial_of_continuousOn hφ₂).min continuous_const
    have hlim : Tendsto (fun q : E n => min (φ₂ ‖q‖) (φ 1)) (cocompact (E n)) atBot :=
      tendsto_atBot_mono (fun q => min_le_left _ _) (tendsto_radial_atBot hφ₂_lim)
    exact (existsUnique_isCellConstant_of_antiCoercive hcont hlim hV hVp p).exists
  obtain ⟨ctilde₂, hctilde₂⟩ := hctilde₂_ex
  have hk_form := twoWells_K_formulas hφ hφ0 hφ2 hφ_lim hφ_mono₁ hφ_anti hφ₂ hφ₂_eq hφ₂_anti₁
    hφ₂_anti₂ hφ₂_lim hφ₃ hφ₃_eq hφ₃_mono hφ₃_gt hV hVp hy₁ hH₃V p hc₂ hctilde₂ hk
  have hHtilde₂_cont : Continuous (fun q : E n => min (φ₂ ‖q‖) (φ 1)) :=
    (continuous_radial_of_continuousOn hφ₂).min continuous_const
  have hHtilde₂_qconc : QuasiconcaveOn ℝ Set.univ (fun q : E n => min (φ₂ ‖q‖) (φ 1)) :=
    quasiconcaveOn_radial_of_antiOn (fun a ha b hb hab => min_le_min_right _ (hφ₂_anti_0 ha hb hab))
  have hHtilde₂_lim : Tendsto (fun q : E n => min (φ₂ ‖q‖) (φ 1)) (cocompact (E n)) atBot :=
    tendsto_atBot_mono (fun q => min_le_left _ _) (tendsto_radial_atBot hφ₂_lim)
  have hstep14 := effectiveHamiltonian_eq_max_of_radial_split (R := 2)
    (H := fun q => φ ‖q‖) (H₁ := fun q => φ₁ ‖q‖) (K := fun q => min (φ₂ ‖q‖) (φ₃ ‖q‖))
    (Htilde₂ := fun q => min (φ₂ ‖q‖) (φ 1)) (V := V)
    (fun q => (twoWells_phi_ge_phi₁ hφ0 hφ2 hφ_mono₁ hφ_mono₂ hφ_anti hφ₁_eq hφ₁_mono
      (norm_nonneg q)).1.1)
    (fun q => (twoWells_phi_ge_phi₁ hφ0 hφ2 hφ_mono₁ hφ_mono₂ hφ_anti hφ₁_eq hφ₁_mono
      (norm_nonneg q)).1.2)
    (fun q => hmax ‖q‖ (norm_nonneg q))
    (quasiconvexOn_radial_of_monoOn hφ₁_mono_0.monotoneOn)
    (fun q => by simp)
    (fun q hq => hφ₁_eq hq)
    (fun q hq => hφ₁_neg ‖q‖ (norm_nonneg q) hq)
    hK_cont hK_lim
    (fun q hq => hK_eq_Icc ‖q‖ (norm_nonneg q) hq)
    hHtilde₂_cont hHtilde₂_qconc hHtilde₂_lim
    (fun q hq => hH₂tilde ‖q‖ (norm_nonneg q) hq)
    hV hVp hVnn hy₀ hHV hH₁V p hk
    (fun σ hσ c_K ctilde₂_σ hc_K hctilde₂_σ _ => by
      have hW_cont : Continuous (fun y => σ * V y) := continuous_const.mul hV
      have hW_per : IsPeriodic (fun y => σ * V y) := fun j y => by simp only [hVp j y]
      have hy₁_σ : ∀ y, σ * V y ≤ σ * V y₁ := fun y =>
        mul_le_mul_of_nonneg_left (hy₁ y) hσ.1
      have hc₂_σ_ex := existsUnique_isCellConstant_of_antiCoercive
        (continuous_radial_of_continuousOn hφ₂) (tendsto_radial_atBot hφ₂_lim) hW_cont hW_per p
      obtain ⟨c₂_σ, hc₂_σ⟩ := hc₂_σ_ex.exists
      have hH₃_σ := isPeriodicCoerciveHamiltonian_scale_sub_radial hH₃V hV hVp hVnn hσ.2
      have hkσ_eq := twoWells_K_formulas hφ hφ0 hφ2 hφ_lim hφ_mono₁ hφ_anti hφ₂ hφ₂_eq hφ₂_anti₁
        hφ₂_anti₂ hφ₂_lim hφ₃ hφ₃_eq hφ₃_mono hφ₃_gt hW_cont hW_per hy₁_σ hH₃_σ p hc₂_σ hctilde₂_σ
        hc_K
      rcases le_total ctilde₂_σ (effectiveHamiltonian hH₃_σ p) with hle | hle
      · left; exact hkσ_eq.2.trans (min_eq_left hle)
      · right
        have hH_σ_le : effectiveHamiltonian
            (isPeriodicCoerciveHamiltonian_scale_sub_radial hHV hV hVp hVnn hσ.2) p ≤
            effectiveHamiltonian hH₃_σ p :=
          effectiveHamiltonian_mono _ hH₃_σ
            (fun y q => sub_le_sub_right (hle3 ‖q‖ (norm_nonneg q)) _) p
        have hmin_eq : c_K = effectiveHamiltonian hH₃_σ p :=
          hkσ_eq.2.trans (min_eq_right hle)
        linarith)
  refine ⟨hstep14, ?_⟩
  rw [hstep14, hk_form.1]

/-- **Lemma 4.34, evenness** (Tran, `thm:rep2`, `chapter-periodic.tex`, lines 1882–1904, "in
particular"): under the hypotheses of `effectiveHamiltonian_eq_max_min_of_radial_twoWells`, the
effective Hamiltonian `H̄` of `φ(|p|) - V(y)` is even, and so is `K̄`. -/
theorem effectiveHamiltonian_neg_of_radial_twoWells {n : ℕ}
    {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (Ici 0)) (hφ0 : 0 < φ 0) (hφ2 : φ 2 = 0)
    (hφ_lim : Tendsto φ atTop atTop) (hφ_mono₁ : StrictMonoOn φ (Icc 0 1))
    (hφ_mono₂ : StrictMonoOn φ (Ici 2)) (hφ_anti : StrictAntiOn φ (Icc 1 2))
    (hφ₁ : ContinuousOn φ₁ (Ici 0)) (hφ₁_eq : EqOn φ₁ φ (Ici 2))
    (hφ₁_mono : StrictMonoOn φ₁ (Icc 0 2))
    (hφ₂ : ContinuousOn φ₂ (Ici 0)) (hφ₂_eq : EqOn φ₂ φ (Icc 1 2))
    (hφ₂_anti₁ : StrictAntiOn φ₂ (Icc 0 1)) (hφ₂_anti₂ : StrictAntiOn φ₂ (Ici 2))
    (hφ₂_lim : Tendsto φ₂ atTop atBot)
    (hφ₃ : ContinuousOn φ₃ (Ici 0)) (hφ₃_eq : EqOn φ₃ φ (Icc 0 1))
    (hφ₃_mono : StrictMonoOn φ₃ (Ici 1)) (hφ₃_gt : ∀ r, 1 < r → φ r < φ₃ r)
    (hV : Continuous V) (hVp : IsPeriodic V) (hVnn : ∀ y, 0 ≤ V y)
    {y₀ y₁ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0) (hy₁ : ∀ y, V y ≤ V y₁)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y q => φ ‖q‖ - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y q => φ₁ ‖q‖ - V y))
    (hH₃V : IsPeriodicCoerciveHamiltonian (fun y q => φ₃ ‖q‖ - V y)) :
    (∀ p, effectiveHamiltonian hHV (-p) = effectiveHamiltonian hHV p) ∧
      ∀ p k, IsCellConstant (fun y q => min (φ₂ ‖q‖) (φ₃ ‖q‖) - V y) p k →
        IsCellConstant (fun y q => min (φ₂ ‖q‖) (φ₃ ‖q‖) - V y) (-p) k := by
  obtain ⟨_, _, _, _, _, hφ₁_mono_0, hφ₂_anti_0, hφ₃_mono_0⟩ :=
    twoWells_phi_properties hφ0 hφ2 hφ_mono₁ hφ_mono₂ hφ_anti hφ₁_eq hφ₁_mono hφ₂_eq hφ₂_anti₁
      hφ₂_anti₂ hφ₃_eq hφ₃_mono hφ₃_gt
  have hK_cont : Continuous (fun q : E n => min (φ₂ ‖q‖) (φ₃ ‖q‖)) :=
    (continuous_radial_of_continuousOn hφ₂).min (continuous_radial_of_continuousOn hφ₃)
  have hK_lim : Tendsto (fun q : E n => min (φ₂ ‖q‖) (φ₃ ‖q‖)) (cocompact (E n)) atBot :=
    tendsto_atBot_mono (fun q => min_le_left _ _) (tendsto_radial_atBot hφ₂_lim)
  have hφ₂_cont_r : Continuous (fun q : E n => φ₂ ‖q‖) := continuous_radial_of_continuousOn hφ₂
  have hφ₂_qconc : QuasiconcaveOn ℝ Set.univ (fun q : E n => φ₂ ‖q‖) :=
    quasiconcaveOn_radial_of_antiOn hφ₂_anti_0
  have hφ₂_lim_r : Tendsto (fun q : E n => φ₂ ‖q‖) (cocompact (E n)) atBot :=
    tendsto_radial_atBot hφ₂_lim
  have hH₃_even : ∀ p, effectiveHamiltonian hH₃V (-p) = effectiveHamiltonian hH₃V p := fun p =>
    hH₃V.effectiveHamiltonian_neg_of_quasiconvex
      (fun y => quasiconvexOn_sub_const_radial
        (quasiconvexOn_radial_of_monoOn hφ₃_mono_0.monotoneOn) (V y))
      (fun y q => by simp) p
  have hH₁_even : ∀ p, effectiveHamiltonian hH₁V (-p) = effectiveHamiltonian hH₁V p := fun p =>
    hH₁V.effectiveHamiltonian_neg_of_quasiconvex
      (fun y => quasiconvexOn_sub_const_radial
        (quasiconvexOn_radial_of_monoOn hφ₁_mono_0.monotoneOn) (V y))
      (fun y q => by simp) p
  have hctilde₂_cont : Continuous (fun q : E n => min (φ₂ ‖q‖) (φ 1)) :=
    (continuous_radial_of_continuousOn hφ₂).min continuous_const
  have hctilde₂_lim :
      Tendsto (fun q : E n => min (φ₂ ‖q‖) (φ 1)) (cocompact (E n)) atBot :=
    tendsto_atBot_mono (fun q => min_le_left _ _) (tendsto_radial_atBot hφ₂_lim)
  have hK_even : ∀ p k, IsCellConstant (fun y q => min (φ₂ ‖q‖) (φ₃ ‖q‖) - V y) p k →
      IsCellConstant (fun y q => min (φ₂ ‖q‖) (φ₃ ‖q‖) - V y) (-p) k := by
    intro p k hk
    obtain ⟨c₂, hc₂, -⟩ := existsUnique_isCellConstant_of_antiCoercive hφ₂_cont_r hφ₂_lim_r hV hVp p
    obtain ⟨ctilde₂, hctilde₂, -⟩ :=
      existsUnique_isCellConstant_of_antiCoercive hctilde₂_cont hctilde₂_lim hV hVp p
    have hk_val := (twoWells_K_formulas hφ hφ0 hφ2 hφ_lim hφ_mono₁ hφ_anti hφ₂ hφ₂_eq hφ₂_anti₁
      hφ₂_anti₂ hφ₂_lim hφ₃ hφ₃_eq hφ₃_mono hφ₃_gt hV hVp hy₁ hH₃V p hc₂ hctilde₂ hk).1
    have hc₂_neg : IsCellConstant (fun y q => φ₂ ‖q‖ - V y) (-p) c₂ :=
      isCellConstant_neg_of_quasiconcave_even hφ₂_cont_r hφ₂_qconc (fun q => by simp)
        hφ₂_lim_r hV hVp hc₂
    obtain ⟨k', hk', -⟩ := existsUnique_isCellConstant_of_antiCoercive hK_cont hK_lim hV hVp (-p)
    obtain ⟨ctilde₂', hctilde₂', -⟩ :=
      existsUnique_isCellConstant_of_antiCoercive hctilde₂_cont hctilde₂_lim hV hVp (-p)
    have hk'_val := (twoWells_K_formulas hφ hφ0 hφ2 hφ_lim hφ_mono₁ hφ_anti hφ₂ hφ₂_eq hφ₂_anti₁
      hφ₂_anti₂ hφ₂_lim hφ₃ hφ₃_eq hφ₃_mono hφ₃_gt hV hVp hy₁ hH₃V (-p) hc₂_neg hctilde₂' hk').1
    have hk_eq : k' = k := by rw [hk'_val, hk_val, hH₃_even p]
    rwa [← hk_eq]
  refine ⟨fun p => ?_, hK_even⟩
  obtain ⟨c₂, hc₂, -⟩ := existsUnique_isCellConstant_of_antiCoercive hφ₂_cont_r hφ₂_lim_r hV hVp p
  obtain ⟨k, hk, -⟩ := existsUnique_isCellConstant_of_antiCoercive hK_cont hK_lim hV hVp p
  have hk_neg := hK_even p k hk
  have hc₂_neg : IsCellConstant (fun y q => φ₂ ‖q‖ - V y) (-p) c₂ :=
    isCellConstant_neg_of_quasiconcave_even hφ₂_cont_r hφ₂_qconc (fun q => by simp)
      hφ₂_lim_r hV hVp hc₂
  have hf_p := (effectiveHamiltonian_eq_max_min_of_radial_twoWells hφ hφ0 hφ2 hφ_lim hφ_mono₁
    hφ_mono₂ hφ_anti hφ₁ hφ₁_eq hφ₁_mono hφ₂ hφ₂_eq hφ₂_anti₁ hφ₂_anti₂ hφ₂_lim hφ₃ hφ₃_eq
    hφ₃_mono hφ₃_gt hV hVp hVnn hy₀ hy₁ hHV hH₁V hH₃V p hc₂ hk).1
  have hf_neg := (effectiveHamiltonian_eq_max_min_of_radial_twoWells hφ hφ0 hφ2 hφ_lim hφ_mono₁
    hφ_mono₂ hφ_anti hφ₁ hφ₁_eq hφ₁_mono hφ₂ hφ₂_eq hφ₂_anti₁ hφ₂_anti₂ hφ₂_lim hφ₃ hφ₃_eq
    hφ₃_mono hφ₃_gt hV hVp hVnn hy₀ hy₁ hHV hH₁V hH₃V (-p) hc₂_neg hk_neg).1
  rw [hf_neg, hf_p, hH₁_even p]

end PDEBase.HamiltonJacobi

end
