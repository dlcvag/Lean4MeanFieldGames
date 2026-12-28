/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence
import PDEBase.HamiltonJacobi.CauchyExistenceNoStructure
import PDEBase.HamiltonJacobi.ViscosityOpen
import PDEBase.Spec.HamiltonJacobi.HomogenizationRate

/-!
# Uniform Lipschitz bounds for the solutions of the rate theorems

In Theorems 4.37 and 4.40 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-periodic.tex`, lines 2375–2700) the solutions `u^ε` and `u` are only assumed bounded and
Lipschitz on every strip, with constants that may depend on `ε`. The doubling argument needs
one Lipschitz constant, global in time, for all `ε` (the book's `‖u^ε_t‖ + ‖Du^ε‖ ≤ C`). It is
obtained by identifying `u^ε` and `u` with the Lipschitz solutions constructed on main
(`exists_uniform_lipschitz_solution_oscillating`, `homogenization_cauchy_of_lipschitz_data`),
through a uniqueness statement for solutions that are bounded and Lipschitz on every strip.

## Main declarations

* `PDEBase.HamiltonJacobi.uniqueness_on_strips`
* `PDEBase.HamiltonJacobi.exists_uniform_lipschitz_of_strips`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Truncation in time -/

private lemma isViscositySubsolution_truncate {d : ℕ} {I : Set ℝ} {T : ℝ}
    (hIT : ∀ t ∈ I, t ≤ T) {H : ℝ → Eu d → (Eu d →L[ℝ] ℝ) → ℝ} {u : ℝ × Eu d → ℝ}
    (hu : IsViscositySubsolution I H u) :
    IsViscositySubsolution I H (fun z => u (min z.1 T, z.2)) := by
  intro φ hφ t₀ ht₀ x₀ hmax
  refine hu φ hφ t₀ ht₀ x₀ ?_
  have hat : min t₀ T = t₀ := min_eq_left (hIT t₀ ht₀)
  filter_upwards [hmax, self_mem_nhdsWithin] with p hp hps
  have hp1 : min p.1 T = p.1 := min_eq_left (hIT p.1 hps.1)
  simp only [hp1, hat, Prod.mk.eta] at hp
  exact hp

private lemma isViscositySupersolution_truncate {d : ℕ} {I : Set ℝ} {T : ℝ}
    (hIT : ∀ t ∈ I, t ≤ T) {H : ℝ → Eu d → (Eu d →L[ℝ] ℝ) → ℝ} {u : ℝ × Eu d → ℝ}
    (hu : IsViscositySupersolution I H u) :
    IsViscositySupersolution I H (fun z => u (min z.1 T, z.2)) := by
  intro φ hφ t₀ ht₀ x₀ hmin
  refine hu φ hφ t₀ ht₀ x₀ ?_
  have hat : min t₀ T = t₀ := min_eq_left (hIT t₀ ht₀)
  filter_upwards [hmin, self_mem_nhdsWithin] with p hp hps
  have hp1 : min p.1 T = p.1 := min_eq_left (hIT p.1 hps.1)
  simp only [hp1, hat, Prod.mk.eta] at hp
  exact hp

private lemma strip_data {d : ℕ} {w : ℝ × Eu d → ℝ} (hw : IsBoundedLipschitzOnStrips w) (T : ℝ) :
    ∃ M L : ℝ, 0 ≤ L ∧ (∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)), |w z| ≤ M) ∧
      (∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)), ∀ z' ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)),
        |w z - w z'| ≤ L * dist z z') := by
  obtain ⟨M, L, h⟩ := hw T
  refine ⟨M, max L 0, le_max_right _ _, fun z hz => (h z hz).1, fun z hz z' hz' => ?_⟩
  exact ((h z hz).2 z' hz').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

/-- **Uniqueness on strips**: two viscosity solutions of `∂ₜ u + H(x, Du) = 0` in `(0, ∞) × ℝᵈ`
that are bounded and Lipschitz on every strip and have the same initial value coincide. No
Lipschitz structure of `H` is assumed. -/
theorem uniqueness_on_strips {d : ℕ} {H : Eu d → (Eu d →L[ℝ] ℝ) → ℝ}
    (hHb : ∀ R : ℝ, ∃ M : ℝ, ∀ (x : Eu d) (p : Eu d →L[ℝ] ℝ), ‖p‖ ≤ R → |H x p| ≤ M)
    (hHuc : ∀ R : ℝ, UniformContinuousOn (Function.uncurry H)
      (univ ×ˢ closedBall (0 : Eu d →L[ℝ] ℝ) R))
    {u v : ℝ × Eu d → ℝ} (hu : IsBoundedLipschitzOnStrips u) (hv : IsBoundedLipschitzOnStrips v)
    (hus : IsViscositySolution (Ioi (0 : ℝ)) (fun _ x p => H x p) u)
    (hvs : IsViscositySolution (Ioi (0 : ℝ)) (fun _ x p => H x p) v)
    (hinit : ∀ x, u (0, x) = v (0, x)) :
    ∀ t : ℝ, 0 ≤ t → ∀ x, u (t, x) = v (t, x) := by
  intro t ht x
  set T : ℝ := t + 1 with hTdef
  have hT : 0 < T := by rw [hTdef]; linarith
  obtain ⟨Mu, Lu, hLu0, hMu, hLu⟩ := strip_data hu T
  obtain ⟨Mv, Lv, hLv0, hMv, hLv⟩ := strip_data hv T
  set Λ : ℝ := max Lu Lv with hΛdef
  have hΛ : 0 ≤ Λ := hLu0.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hHb Λ
  have huc := hHuc Λ
  have hsub : ∀ {w : ℝ × Eu d → ℝ},
      IsViscositySolution (Ioi (0 : ℝ)) (fun _ x p => H x p) w →
      IsViscositySubsolution (Ioo (0 : ℝ) T) (fun _ x p => H x p) (fun z => w (min z.1 T, z.2)) ∧
      IsViscositySupersolution (Ioo (0 : ℝ) T) (fun _ x p => H x p)
        (fun z => w (min z.1 T, z.2)) := fun {w} hw =>
    ⟨isViscositySubsolution_truncate (fun t (ht : t ∈ Ioo (0 : ℝ) T) => ht.2.le)
      (isViscositySubsolution_mono isOpen_Ioo Ioo_subset_Ioi_self hw.1),
     isViscositySupersolution_truncate (fun t (ht : t ∈ Ioo (0 : ℝ) T) => ht.2.le)
      (isViscositySupersolution_mono isOpen_Ioo Ioo_subset_Ioi_self hw.2)⟩
  have hmem : ∀ z : ℝ × Eu d, z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)) →
      (min z.1 T, z.2) = z := fun z hz => by
    rw [min_eq_left hz.1.2]
  have hstrip_eq : ∀ (w : ℝ × Eu d → ℝ) (z : ℝ × Eu d),
      z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)) → (fun z => w (min z.1 T, z.2)) z = w z := by
    intro w z hz
    simp only [hmem z hz]
  have hbdd : ∀ (w : ℝ × Eu d → ℝ) (Mw : ℝ),
      (∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)), |w z| ≤ Mw) →
      Bornology.IsBounded ((fun z : ℝ × Eu d => w (min z.1 T, z.2)) ''
        (Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)))) := by
    intro w Mw hw
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := Mw)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, hstrip_eq w z hz]
    exact hw z hz
  have huc' : ∀ (w : ℝ × Eu d → ℝ) (Lw : ℝ), 0 ≤ Lw →
      (∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)), ∀ z' ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)),
        |w z - w z'| ≤ Lw * dist z z') →
      UniformContinuousOn (fun z : ℝ × Eu d => w (min z.1 T, z.2))
        (Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d))) := by
    intro w Lw hLw hw
    have : LipschitzOnWith Lw.toNNReal (fun z : ℝ × Eu d => w (min z.1 T, z.2))
        (Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d))) := by
      refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
      rw [Real.coe_toNNReal _ hLw, Real.dist_eq]
      show |w (min z.1 T, z.2) - w (min z'.1 T, z'.2)| ≤ _
      rw [hmem z hz, hmem z' hz']
      exact hw z hz z' hz'
    exact this.uniformContinuousOn
  have hspace : ∀ (w : ℝ × Eu d → ℝ) (Lw : ℝ),
      (∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)), ∀ z' ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)),
        |w z - w z'| ≤ Lw * dist z z') → Lw ≤ Λ →
      ∀ s : ℝ, 0 ≤ s → ∀ y y' : Eu d,
        |(fun z : ℝ × Eu d => w (min z.1 T, z.2)) (s, y) -
          (fun z : ℝ × Eu d => w (min z.1 T, z.2)) (s, y')| ≤ Λ * ‖y - y'‖ := by
    intro w Lw hw hLwΛ s hs y y'
    have hτ : min s T ∈ Icc (0 : ℝ) T := ⟨le_min hs hT.le, min_le_right _ _⟩
    have h := hw (min s T, y) ⟨hτ, trivial⟩ (min s T, y') ⟨hτ, trivial⟩
    have hd : dist ((min s T, y) : ℝ × Eu d) (min s T, y') = ‖y - y'‖ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_eq_right (norm_nonneg _)
    rw [hd] at h
    exact h.trans (mul_le_mul_of_nonneg_right hLwΛ (norm_nonneg _))
  have hcomp : ∀ {a b : ℝ × Eu d → ℝ} {Ma Mb La Lb : ℝ},
      IsViscositySolution (Ioi (0 : ℝ)) (fun _ x p => H x p) a →
      IsViscositySolution (Ioi (0 : ℝ)) (fun _ x p => H x p) b →
      (∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)), |a z| ≤ Ma) →
      (∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)), |b z| ≤ Mb) →
      0 ≤ La → 0 ≤ Lb → La ≤ Λ → Lb ≤ Λ →
      (∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)), ∀ z' ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)),
        |a z - a z'| ≤ La * dist z z') →
      (∀ z ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)), ∀ z' ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)),
        |b z - b z'| ≤ Lb * dist z z') →
      (∀ y, a (0, y) ≤ b (0, y)) → a (t, x) ≤ b (t, x) := by
    intro a b Ma Mb La Lb ha hb hMa hMb hLa hLb hLaΛ hLbΛ hlipa hlipb hab
    have htx : (t, x) ∈ Icc (0 : ℝ) T ×ˢ (univ : Set (Eu d)) :=
      ⟨⟨ht, by rw [hTdef]; linarith⟩, trivial⟩
    have key := cauchy_comparison_of_lipschitz_solutions hT hΛ hM huc
      (hbdd a Ma hMa) (huc' a La hLa hlipa) (hbdd b Mb hMb) (huc' b Lb hLb hlipb)
      (fun s hs y y' => hspace a La hlipa hLaΛ s hs y y')
      (fun s hs y y' => hspace b Lb hlipb hLbΛ s hs y y')
      (hsub ha).1 (hsub hb).2 (fun y => by
        simp only [min_eq_left hT.le]
        exact hab y) (t, x) htx
    simpa [hstrip_eq a (t, x) htx, hstrip_eq b (t, x) htx] using key
  have hle := hcomp hus hvs hMu hMv hLu0 hLv0 (le_max_left _ _) (le_max_right _ _) hLu hLv
    (fun y => (hinit y).le)
  have hge := hcomp hvs hus hMv hMu hLv0 hLu0 (le_max_right _ _) (le_max_left _ _) hLv hLu
    (fun y => (hinit y).ge)
  exact le_antisymm hle hge

/-- A function that is Lipschitz in space and time on `[0, ∞) × ℝⁿ` with bounded initial values is
bounded and Lipschitz on every strip. -/
theorem isBoundedLipschitzOnStrips_of_lipschitz {d : ℕ} {w : ℝ × Eu d → ℝ} {g : Eu d → ℝ}
    {M₀ L C : ℝ} (hg : ∀ x, |g x| ≤ M₀) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hlip : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu d,
      |w (t, x) - w (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
    (hinit : ∀ x, w (0, x) = g x) : IsBoundedLipschitzOnStrips w := by
  intro T
  refine ⟨M₀ + C * max T 0, L + C, fun z hz => ⟨?_, fun z' hz' => ?_⟩⟩
  · have h := hlip z.1 hz.1.1 0 le_rfl z.2 z.2
    rw [sub_self, norm_zero, mul_zero, zero_add, sub_zero, abs_of_nonneg hz.1.1] at h
    have h2 : |w z| ≤ |w (0, z.2)| + C * z.1 := by
      have := abs_sub_abs_le_abs_sub (w z) (w (0, z.2))
      have e : w z = w (z.1, z.2) := rfl
      rw [e] at this ⊢
      linarith
    have h3 : z.1 ≤ max T 0 := hz.1.2.trans (le_max_left _ _)
    rw [hinit] at h2
    have := hg z.2
    nlinarith
  · have h := hlip z.1 hz.1.1 z'.1 hz'.1.1 z.2 z'.2
    have h1 : ‖z.2 - z'.2‖ ≤ dist z z' := by
      rw [← dist_eq_norm]; exact le_max_right _ _
    have h2 : |z.1 - z'.1| ≤ dist z z' := by
      rw [← Real.dist_eq]; exact le_max_left _ _
    have e : w z = w (z.1, z.2) := rfl
    have e' : w z' = w (z'.1, z'.2) := rfl
    rw [e, e']
    nlinarith [mul_le_mul_of_nonneg_left h1 hL, mul_le_mul_of_nonneg_left h2 hC]

/-! ### The Hamiltonians of the two equations -/

private lemma oscillating_hb {n : ℕ} {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (ε : ℝ) (R : ℝ) :
    ∃ M : ℝ, ∀ (x : Eu n) (p : Eu n →L[ℝ] ℝ), ‖p‖ ≤ R →
      |H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm p)| ≤ M := by
  obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH R
  exact ⟨B, fun x p hp => hB _ _ (by simpa using hp)⟩

private lemma oscillating_huc {n : ℕ} {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (ε : ℝ) (R : ℝ) :
    UniformContinuousOn (Function.uncurry fun (x : Eu n) (p : Eu n →L[ℝ] ℝ) =>
      H (ε⁻¹ • x) ((InnerProductSpace.toDual ℝ (Eu n)).symm p))
      (univ ×ˢ closedBall (0 : Eu n →L[ℝ] ℝ) R) := by
  have h1 := uniformContinuousOn_of_periodic_fst hH.continuous hH.periodic R
  have hg : UniformContinuous (fun z : Eu n × (Eu n →L[ℝ] ℝ) =>
      (ε⁻¹ • z.1, (InnerProductSpace.toDual ℝ (Eu n)).symm z.2)) :=
    ((uniformContinuous_fst).const_smul ε⁻¹).prodMk
      ((InnerProductSpace.toDual ℝ (Eu n)).symm.isometry.uniformContinuous.comp
          uniformContinuous_snd)
  refine h1.comp hg.uniformContinuousOn ?_
  rintro ⟨x, p⟩ ⟨-, hp⟩
  refine ⟨trivial, ?_⟩
  simpa using hp

private lemma effective_hb {n : ℕ} {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (R : ℝ) :
    ∃ M : ℝ, ∀ (_ : Eu n) (p : Eu n →L[ℝ] ℝ), ‖p‖ ≤ R →
      |effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm p)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Eu n) R).exists_bound_of_continuousOn
    hH.continuous_effectiveHamiltonian.continuousOn
  exact ⟨M, fun _ p hp => by simpa using hM _ (by simpa using hp)⟩

private lemma effective_huc {n : ℕ} {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (R : ℝ) :
    UniformContinuousOn (Function.uncurry fun (_ : Eu n) (p : Eu n →L[ℝ] ℝ) =>
      effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm p))
      (univ ×ˢ closedBall (0 : Eu n →L[ℝ] ℝ) R) := by
  have hc : Continuous fun p : Eu n →L[ℝ] ℝ =>
      effectiveHamiltonian hH ((InnerProductSpace.toDual ℝ (Eu n)).symm p) :=
    hH.continuous_effectiveHamiltonian.comp (InnerProductSpace.toDual ℝ (Eu n)).symm.continuous
  have h1 := (isCompact_closedBall (0 : Eu n →L[ℝ] ℝ) R).uniformContinuousOn_of_continuous
    hc.continuousOn
  refine h1.comp uniformContinuous_snd.uniformContinuousOn ?_
  rintro ⟨x, p⟩ ⟨-, hp⟩
  exact hp

/-- **Uniform Lipschitz bounds** for the solutions of Theorems 4.37 and 4.40: there are `L, C ≥ 0`
with `|u^ε(t, x) - u^ε(s, y)| ≤ L ‖x - y‖ + C |t - s|` for all `ε > 0` and `t, s ≥ 0`, and the
same for `u`. -/
theorem exists_uniform_lipschitz_of_strips {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} (hu₀L : LipschitzWith K u₀)
    (hu₀b : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M)
    {uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : ∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) (uE ε))
    (hinit : ∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x)
    (hstrip : ∀ ε : ℝ, 0 < ε → IsBoundedLipschitzOnStrips (uE ε))
    (hu : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x) (hu_strip : IsBoundedLipschitzOnStrips u) :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧
      (∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu n,
        |uE ε (t, x) - uE ε (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : Eu n,
        |u (t, x) - u (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) := by
  obtain ⟨M₀, hM₀⟩ := id hu₀b
  obtain ⟨L₁, C₁, hL₁, hC₁, hex⟩ := exists_uniform_lipschitz_solution_oscillating hH hu₀b hu₀L
  obtain ⟨ū, hū_sol, hū_init, ⟨L₂, C₂, hL₂, hC₂, hū_lip⟩, -⟩ :=
    homogenization_cauchy_of_lipschitz_data hH hu₀b hu₀L
  refine ⟨max L₁ L₂, max C₁ C₂, le_max_of_le_left hL₁, le_max_of_le_left hC₁, ?_, ?_⟩
  · intro ε hε t ht s hs x y
    obtain ⟨w, hw_sol, hw_init, hw_lip⟩ := hex ε hε
    have hw_strip := isBoundedLipschitzOnStrips_of_lipschitz hM₀ hL₁ hC₁ hw_lip hw_init
    have heq := uniqueness_on_strips (oscillating_hb hH ε) (oscillating_huc hH ε)
      (hstrip ε hε) hw_strip (hsol ε hε) hw_sol (fun x => by rw [hinit ε hε, hw_init])
    rw [heq t ht x, heq s hs y]
    refine (hw_lip t ht s hs x y).trans ?_
    gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
  · intro t ht s hs x y
    have hū_strip := isBoundedLipschitzOnStrips_of_lipschitz hM₀ hL₂ hC₂ hū_lip hū_init
    have heq := uniqueness_on_strips (effective_hb hH) (effective_huc hH)
      hu_strip hū_strip hu hū_sol (fun x => by rw [hu_init, hū_init])
    rw [heq t ht x, heq s hs y]
    refine (hū_lip t ht s hs x y).trans ?_
    gcongr
    · exact le_max_right _ _
    · exact le_max_right _ _

end PDEBase.HamiltonJacobi

end
