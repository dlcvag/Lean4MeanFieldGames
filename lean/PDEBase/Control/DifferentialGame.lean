/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.ControlledODE
import PDEBase.Control.ControlledODEExistence
import PDEBase.HamiltonJacobi.IsaacsHamiltonians
import PDEBase.Spec.Control.DifferentialGame

/-!
# Two-Player Zero-Sum Differential Games: Strategies, Values, and Bounds

This file formalizes Section 3.1 (`chapter3-HJ.tex`, lines 28–103), the boundedness and spatial
Lipschitz parts of Proposition 3.9 (`prop:bound upper lower values`, lines 357–428), and
Exercise 35 (lines 510–512) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*.

## Main declarations

* `PDEBase.Control.IsGameData`: Tran's Section 3.1 continuity, boundedness, and Lipschitz
  assumptions on `f`, `h`, `g`.
* `PDEBase.Control.spliceControl`, `PDEBase.Control.measurable_spliceControl`: gluing controls.
* `PDEBase.Control.IsGameTrajectory`, `PDEBase.Control.gameTrajectory`,
  `PDEBase.Control.gameTrajectory_exists_unique`, `PDEBase.Control.gameTrajectory_gronwall`,
  `PDEBase.Control.gameTrajectory_congr_ae`: existence, uniqueness, Gronwall bound, and a.e.
  invariance of game trajectories on `[t, T]` via Chapter 2's controlled ODE.
* `PDEBase.Control.gamePayoff`, `PDEBase.Control.gamePayoff_congr_ae`,
  `PDEBase.Control.abs_gamePayoff_le`: the payoff functional `C_{x,t}(a, b)`.
* `PDEBase.Control.IsNonAnticipating`, `PDEBase.Control.isNonAnticipating_const`,
  `PDEBase.Control.isNonAnticipating_splice`: non-anticipating strategies.
* `PDEBase.Control.lowerGameValue`, `PDEBase.Control.upperGameValue`: Tran's lower value
  `V(t, x) = inf_β sup_a C_{x,t}(a, β[a])` (using player II strategies) and upper value
  `U(t, x) = sup_α inf_b C_{x,t}(α[b], b)` (using player I strategies), with time written first.
* `PDEBase.Control.lowerGameValue_terminal`, `PDEBase.Control.upperGameValue_terminal`:
  terminal values `V(T, x) = U(T, x) = g(x)`.
* `PDEBase.Control.abs_lowerGameValue_le`, `PDEBase.Control.abs_upperGameValue_le`,
  `PDEBase.Control.lowerGameValue_lipschitz_space`,
  `PDEBase.Control.upperGameValue_lipschitz_space`: Proposition 3.9 (bounds and spatial Lipschitz).
* `PDEBase.Control.example_isaacs_minimax_failure`: Exercise 35, an explicit 1D example with
  `H⁻(0, e₀) = 0 ≠ 1 = H⁺(0, e₀)`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Definitions

`IsGameData`, `IsGameTrajectory`, `gameTrajectory`, `gamePayoff`, `IsNonAnticipating`,
`lowerGameValue` and `upperGameValue` are in `PDEBase.Spec.Control.DifferentialGame`. -/

/-! ### Splicing controls -/

/-- Splice two controls `a₁` on `(-∞, s)` and `a₂` on `[s, ∞)`. -/
def spliceControl {A : Type*} (s : ℝ) (a₁ a₂ : ℝ → A) (τ : ℝ) : A :=
  if τ < s then a₁ τ else a₂ τ

/-- Splicing two measurable controls yields a measurable control. -/
theorem measurable_spliceControl {A : Type*} [MeasurableSpace A] {s : ℝ}
    {a₁ a₂ : ℝ → A} (ha₁ : Measurable a₁) (ha₂ : Measurable a₂) :
    Measurable (spliceControl s a₁ a₂) :=
  Measurable.ite measurableSet_Iio ha₁ ha₂

/-! ### Item 1: Controls and trajectory (`chapter3-HJ.tex`, lines 29–56) -/

private lemma exists_gameTrajectory {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C)
    {t T : ℝ} (_htT : t ≤ T) (x : E n)
    {a : ℝ → A} {b : ℝ → B} (ha : Measurable a) (hb : Measurable b) :
    ∃ y, IsGameTrajectory f t T x a b y := by
  let bPair : E n → A × B → E n := fun z p => f z p.1 p.2
  let v : ℝ → A × B := fun τ => (a (t + τ), b (t + τ))
  have hv : Measurable v :=
    (ha.comp (measurable_const.add measurable_id)).prodMk
      (hb.comp (measurable_const.add measurable_id))
  obtain ⟨y₀, hy₀_cont, hy₀_eq, _, _⟩ := controlledODE_exists_unique_lipschitz
    (b := bPair) (C := C) hdata.f_cont
    (fun z p => hdata.f_bound z p.1 p.2)
    (fun z₁ z₂ p => hdata.f_lip z₁ z₂ p.1 p.2) hv x
  let y : ℝ → E n := fun s => y₀ (s - t)
  refine ⟨y, ?_, ?_, ?_⟩
  · exact hy₀_cont.comp (continuous_id.sub continuous_const).continuousOn
      (fun s hs => Set.mem_Ici.mpr (sub_nonneg.mpr hs.1))
  · intro s hs
    have hi0 := intervalIntegrable_controlled_rhs (b := bPair) (C := C) hdata.f_cont
      (fun z p => hdata.f_bound z p.1 p.2) hv hy₀_cont (sub_nonneg.mpr hs.1)
    have htr := hi0.comp_sub_right t
    have heq : (fun τ => bPair (y₀ (τ - t)) (v (τ - t))) = fun τ => f (y τ) (a τ) (b τ) := by
      ext τ; simp [bPair, v, y]
    rw [heq] at htr
    simpa [sub_self] using htr
  · intro s hs
    have h1 := hy₀_eq (s - t) (sub_nonneg.mpr hs.1)
    have htr := intervalIntegral.integral_comp_sub_right
      (fun τ => bPair (y₀ τ) (v τ)) t (a := t) (b := s)
    have heq : (fun τ => bPair (y₀ (τ - t)) (v (τ - t))) = fun τ => f (y τ) (a τ) (b τ) := by
      ext τ; simp [bPair, v, y]
    rw [heq, sub_self] at htr
    dsimp only [y]
    rw [h1, htr]

private lemma isGameTrajectory_gronwall_aux {n : ℕ} {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C)
    {t T : ℝ} (_htT : t ≤ T) {x₁ x₂ : E n} {a : ℝ → A} {b : ℝ → B}
    {y₁ y₂ : ℝ → E n}
    (hy₁ : IsGameTrajectory f t T x₁ a b y₁) (hy₂ : IsGameTrajectory f t T x₂ a b y₂)
    {s : ℝ} (hs : s ∈ Set.Icc t T) :
    ‖y₁ s - y₂ s‖ ≤ Real.exp (C * (s - t)) * ‖x₁ - x₂‖ := by
  let φ : ℝ → ℝ := fun u => ‖y₁ (t + u) - y₂ (t + u)‖
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (T - t)) :=
    ((hy₁.1.comp (continuous_const_add t).continuousOn
        (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)).sub
      (hy₂.1.comp (continuous_const_add t).continuousOn
        (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩))).norm
  have hφ_le : ∀ u ∈ Set.Icc (0 : ℝ) (T - t),
      φ u ≤ ‖x₁ - x₂‖ + C * ∫ τ in (0 : ℝ)..u, φ τ := by
    intro u hu
    have htu : t + u ∈ Set.Icc t T := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hdiff : y₁ (t + u) - y₂ (t + u) =
        (x₁ - x₂) + ∫ τ in t..(t + u), (f (y₁ τ) (a τ) (b τ) - f (y₂ τ) (a τ) (b τ)) := by
      rw [hy₁.2.2 (t + u) htu, hy₂.2.2 (t + u) htu,
        intervalIntegral.integral_sub (hy₁.2.1 (t + u) htu) (hy₂.2.1 (t + u) htu)]
      abel
    have hnorm : φ u ≤ ‖x₁ - x₂‖ +
        ∫ τ in t..(t + u), ‖f (y₁ τ) (a τ) (b τ) - f (y₂ τ) (a τ) (b τ)‖ := by
      dsimp only [φ]
      rw [hdiff]
      exact (norm_add_le _ _).trans
        (add_le_add_right (intervalIntegral.norm_integral_le_integral_norm (by linarith [hu.1])) _)
    have hint1 : IntervalIntegrable
        (fun τ => ‖f (y₁ τ) (a τ) (b τ) - f (y₂ τ) (a τ) (b τ)‖) volume t (t + u) :=
      ((hy₁.2.1 (t + u) htu).sub (hy₂.2.1 (t + u) htu)).norm
    have hint2 : IntervalIntegrable (fun τ => C * ‖y₁ τ - y₂ τ‖) volume t (t + u) := by
      have hc : ContinuousOn (fun τ => C * ‖y₁ τ - y₂ τ‖) (Set.Icc t (t + u)) :=
        continuousOn_const.mul ((hy₁.1.mono (Set.Icc_subset_Icc_right htu.2)).sub
          (hy₂.1.mono (Set.Icc_subset_Icc_right htu.2))).norm
      exact (hc.mono (by rw [Set.uIcc_of_le (by linarith [hu.1])])).intervalIntegrable
    have hmono : (∫ τ in t..(t + u), ‖f (y₁ τ) (a τ) (b τ) - f (y₂ τ) (a τ) (b τ)‖) ≤
        ∫ τ in t..(t + u), C * ‖y₁ τ - y₂ τ‖ :=
      intervalIntegral.integral_mono_on (by linarith [hu.1]) hint1 hint2 fun τ _ =>
        hdata.f_lip (y₁ τ) (y₂ τ) (a τ) (b τ)
    have htr : ∫ τ in t..(t + u), C * ‖y₁ τ - y₂ τ‖ = C * ∫ τ in (0 : ℝ)..u, φ τ := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have := intervalIntegral.integral_comp_add_left (fun r => ‖y₁ r - y₂ r‖) t
        (a := (0 : ℝ)) (b := u)
      simpa [φ] using this.symm
    linarith
  have hgron := AnalysisBase.TimeSpaces.gronwall_integral_le hdata.C_nonneg
    hφ_cont hφ_le (s - t) ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 t⟩
  simpa [φ, add_sub_cancel, mul_comm] using hgron

/-- **Existence and uniqueness of game trajectories** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter3-HJ.tex`, lines 40–57):
under `IsGameData f h g C`, for `t ≤ T`, `x ∈ ℝⁿ`, and measurable controls `a, b`,
`gameTrajectory f t T x a b` is the unique continuous solution on `[t, T]` of the integral
equation `y(s) = x + ∫_t^s f(y(τ), a(τ), b(τ)) dτ`. -/
theorem gameTrajectory_exists_unique {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C)
    {t T : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin n))
    {a : ℝ → A} {b : ℝ → B} (ha : Measurable a) (hb : Measurable b) :
    IsGameTrajectory f t T x a b (gameTrajectory f t T x a b) ∧
      (∀ y, IsGameTrajectory f t T x a b y →
        ∀ s ∈ Set.Icc t T, y s = gameTrajectory f t T x a b s) := by
  have hex := exists_gameTrajectory hdata htT x ha hb
  have hspec : IsGameTrajectory f t T x a b (gameTrajectory f t T x a b) := by
    unfold gameTrajectory
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  refine ⟨hspec, fun y hy s hs => ?_⟩
  have hgr := isGameTrajectory_gronwall_aux hdata htT hy hspec hs
  rw [sub_self, norm_zero, mul_zero] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- Gronwall dependence on initial state for `gameTrajectory`. -/
theorem gameTrajectory_gronwall {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C)
    {t T : ℝ} (htT : t ≤ T) (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    {a : ℝ → A} {b : ℝ → B} (ha : Measurable a) (hb : Measurable b)
    {s : ℝ} (hs : s ∈ Set.Icc t T) :
    ‖gameTrajectory f t T x₁ a b s - gameTrajectory f t T x₂ a b s‖ ≤
      Real.exp (C * (s - t)) * ‖x₁ - x₂‖ :=
  isGameTrajectory_gronwall_aux hdata htT
    (gameTrajectory_exists_unique hdata htT x₁ ha hb).1
    (gameTrajectory_exists_unique hdata htT x₂ ha hb).1 hs

/-- `gameTrajectory` depends on `(a, b)` only up to almost-everywhere equality on `[t, T)`
(Tran, `chapter3-HJ.tex`, line 36). -/
theorem gameTrajectory_congr_ae {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C)
    {t T : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin n))
    {a₁ a₂ : ℝ → A} {b₁ b₂ : ℝ → B}
    (ha₁ : Measurable a₁) (ha₂ : Measurable a₂)
    (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (ha_ae : a₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ico t T)] a₂)
    (hb_ae : b₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ico t T)] b₂) :
    ∀ s ∈ Set.Icc t T, gameTrajectory f t T x a₁ b₁ s = gameTrajectory f t T x a₂ b₂ s := by
  have hy₁ := (gameTrajectory_exists_unique hdata htT x ha₁ hb₁).1
  have huniq₂ := (gameTrajectory_exists_unique hdata htT x ha₂ hb₂).2
  have ha_Ioc : a₁ =ᵐ[volume.restrict (Set.Ioc t T)] a₂ := by
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc] at ha_ae
  have hb_Ioc : b₁ =ᵐ[volume.restrict (Set.Ioc t T)] b₂ := by
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc] at hb_ae
  have hy₁_is_y₂ : IsGameTrajectory f t T x a₂ b₂ (gameTrajectory f t T x a₁ b₁) := by
    refine ⟨hy₁.1, fun s hs => ?_, fun s hs => ?_⟩
    · have ha_s : a₁ =ᵐ[volume.restrict (Set.Ioc t s)] a₂ :=
        ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hs.2) ha_Ioc
      have hb_s : b₁ =ᵐ[volume.restrict (Set.Ioc t s)] b₂ :=
        ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hs.2) hb_Ioc
      have hcongr : (fun τ => f (gameTrajectory f t T x a₁ b₁ τ) (a₁ τ) (b₁ τ)) =ᵐ[
          volume.restrict (Set.Ioc t s)]
          (fun τ => f (gameTrajectory f t T x a₁ b₁ τ) (a₂ τ) (b₂ τ)) := by
        filter_upwards [ha_s, hb_s] with τ hτa hτb
        rw [hτa, hτb]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mp (hy₁.2.1 s hs)).congr_fun_ae
          hcongr)
    · rw [hy₁.2.2 s hs]
      congr 1
      have ha_s : a₁ =ᵐ[volume.restrict (Set.Ioc t s)] a₂ :=
        ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hs.2) ha_Ioc
      have hb_s : b₁ =ᵐ[volume.restrict (Set.Ioc t s)] b₂ :=
        ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right hs.2) hb_Ioc
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp ha_s,
        (ae_restrict_iff' measurableSet_Ioc).mp hb_s] with τ hτa hτb hτ
      rw [hτa hτ, hτb hτ]
  exact huniq₂ (gameTrajectory f t T x a₁ b₁) hy₁_is_y₂

/-! ### Item 2: The payoff functional (`chapter3-HJ.tex`, lines 61–77) -/

private lemma intervalIntegrable_gamePayoff {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C)
    {t T : ℝ} (htT : t ≤ T) (x : E n)
    {a : ℝ → A} {b : ℝ → B} (ha : Measurable a) (hb : Measurable b) :
    IntervalIntegrable (fun s => h (gameTrajectory f t T x a b s) (a s) (b s)) volume t T := by
  have hy := (gameTrajectory_exists_unique hdata htT x ha hb).1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htT]
  have hy_aem : AEMeasurable (gameTrajectory f t T x a b) (volume.restrict (Set.Ioc t T)) :=
    ((hy.1.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable
  have hab_aem : AEMeasurable (fun s => (a s, b s)) (volume.restrict (Set.Ioc t T)) :=
    (ha.prodMk hb).aemeasurable
  have hcomp : AEStronglyMeasurable
      (fun s => h (gameTrajectory f t T x a b s) (a s) (b s)) (volume.restrict (Set.Ioc t T)) :=
    (hdata.h_cont.measurable.comp_aemeasurable (hy_aem.prodMk hab_aem)).aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict (Set.Ioc t T)) := ⟨by simp [Real.volume_Ioc]⟩
  exact Integrable.of_bound hcomp C (Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs]; exact hdata.h_bound _ _ _)

/-- `gamePayoff` depends on `(a, b)` only up to almost-everywhere equality on `[t, T)`
(Tran, `chapter3-HJ.tex`, lines 36, 61). -/
theorem gamePayoff_congr_ae {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C)
    {t T : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin n))
    {a₁ a₂ : ℝ → A} {b₁ b₂ : ℝ → B}
    (ha₁ : Measurable a₁) (ha₂ : Measurable a₂)
    (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
    (ha_ae : a₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ico t T)] a₂)
    (hb_ae : b₁ =ᵐ[MeasureTheory.volume.restrict (Set.Ico t T)] b₂) :
    gamePayoff f h g t T x a₁ b₁ = gamePayoff f h g t T x a₂ b₂ := by
  have hy_eq := gameTrajectory_congr_ae hdata htT x ha₁ ha₂ hb₁ hb₂ ha_ae hb_ae
  have ha_Ioc : a₁ =ᵐ[volume.restrict (Set.Ioc t T)] a₂ := by
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc] at ha_ae
  have hb_Ioc : b₁ =ᵐ[volume.restrict (Set.Ioc t T)] b₂ := by
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc] at hb_ae
  unfold gamePayoff
  dsimp only
  congr 1
  · rw [intervalIntegral.integral_of_le htT, intervalIntegral.integral_of_le htT]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp ha_Ioc,
      (ae_restrict_iff' measurableSet_Ioc).mp hb_Ioc] with s hsa hsb hs
    rw [hy_eq s ⟨hs.1.le, hs.2⟩, hsa hs, hsb hs]
  · rw [hy_eq T ⟨htT, le_rfl⟩]

/-- Uniform bound `|C_{x,t}(a, b)| ≤ C (T - t) + C` on the payoff functional
(Tran, `chapter3-HJ.tex`, line 381). -/
theorem abs_gamePayoff_le {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C)
    {t T : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin n))
    {a : ℝ → A} {b : ℝ → B} (_ha : Measurable a) (_hb : Measurable b) :
    |gamePayoff f h g t T x a b| ≤ C * (T - t) + C := by
  unfold gamePayoff
  have h1 : |∫ s in t..T, h (gameTrajectory f t T x a b s) (a s) (b s)| ≤ C * (T - t) := by
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => h (gameTrajectory f t T x a b s) (a s) (b s)) (a := t) (b := T) (C := C)
      fun s _ => by rw [Real.norm_eq_abs]; exact hdata.h_bound _ _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htT)] at hbnd
    exact hbnd
  have h2 : |g (gameTrajectory f t T x a b T)| ≤ C := hdata.g_bound _
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma gamePayoff_self {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C) (T : ℝ) (x : E n)
    {a : ℝ → A} {b : ℝ → B} (ha : Measurable a) (hb : Measurable b) :
    gamePayoff f h g T T x a b = g x := by
  have hy := (gameTrajectory_exists_unique hdata (le_refl T) x ha hb).1
  have hyT : gameTrajectory f T T x a b T = x := by
    have := hy.2.2 T ⟨le_rfl, le_rfl⟩
    simpa using this
  unfold gamePayoff
  dsimp only
  rw [intervalIntegral.integral_same, zero_add, hyT]

private lemma abs_gamePayoff_sub_le {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C)
    {t T : ℝ} (htT : t ≤ T) (x₁ x₂ : E n)
    {a : ℝ → A} {b : ℝ → B} (ha : Measurable a) (hb : Measurable b) :
    |gamePayoff f h g t T x₁ a b - gamePayoff f h g t T x₂ a b| ≤
      C * (T - t + 1) * Real.exp (C * (T - t)) * ‖x₁ - x₂‖ := by
  have hi₁ := intervalIntegrable_gamePayoff hdata htT x₁ ha hb
  have hi₂ := intervalIntegrable_gamePayoff hdata htT x₂ ha hb
  have hdiff : gamePayoff f h g t T x₁ a b - gamePayoff f h g t T x₂ a b =
      (∫ s in t..T, (h (gameTrajectory f t T x₁ a b s) (a s) (b s) -
          h (gameTrajectory f t T x₂ a b s) (a s) (b s))) +
        (g (gameTrajectory f t T x₁ a b T) - g (gameTrajectory f t T x₂ a b T)) := by
    unfold gamePayoff
    rw [intervalIntegral.integral_sub hi₁ hi₂]
    ring
  rw [hdiff]
  have h1 : |∫ s in t..T, (h (gameTrajectory f t T x₁ a b s) (a s) (b s) -
        h (gameTrajectory f t T x₂ a b s) (a s) (b s))| ≤
      (C * Real.exp (C * (T - t)) * ‖x₁ - x₂‖) * (T - t) := by
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := t) (b := T) (C := C * Real.exp (C * (T - t)) * ‖x₁ - x₂‖)
      (f := fun s => h (gameTrajectory f t T x₁ a b s) (a s) (b s) -
        h (gameTrajectory f t T x₂ a b s) (a s) (b s))
      fun s hs => by
        rw [Set.uIoc_of_le htT] at hs
        rw [Real.norm_eq_abs]
        have hgr := gameTrajectory_gronwall hdata htT x₁ x₂ ha hb ⟨hs.1.le, hs.2⟩
        have hexp : Real.exp (C * (s - t)) ≤ Real.exp (C * (T - t)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 t) hdata.C_nonneg)
        calc |h (gameTrajectory f t T x₁ a b s) (a s) (b s) -
                h (gameTrajectory f t T x₂ a b s) (a s) (b s)|
            ≤ C * ‖gameTrajectory f t T x₁ a b s - gameTrajectory f t T x₂ a b s‖ :=
              hdata.h_lip _ _ _ _
          _ ≤ C * (Real.exp (C * (s - t)) * ‖x₁ - x₂‖) :=
              mul_le_mul_of_nonneg_left hgr hdata.C_nonneg
          _ ≤ C * (Real.exp (C * (T - t)) * ‖x₁ - x₂‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)) hdata.C_nonneg
          _ = C * Real.exp (C * (T - t)) * ‖x₁ - x₂‖ := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htT)] at hbnd
    exact hbnd
  have h2 : |g (gameTrajectory f t T x₁ a b T) - g (gameTrajectory f t T x₂ a b T)| ≤
      C * Real.exp (C * (T - t)) * ‖x₁ - x₂‖ := by
    have hgr := gameTrajectory_gronwall hdata htT x₁ x₂ ha hb ⟨htT, le_rfl⟩
    calc |g (gameTrajectory f t T x₁ a b T) - g (gameTrajectory f t T x₂ a b T)|
        ≤ C * ‖gameTrajectory f t T x₁ a b T - gameTrajectory f t T x₂ a b T‖ := hdata.g_lip _ _
      _ ≤ C * (Real.exp (C * (T - t)) * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left hgr hdata.C_nonneg
      _ = C * Real.exp (C * (T - t)) * ‖x₁ - x₂‖ := by ring
  calc |(∫ s in t..T, (h (gameTrajectory f t T x₁ a b s) (a s) (b s) -
            h (gameTrajectory f t T x₂ a b s) (a s) (b s))) +
          (g (gameTrajectory f t T x₁ a b T) - g (gameTrajectory f t T x₂ a b T))|
      ≤ (C * Real.exp (C * (T - t)) * ‖x₁ - x₂‖) * (T - t) +
          C * Real.exp (C * (T - t)) * ‖x₁ - x₂‖ :=
        (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = C * (T - t + 1) * Real.exp (C * (T - t)) * ‖x₁ - x₂‖ := by ring

/-! ### Item 3: Non-anticipating strategies (`chapter3-HJ.tex`, lines 85–96) -/

/-- Constant maps are non-anticipating strategies (so both strategy sets are nonempty whenever
`A` and `B` are nonempty). -/
theorem isNonAnticipating_const {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (t T : ℝ) (a₀ : A) :
    IsNonAnticipating t T (fun _ : ℝ → B => fun _ : ℝ => a₀) :=
  ⟨fun _ _ => measurable_const, fun _ _ _ _ _ _ _ => EventuallyEq.rfl⟩

/-- Splicing a non-anticipating strategy on `[t, s₀]` with one on `[s₀, T]` yields a
non-anticipating strategy on `[t, T]`. -/
theorem isNonAnticipating_splice {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {t s₀ T : ℝ} (hts : t ≤ s₀) (_hsT : s₀ ≤ T)
    {α₁ α₂ : (ℝ → B) → (ℝ → A)}
    (hα₁ : IsNonAnticipating t s₀ α₁) (hα₂ : IsNonAnticipating s₀ T α₂) :
    IsNonAnticipating t T (fun b => spliceControl s₀ (α₁ b) (α₂ b)) := by
  refine ⟨fun b hb => measurable_spliceControl (hα₁.1 b hb) (hα₂.1 b hb),
    fun b₁ b₂ hb₁ hb₂ s hs hbae => ?_⟩
  rcases le_total s s₀ with hle | hge
  · have h1 := hα₁.2 b₁ b₂ hb₁ hb₂ s ⟨hs.1, hle⟩ hbae
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico] at h1 ⊢
    filter_upwards [h1] with τ hτ hτ_mem
    have hlt : τ < s₀ := lt_of_lt_of_le hτ_mem.2 hle
    simp only [spliceControl, hlt, ↓reduceIte]
    exact hτ hτ_mem
  · have hbae₁ : b₁ =ᵐ[volume.restrict (Set.Ico t s₀)] b₂ :=
      ae_restrict_of_ae_restrict_of_subset (Set.Ico_subset_Ico_right hge) hbae
    have hbae₂ : b₁ =ᵐ[volume.restrict (Set.Ico s₀ s)] b₂ :=
      ae_restrict_of_ae_restrict_of_subset (Set.Ico_subset_Ico_left hts) hbae
    have h1 := hα₁.2 b₁ b₂ hb₁ hb₂ s₀ ⟨hts, le_rfl⟩ hbae₁
    have h2 := hα₂.2 b₁ b₂ hb₁ hb₂ s ⟨hge, hs.2⟩ hbae₂
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico] at h1 h2 ⊢
    filter_upwards [h1, h2] with τ hτ₁ hτ₂ hτ_mem
    by_cases hlt : τ < s₀
    · simp only [spliceControl, hlt, ↓reduceIte]
      exact hτ₁ ⟨hτ_mem.1, hlt⟩
    · simp only [spliceControl, hlt, ↓reduceIte]
      exact hτ₂ ⟨not_lt.mp hlt, hτ_mem.2⟩

/-! ### Item 4: Lower and upper values (`chapter3-HJ.tex`, lines 97–102) -/

private lemma lowerGameValue_inner_nonempty_bdd {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C)
    {t T : ℝ} (htT : t ≤ T) (x : E n)
    {β : (ℝ → A) → (ℝ → B)} (hβ : IsNonAnticipating t T β) :
    let S := {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x a (β a)}
    S.Nonempty ∧ BddAbove S ∧ BddBelow S ∧
      -(C * (T - t) + C) ≤ sSup S ∧ sSup S ≤ C * (T - t) + C := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hne : {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x a (β a)}.Nonempty :=
    ⟨gamePayoff f h g t T x (fun _ => a₀) (β fun _ => a₀),
      fun _ => a₀, measurable_const, rfl⟩
  have hbdd_above : BddAbove {c : ℝ | ∃ a : ℝ → A, Measurable a ∧
      c = gamePayoff f h g t T x a (β a)} := by
    refine ⟨C * (T - t) + C, ?_⟩
    rintro c ⟨a, ha, rfl⟩
    exact (abs_le.mp (abs_gamePayoff_le hdata htT x ha (hβ.1 a ha))).2
  have hbdd_below : BddBelow {c : ℝ | ∃ a : ℝ → A, Measurable a ∧
      c = gamePayoff f h g t T x a (β a)} := by
    refine ⟨-(C * (T - t) + C), ?_⟩
    rintro c ⟨a, ha, rfl⟩
    exact (abs_le.mp (abs_gamePayoff_le hdata htT x ha (hβ.1 a ha))).1
  refine ⟨hne, hbdd_above, hbdd_below, ?_, ?_⟩
  · obtain ⟨c₀, hc₀⟩ := hne
    rcases hc₀ with ⟨a, ha, rfl⟩
    exact ((abs_le.mp (abs_gamePayoff_le hdata htT x ha (hβ.1 a ha))).1).trans
      (le_csSup hbdd_above ⟨a, ha, rfl⟩)
  · exact csSup_le hne fun c ⟨a, ha, hce⟩ => by
      rw [hce]; exact (abs_le.mp (abs_gamePayoff_le hdata htT x ha (hβ.1 a ha))).2

private lemma upperGameValue_inner_nonempty_bdd {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C)
    {t T : ℝ} (htT : t ≤ T) (x : E n)
    {α : (ℝ → B) → (ℝ → A)} (hα : IsNonAnticipating t T α) :
    let S := {c : ℝ | ∃ b : ℝ → B, Measurable b ∧ c = gamePayoff f h g t T x (α b) b}
    S.Nonempty ∧ BddAbove S ∧ BddBelow S ∧
      -(C * (T - t) + C) ≤ sInf S ∧ sInf S ≤ C * (T - t) + C := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have hne : {c : ℝ | ∃ b : ℝ → B, Measurable b ∧ c = gamePayoff f h g t T x (α b) b}.Nonempty :=
    ⟨gamePayoff f h g t T x (α fun _ => b₀) (fun _ => b₀),
      fun _ => b₀, measurable_const, rfl⟩
  have hbdd_above : BddAbove {c : ℝ | ∃ b : ℝ → B, Measurable b ∧
      c = gamePayoff f h g t T x (α b) b} := by
    refine ⟨C * (T - t) + C, ?_⟩
    rintro c ⟨b, hb, rfl⟩
    exact (abs_le.mp (abs_gamePayoff_le hdata htT x (hα.1 b hb) hb)).2
  have hbdd_below : BddBelow {c : ℝ | ∃ b : ℝ → B, Measurable b ∧
      c = gamePayoff f h g t T x (α b) b} := by
    refine ⟨-(C * (T - t) + C), ?_⟩
    rintro c ⟨b, hb, rfl⟩
    exact (abs_le.mp (abs_gamePayoff_le hdata htT x (hα.1 b hb) hb)).1
  refine ⟨hne, hbdd_above, hbdd_below, ?_, ?_⟩
  · exact le_csInf hne fun c ⟨b, hb, hce⟩ => by
      rw [hce]; exact (abs_le.mp (abs_gamePayoff_le hdata htT x (hα.1 b hb) hb)).1
  · obtain ⟨c₀, hc₀⟩ := hne
    rcases hc₀ with ⟨b, hb, rfl⟩
    exact (csInf_le hbdd_below ⟨b, hb, rfl⟩).trans
      (abs_le.mp (abs_gamePayoff_le hdata htT x (hα.1 b hb) hb)).2

/-- Terminal value of the lower value function: `V(T, x) = g(x)`
(Tran, `chapter3-HJ.tex`, lines 97–102). -/
theorem lowerGameValue_terminal {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lowerGameValue f h g T T x = g x := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  unfold lowerGameValue
  have hset : {r : ℝ | ∃ β : (ℝ → A) → (ℝ → B), IsNonAnticipating T T β ∧
      r = sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g T T x a (β a)}} =
      {g x} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      have hinner : {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g T T x a (β a)} =
          {g x} := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact gamePayoff_self hdata T x ha (hβ.1 a ha)
        · rintro rfl
          exact ⟨fun _ => a₀, measurable_const,
            (gamePayoff_self hdata T x measurable_const (hβ.1 _ measurable_const)).symm⟩
      rw [hinner, csSup_singleton]
    · rintro rfl
      refine ⟨fun _ => fun _ => b₀, isNonAnticipating_const T T b₀, ?_⟩
      have hinner :
          {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g T T x a (fun _ => b₀)} =
          {g x} := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact gamePayoff_self hdata T x ha measurable_const
        · rintro rfl
          exact ⟨fun _ => a₀, measurable_const,
            (gamePayoff_self hdata T x measurable_const measurable_const).symm⟩
      rw [hinner, csSup_singleton]
  rw [hset, csInf_singleton]

/-- Terminal value of the upper value function: `U(T, x) = g(x)`
(Tran, `chapter3-HJ.tex`, lines 97–102). -/
theorem upperGameValue_terminal {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hdata : IsGameData f h g C) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    upperGameValue f h g T T x = g x := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  unfold upperGameValue
  have hset : {r : ℝ | ∃ α : (ℝ → B) → (ℝ → A), IsNonAnticipating T T α ∧
      r = sInf {c : ℝ | ∃ b : ℝ → B, Measurable b ∧ c = gamePayoff f h g T T x (α b) b}} =
      {g x} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨α, hα, rfl⟩
      have hinner : {c : ℝ | ∃ b : ℝ → B, Measurable b ∧ c = gamePayoff f h g T T x (α b) b} =
          {g x} := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact gamePayoff_self hdata T x (hα.1 b hb) hb
        · rintro rfl
          exact ⟨fun _ => b₀, measurable_const,
            (gamePayoff_self hdata T x (hα.1 _ measurable_const) measurable_const).symm⟩
      rw [hinner, csInf_singleton]
    · rintro rfl
      refine ⟨fun _ => fun _ => a₀, isNonAnticipating_const T T a₀, ?_⟩
      have hinner :
          {c : ℝ | ∃ b : ℝ → B, Measurable b ∧ c = gamePayoff f h g T T x (fun _ => a₀) b} =
          {g x} := by
        ext c; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨b, hb, rfl⟩; exact gamePayoff_self hdata T x measurable_const hb
        · rintro rfl
          exact ⟨fun _ => b₀, measurable_const,
            (gamePayoff_self hdata T x measurable_const measurable_const).symm⟩
      rw [hinner, csInf_singleton]
  rw [hset, csSup_singleton]

/-! ### Item 5: Proposition 3.9, bounds and spatial Lipschitz (`chapter3-HJ.tex`, lines 357–428) -/

/-- **Proposition 3.9, uniform bound for `V`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `prop:bound upper lower values`, `chapter3-HJ.tex`, lines 357–383):
for `t ∈ [0, T]`, `|V(t, x)| ≤ C (T + 1)`. -/
theorem abs_lowerGameValue_le {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    |lowerGameValue f h g T t x| ≤ C * (T + 1) := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let M := C * (T - t) + C
  have hM_le : M ≤ C * (T + 1) := by dsimp [M]; nlinarith [hdata.C_nonneg]
  unfold lowerGameValue
  let S := {r : ℝ | ∃ β : (ℝ → A) → (ℝ → B), IsNonAnticipating t T β ∧
    r = sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x a (β a)}}
  have hne : S.Nonempty := ⟨_, fun _ => fun _ => b₀, isNonAnticipating_const t T b₀, rfl⟩
  have hlo : -M ≤ sInf S := le_csInf hne fun r ⟨β, hβ, hre⟩ => by
    rw [hre]; exact (lowerGameValue_inner_nonempty_bdd hdata htT x hβ).2.2.2.1
  have hbdd : BddBelow S := ⟨-M, fun r ⟨β, hβ, hre⟩ => by
    rw [hre]; exact (lowerGameValue_inner_nonempty_bdd hdata htT x hβ).2.2.2.1⟩
  have hhi : sInf S ≤ M := by
    obtain ⟨r₀, hr₀⟩ := hne
    rcases hr₀ with ⟨β, hβ, rfl⟩
    exact (csInf_le hbdd ⟨β, hβ, rfl⟩).trans
      (lowerGameValue_inner_nonempty_bdd hdata htT x hβ).2.2.2.2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Proposition 3.9, uniform bound for `U`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `prop:bound upper lower values`, `chapter3-HJ.tex`, lines 357–383):
for `t ∈ [0, T]`, `|U(t, x)| ≤ C (T + 1)`. -/
theorem abs_upperGameValue_le {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin n)) :
    |upperGameValue f h g T t x| ≤ C * (T + 1) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let M := C * (T - t) + C
  have hM_le : M ≤ C * (T + 1) := by dsimp [M]; nlinarith [hdata.C_nonneg]
  unfold upperGameValue
  let S := {r : ℝ | ∃ α : (ℝ → B) → (ℝ → A), IsNonAnticipating t T α ∧
    r = sInf {c : ℝ | ∃ b : ℝ → B, Measurable b ∧ c = gamePayoff f h g t T x (α b) b}}
  have hne : S.Nonempty := ⟨_, fun _ => fun _ => a₀, isNonAnticipating_const t T a₀, rfl⟩
  have hhi : sSup S ≤ M := csSup_le hne fun r ⟨α, hα, hre⟩ => by
    rw [hre]; exact (upperGameValue_inner_nonempty_bdd hdata htT x hα).2.2.2.2
  have hbdd : BddAbove S := ⟨M, fun r ⟨α, hα, hre⟩ => by
    rw [hre]; exact (upperGameValue_inner_nonempty_bdd hdata htT x hα).2.2.2.2⟩
  have hlo : -M ≤ sSup S := by
    obtain ⟨r₀, hr₀⟩ := hne
    rcases hr₀ with ⟨α, hα, rfl⟩
    exact (upperGameValue_inner_nonempty_bdd hdata htT x hα).2.2.2.1.trans
      (le_csSup hbdd ⟨α, hα, rfl⟩)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma lowerGameValue_sub_le {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x₁ x₂ : E n) :
    lowerGameValue f h g T t x₂ - lowerGameValue f h g T t x₁ ≤
      C * (T + 1) * Real.exp (C * T) * ‖x₁ - x₂‖ := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let L : ℝ := C * (T + 1) * Real.exp (C * T)
  have hL_ge : C * (T - t + 1) * Real.exp (C * (T - t)) ≤ L := by
    dsimp [L]
    have h1 : T - t + 1 ≤ T + 1 := by linarith
    have h2 : Real.exp (C * (T - t)) ≤ Real.exp (C * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hdata.C_nonneg)
    have hnn1 : 0 ≤ C * (T - t + 1) := mul_nonneg hdata.C_nonneg (by linarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hdata.C_nonneg) h2
      (Real.exp_pos _).le (mul_nonneg hdata.C_nonneg (by linarith))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Pick ε-optimal strategy β for V(t, x₁)
  let S₁ := {r : ℝ | ∃ β : (ℝ → A) → (ℝ → B), IsNonAnticipating t T β ∧
    r = sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x₁ a (β a)}}
  have hS₁_ne : S₁.Nonempty := ⟨_, fun _ => fun _ => b₀, isNonAnticipating_const t T b₀, rfl⟩
  have hlt : sInf S₁ < lowerGameValue f h g T t x₁ + ε := by
    unfold lowerGameValue; linarith
  obtain ⟨r₁, ⟨β, hβ, rfl⟩, hr₁_lt⟩ := exists_lt_of_csInf_lt hS₁_ne hlt
  -- Compare sup_a C_{x₂,t}(a, β[a]) with sup_a C_{x₁,t}(a, β[a])
  have hinner₁ := lowerGameValue_inner_nonempty_bdd hdata htT x₁ hβ
  have hinner₂ := lowerGameValue_inner_nonempty_bdd hdata htT x₂ hβ
  have hsup_le :
      sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x₂ a (β a)} ≤
      sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x₁ a (β a)} +
        L * ‖x₁ - x₂‖ := by
    refine csSup_le hinner₂.1 ?_
    rintro c ⟨a, ha, rfl⟩
    have hpay := abs_gamePayoff_sub_le hdata htT x₁ x₂ ha (hβ.1 a ha)
    have hdiff_le : gamePayoff f h g t T x₂ a (β a) - gamePayoff f h g t T x₁ a (β a) ≤
        L * ‖x₁ - x₂‖ := by
      have h1 := (abs_le.mp hpay).1
      have h2 := mul_le_mul_of_nonneg_right hL_ge (norm_nonneg (x₁ - x₂))
      linarith
    have hle₁ := le_csSup hinner₁.2.1 ⟨a, ha, rfl⟩
    linarith
  let S₂ := {r : ℝ | ∃ β : (ℝ → A) → (ℝ → B), IsNonAnticipating t T β ∧
    r = sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x₂ a (β a)}}
  have hS₂_bdd : BddBelow S₂ := ⟨-(C * (T - t) + C), fun r ⟨β', hβ', hre⟩ => by
    rw [hre]; exact (lowerGameValue_inner_nonempty_bdd hdata htT x₂ hβ').2.2.2.1⟩
  have hV₂_le : lowerGameValue f h g T t x₂ ≤
      sSup {c : ℝ | ∃ a : ℝ → A, Measurable a ∧ c = gamePayoff f h g t T x₂ a (β a)} :=
    csInf_le hS₂_bdd ⟨β, hβ, rfl⟩
  linarith

/-- **Proposition 3.9, spatial Lipschitz bound for `V`** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, label `prop:bound upper lower values`, `chapter3-HJ.tex`, lines 384–426):
for `t ∈ [0, T]` and `x₁, x₂ ∈ ℝⁿ`, `|V(t, x₁) - V(t, x₂)| ≤ C (T + 1) exp(C T) ‖x₁ - x₂‖`. -/
theorem lowerGameValue_lipschitz_space {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    |lowerGameValue f h g T t x₁ - lowerGameValue f h g T t x₂| ≤
      C * (T + 1) * Real.exp (C * T) * ‖x₁ - x₂‖ := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := lowerGameValue_sub_le hdata ht0 htT x₁ x₂
    linarith
  · have h2 := lowerGameValue_sub_le hdata ht0 htT x₂ x₁
    rw [norm_sub_rev] at h2
    linarith

private lemma upperGameValue_sub_le {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x₁ x₂ : E n) :
    upperGameValue f h g T t x₁ - upperGameValue f h g T t x₂ ≤
      C * (T + 1) * Real.exp (C * T) * ‖x₁ - x₂‖ := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let L : ℝ := C * (T + 1) * Real.exp (C * T)
  have hL_ge : C * (T - t + 1) * Real.exp (C * (T - t)) ≤ L := by
    dsimp [L]
    have h1 : T - t + 1 ≤ T + 1 := by linarith
    have h2 : Real.exp (C * (T - t)) ≤ Real.exp (C * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hdata.C_nonneg)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hdata.C_nonneg) h2
      (Real.exp_pos _).le (mul_nonneg hdata.C_nonneg (by linarith))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let S₁ := {r : ℝ | ∃ α : (ℝ → B) → (ℝ → A), IsNonAnticipating t T α ∧
    r = sInf {c : ℝ | ∃ b : ℝ → B, Measurable b ∧ c = gamePayoff f h g t T x₁ (α b) b}}
  have hS₁_ne : S₁.Nonempty := ⟨_, fun _ => fun _ => a₀, isNonAnticipating_const t T a₀, rfl⟩
  have hlt : upperGameValue f h g T t x₁ - ε < sSup S₁ := by
    unfold upperGameValue; linarith
  obtain ⟨r₁, ⟨α, hα, rfl⟩, hr₁_gt⟩ := exists_lt_of_lt_csSup hS₁_ne hlt
  have hinner₁ := upperGameValue_inner_nonempty_bdd hdata htT x₁ hα
  have hinner₂ := upperGameValue_inner_nonempty_bdd hdata htT x₂ hα
  have hinf_le :
      sInf {c : ℝ | ∃ b : ℝ → B, Measurable b ∧ c = gamePayoff f h g t T x₁ (α b) b} -
        L * ‖x₁ - x₂‖ ≤
      sInf {c : ℝ | ∃ b : ℝ → B, Measurable b ∧ c = gamePayoff f h g t T x₂ (α b) b} := by
    refine le_csInf hinner₂.1 ?_
    rintro c ⟨b, hb, rfl⟩
    have hpay := abs_gamePayoff_sub_le hdata htT x₁ x₂ (hα.1 b hb) hb
    have hdiff_le : gamePayoff f h g t T x₁ (α b) b - gamePayoff f h g t T x₂ (α b) b ≤
        L * ‖x₁ - x₂‖ := by
      have h1 := (abs_le.mp hpay).2
      have h2 := mul_le_mul_of_nonneg_right hL_ge (norm_nonneg (x₁ - x₂))
      linarith
    have hle₁ := csInf_le hinner₁.2.2.1 ⟨b, hb, rfl⟩
    linarith
  let S₂ := {r : ℝ | ∃ α : (ℝ → B) → (ℝ → A), IsNonAnticipating t T α ∧
    r = sInf {c : ℝ | ∃ b : ℝ → B, Measurable b ∧ c = gamePayoff f h g t T x₂ (α b) b}}
  have hS₂_bdd : BddAbove S₂ := ⟨C * (T - t) + C, fun r ⟨α', hα', hre⟩ => by
    rw [hre]; exact (upperGameValue_inner_nonempty_bdd hdata htT x₂ hα').2.2.2.2⟩
  have hU₂_ge :
      sInf {c : ℝ | ∃ b : ℝ → B, Measurable b ∧ c = gamePayoff f h g t T x₂ (α b) b} ≤
      upperGameValue f h g T t x₂ :=
    le_csSup hS₂_bdd ⟨α, hα, rfl⟩
  linarith

/-- **Proposition 3.9, spatial Lipschitz bound for `U`** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, label `prop:bound upper lower values`, `chapter3-HJ.tex`, lines 357–428):
for `t ∈ [0, T]` and `x₁, x₂ ∈ ℝⁿ`, `|U(t, x₁) - U(t, x₂)| ≤ C (T + 1) exp(C T) ‖x₁ - x₂‖`. -/
theorem upperGameValue_lipschitz_space {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
    {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}
    (hdata : IsGameData f h g C)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    |upperGameValue f h g T t x₁ - upperGameValue f h g T t x₂| ≤
      C * (T + 1) * Real.exp (C * T) * ‖x₁ - x₂‖ := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := upperGameValue_sub_le hdata ht0 htT x₂ x₁
    rw [norm_sub_rev] at h1
    linarith
  · exact upperGameValue_sub_le hdata ht0 htT x₁ x₂

/-! ### Item 6: Exercise 35 (`chapter3-HJ.tex`, lines 510–512) -/

/-- **Exercise 35** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, lines 510–512):
an explicit one-dimensional differential game (`A = B = [-1, 1]`, `h = 0`,
`f(x, a, b) = (a - b)² e₀`) in which the Isaacs minimax condition fails:
`H⁻(0, e₀) = 0 ≠ 1 = H⁺(0, e₀)`. -/
theorem example_isaacs_minimax_failure :
    let A := Set.Icc (-1 : ℝ) 1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let f : EuclideanSpace ℝ (Fin 1) → A → A → EuclideanSpace ℝ (Fin 1) :=
      fun _ a b => ((a.1 - b.1) ^ 2) • e₀
    let h : EuclideanSpace ℝ (Fin 1) → A → A → ℝ := fun _ _ _ => 0
    PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian f h 0 e₀ = 0 ∧
      PDEBase.HamiltonJacobi.upperIsaacsHamiltonian f h 0 e₀ = 1 ∧
      PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian f h 0 e₀ ≠
        PDEBase.HamiltonJacobi.upperIsaacsHamiltonian f h 0 e₀ := by
  dsimp only
  let A := Set.Icc (-1 : ℝ) 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 1) → A → A → EuclideanSpace ℝ (Fin 1) :=
    fun _ a b => ((a.1 - b.1) ^ 2) • e₀
  let h : EuclideanSpace ℝ (Fin 1) → A → A → ℝ := fun _ _ _ => 0
  have : Nonempty A := ⟨⟨0, by dsimp [A]; norm_num⟩⟩
  have hinner : ∀ a b : A, inner ℝ (f 0 a b) e₀ + h 0 a b = (a.1 - b.1) ^ 2 := fun a b => by
    simp [f, h, e₀, inner_smul_left]
  have hlow : PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian f h 0 e₀ = 0 := by
    unfold PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian
    have hinf_zero : ∀ a : A, (⨅ b : A, (inner ℝ (f 0 a b) e₀ + h 0 a b)) = 0 := fun a => by
      simp_rw [hinner]
      apply le_antisymm
      · have hbdd : BddBelow (Set.range fun b : A => (a.1 - b.1) ^ 2) :=
          ⟨0, by rintro _ ⟨b, rfl⟩; exact sq_nonneg _⟩
        calc (⨅ b : A, (a.1 - b.1) ^ 2) ≤ (a.1 - a.1) ^ 2 := ciInf_le hbdd a
          _ = 0 := by ring
      · exact le_ciInf fun b => sq_nonneg _
    simp_rw [hinf_zero]
    exact ciSup_const
  have hup : PDEBase.HamiltonJacobi.upperIsaacsHamiltonian f h 0 e₀ = 1 := by
    unfold PDEBase.HamiltonJacobi.upperIsaacsHamiltonian
    simp_rw [hinner]
    have hsup_ge : ∀ b : A, 1 ≤ ⨆ a : A, (a.1 - b.1) ^ 2 := fun b => by
      have hbdd : BddAbove (Set.range fun a : A => (a.1 - b.1) ^ 2) := by
        refine ⟨4, ?_⟩
        rintro _ ⟨a, rfl⟩
        have ha1 := a.2.1; have ha2 := a.2.2
        have hb1 := b.2.1; have hb2 := b.2.2
        nlinarith
      by_cases hb0 : 0 ≤ b.1
      · let a₁ : A := ⟨-1, by dsimp [A]; norm_num⟩
        have hle : (a₁.1 - b.1) ^ 2 ≤ ⨆ a : A, (a.1 - b.1) ^ 2 := le_ciSup hbdd a₁
        have h1 : 1 ≤ (a₁.1 - b.1) ^ 2 := by dsimp [a₁]; nlinarith
        linarith
      · let a₂ : A := ⟨1, by dsimp [A]; norm_num⟩
        have hle : (a₂.1 - b.1) ^ 2 ≤ ⨆ a : A, (a.1 - b.1) ^ 2 := le_ciSup hbdd a₂
        have h1 : 1 ≤ (a₂.1 - b.1) ^ 2 := by dsimp [a₂]; nlinarith
        linarith
    apply le_antisymm
    · have hbdd : BddBelow (Set.range fun b : A => ⨆ a : A, (a.1 - b.1) ^ 2) :=
        ⟨1, by rintro _ ⟨b, rfl⟩; exact hsup_ge b⟩
      let b₀ : A := ⟨0, by dsimp [A]; norm_num⟩
      have h0 : (⨆ a : A, (a.1 - b₀.1) ^ 2) ≤ 1 := by
        refine ciSup_le fun a => ?_
        have ha1 := a.2.1; have ha2 := a.2.2
        dsimp [b₀]; nlinarith
      exact (ciInf_le hbdd b₀).trans h0
    · exact le_ciInf hsup_ge
  exact ⟨hlow, hup, by rw [hlow, hup]; norm_num⟩

end PDEBase.Control
