/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.DifferentialGameDPP
import PDEBase.HamiltonJacobi.TerminalViscosity

/-!
# The values of a differential game solve the Isaacs equations

Section 3.1 of Hung V. Tran, *Hamilton-Jacobi Equations: Theory and Applications*
(`chapter3-HJ.tex`): Theorem 3.4 (statement lines 184-203, proof lines 433-506), the order of the
values `V ≤ U` (line 206) and Corollary 3.6 (lines 218-230).

The book proves Theorem 3.4 for the upper value `U` only. Here the two halves for `U` are proved
as in the book, by contradiction with the dynamic programming principle
(`PDEBase.Control.upperGameValue_dpp`), and the lower value `V` is obtained from `U` by exchanging
the players and negating the payoff.

## Main declarations

* `PDEBase.HamiltonJacobi.upperGameValue_isTerminalViscositySubsolution`,
  `PDEBase.HamiltonJacobi.upperGameValue_isTerminalViscositySupersolution`: the two halves of
  Theorem 3.4 (ii). The subsolution half uses a constant control of player II; the supersolution
  half uses a strategy of player I built from a Borel map `B → A` with finitely many values.
* `PDEBase.HamiltonJacobi.lowerGameValue_isTerminalViscositySubsolution`,
  `PDEBase.HamiltonJacobi.lowerGameValue_isTerminalViscositySupersolution`: the two halves of
  Theorem 3.4 (i).
* `PDEBase.HamiltonJacobi.upperGameValue_isViscositySolution`,
  `PDEBase.HamiltonJacobi.lowerGameValue_isViscositySolution`: existence in Theorem 3.4, with the
  terminal condition, boundedness and uniform continuity.
* `PDEBase.HamiltonJacobi.upperGameValue_unique`, `PDEBase.HamiltonJacobi.lowerGameValue_unique`:
  uniqueness in Theorem 3.4, from the comparison principle for terminal value problems.
* `PDEBase.HamiltonJacobi.lowerGameValue_le_upperGameValue`: `V ≤ U`.
* `PDEBase.HamiltonJacobi.upperGameValue_eq_lowerGameValue_of_minimax`: Corollary 3.6.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology PDEBase.Control
open scoped ContDiff RealInnerProductSpace NNReal Interval

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### The chain rule along a path given by an integral -/

/-- Chain rule for a `C¹` function along a path `s ↦ (s, x₀ + ∫_a^s w)` with `w` bounded and
integrable on `[a, b]`: the path is Lipschitz, hence absolutely continuous, and has derivative `w`
almost everywhere (Lebesgue differentiation), so the fundamental theorem of calculus for absolutely
continuous functions applies. -/
private lemma chain_rule_integral {n : ℕ} {C : ℝ} {φ : ℝ × E n → ℝ} (hφ : ContDiff ℝ 1 φ)
    {w : ℝ → E n} (x₀ : E n) {a b : ℝ} (hab : a ≤ b)
    (hw : IntervalIntegrable w volume a b) (hwC : ∀ s, ‖w s‖ ≤ C) :
    φ (b, x₀ + ∫ τ in a..b, w τ) - φ (a, x₀) =
        ∫ s in a..b, fderiv ℝ φ (s, x₀ + ∫ τ in a..s, w τ) (1, w s) ∧
      IntervalIntegrable (fun s => fderiv ℝ φ (s, x₀ + ∫ τ in a..s, w τ) (1, w s)) volume a b := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hwC a)
  set Y : ℝ → E n := fun s => x₀ + ∫ τ in a..s, w τ with hY
  have hsub : ∀ s ∈ uIcc a b, IntervalIntegrable w volume a s := fun s hs =>
    hw.mono_set (uIcc_subset_uIcc left_mem_uIcc hs)
  have hYlip : ∀ s ∈ uIcc a b, ∀ s' ∈ uIcc a b, ‖Y s - Y s'‖ ≤ C * |s - s'| := by
    intro s hs s' hs'
    have h1 : Y s - Y s' = ∫ τ in s'..s, w τ := by
      simp only [hY]
      rw [add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hsub s hs) (hsub s' hs')]
    rw [h1]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ => hwC τ
  set K : ℝ≥0 := Real.toNNReal (max 1 C) with hK
  have hKc : (K : ℝ) = max 1 C := Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _))
  have hpath : LipschitzOnWith K (fun s => ((s, Y s) : ℝ × E n)) (uIcc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_
    rw [Prod.dist_eq, hKc]
    simp only [dist_eq_norm]
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
    · exact (hYlip s hs s' hs').trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have hYa : Y a = x₀ := by simp [hY]
  obtain ⟨L, hL⟩ := hφ.contDiffOn.exists_lipschitzOnWith
    (s := Metric.closedBall ((a, x₀) : ℝ × E n) (K * (b - a))) one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hmaps : MapsTo (fun s => ((s, Y s) : ℝ × E n)) (uIcc a b)
      (Metric.closedBall ((a, x₀) : ℝ × E n) (K * (b - a))) := by
    intro s hs
    have h1 := hpath.dist_le_mul s hs a left_mem_uIcc
    rw [Metric.mem_closedBall]
    have hd : dist s a ≤ b - a := by
      rw [uIcc_of_le hab] at hs
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]
    have h2 : dist ((s, Y s) : ℝ × E n) (a, x₀) ≤ K * dist s a := by
      simpa only [hYa] using h1
    exact h2.trans (mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg K))
  have hΦ : LipschitzOnWith (L * K) (fun s => φ (s, Y s)) (uIcc a b) := hL.comp hpath hmaps
  have hAC : AbsolutelyContinuousOnInterval (fun s => φ (s, Y s)) a b :=
    hΦ.absolutelyContinuousOnInterval
  have hderiv : ∀ᵐ s, s ∈ Ι a b →
      deriv (fun s => φ (s, Y s)) s = fderiv ℝ φ (s, Y s) (1, w s) := by
    filter_upwards [hw.ae_hasDerivAt_integral] with s hs hsI
    have hsI' : s ∈ uIcc a b := uIoc_subset_uIcc hsI
    have hY' : HasDerivAt Y (w s) s := (hs hsI' a left_mem_uIcc).const_add x₀
    have hp : HasDerivAt (fun s => ((s, Y s) : ℝ × E n)) ((1 : ℝ), w s) s :=
      (hasDerivAt_id' s).prodMk hY'
    exact ((hφ.differentiable one_ne_zero (s, Y s)).hasFDerivAt.comp_hasDerivAt s hp).deriv
  have hftc := hAC.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hderiv] at hftc
  refine ⟨?_, ?_⟩
  · simp only [hYa] at hftc
    exact hftc.symm
  · refine hAC.intervalIntegrable_deriv.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hderiv] with s hs hsI using hs hsI

/-! ### Game trajectories: bounds, chain rule and integrability -/

section Trajectory

variable {n : ℕ} {A B : Type*}
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} {C : ℝ}

/-- A game trajectory moves at speed at most `C`. -/
private lemma norm_traj_sub_le (hdata : IsGameData f h g C) {t T : ℝ} {x : E n}
    {a : ℝ → A} {b : ℝ → B} {y : ℝ → E n} (hy : IsGameTrajectory f t T x a b y) {s : ℝ}
    (hs : s ∈ Icc t T) : ‖y s - x‖ ≤ C * (s - t) := by
  have h1 := hy.2.2 s hs
  have h2 : y s - x = ∫ τ in t..s, f (y τ) (a τ) (b τ) := by
    rw [h1, add_sub_cancel_left]
  rw [h2]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s) (C := C)
    (f := fun τ => f (y τ) (a τ) (b τ)) fun τ _ => hdata.f_bound _ _ _
  rwa [abs_of_nonneg (sub_nonneg.mpr hs.1)] at h3

/-- The chain rule for a `C¹` function along a game trajectory on `[t, t + σ]`. -/
private lemma chain_rule_traj (hdata : IsGameData f h g C) {t T σ : ℝ} (hσ : 0 ≤ σ)
    (htσ : t + σ ≤ T) {x : E n} {a : ℝ → A} {b : ℝ → B} {y : ℝ → E n}
    (hy : IsGameTrajectory f t T x a b y) {φ : ℝ × E n → ℝ} (hφ : ContDiff ℝ 1 φ) :
    φ (t + σ, y (t + σ)) - φ (t, x) =
        ∫ s in t..t + σ, fderiv ℝ φ (s, y s) (1, f (y s) (a s) (b s)) ∧
      IntervalIntegrable (fun s => fderiv ℝ φ (s, y s) (1, f (y s) (a s) (b s))) volume
        t (t + σ) := by
  have hmem : ∀ s ∈ Icc t (t + σ), s ∈ Icc t T := fun s hs => ⟨hs.1, hs.2.trans htσ⟩
  have hI : IntervalIntegrable (fun τ => f (y τ) (a τ) (b τ)) volume t (t + σ) :=
    hy.2.1 (t + σ) ⟨by linarith, htσ⟩
  obtain ⟨h1, h2⟩ := chain_rule_integral (C := C) hφ (w := fun τ => f (y τ) (a τ) (b τ)) x
    (by linarith : t ≤ t + σ) hI (fun τ => hdata.f_bound _ _ _)
  beta_reduce at h1 h2
  have hyeq : ∀ s ∈ Icc t (t + σ), x + ∫ τ in t..s, f (y τ) (a τ) (b τ) = y s :=
    fun s hs => (hy.2.2 s (hmem s hs)).symm
  have hcongr : EqOn
      (fun s => fderiv ℝ φ (s, x + ∫ τ in t..s, f (y τ) (a τ) (b τ)) (1, f (y s) (a s) (b s)))
      (fun s => fderiv ℝ φ (s, y s) (1, f (y s) (a s) (b s))) (uIcc t (t + σ)) := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    simp only [hyeq s hs]
  rw [hyeq (t + σ) ⟨by linarith, le_rfl⟩] at h1
  refine ⟨h1.trans (intervalIntegral.integral_congr hcongr), ?_⟩
  exact (intervalIntegrable_congr (hcongr.mono uIoc_subset_uIcc)).mp h2

/-- The running payoff along a game trajectory is integrable. -/
private lemma intervalIntegrable_h_traj (hdata : IsGameData f h g C) {t T t' : ℝ} (htt' : t ≤ t')
    (ht'T : t' ≤ T) {x : E n} {a : ℝ → A} {b : ℝ → B} (ha : Measurable a) (hb : Measurable b)
    {y : ℝ → E n} (hy : IsGameTrajectory f t T x a b y) :
    IntervalIntegrable (fun s => h (y s) (a s) (b s)) volume t t' := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htt']
  have hy_aem : AEMeasurable y (volume.restrict (Ioc t t')) :=
    ((hy.1.mono (fun s hs => ⟨hs.1.le, hs.2.trans ht'T⟩ : Ioc t t' ⊆ Icc t T)).aestronglyMeasurable
      measurableSet_Ioc).aemeasurable
  have hab_aem : AEMeasurable (fun s => (a s, b s)) (volume.restrict (Ioc t t')) :=
    (ha.prodMk hb).aemeasurable
  have hcomp : AEStronglyMeasurable (fun s => h (y s) (a s) (b s))
      (volume.restrict (Ioc t t')) :=
    (hdata.h_cont.measurable.comp_aemeasurable (hy_aem.prodMk hab_aem)).aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict (Ioc t t')) := ⟨by simp [Real.volume_Ioc]⟩
  exact Integrable.of_bound hcomp C (Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs]; exact hdata.h_bound _ _ _)

/-- The term inside the dynamic programming principle of `U` is bounded. -/
private lemma abs_dpp_term_le [Nonempty A] [Nonempty B] (hdata : IsGameData f h g C)
    {t σ T : ℝ} (ht0 : 0 ≤ t) (hσ : 0 < σ) (htσ : t + σ ≤ T) (x : E n) (a : ℝ → A)
    (b : ℝ → B) :
    |(∫ s in t..t + σ, h (gameTrajectory f t T x a b s) (a s) (b s)) +
        upperGameValue f h g T (t + σ) (gameTrajectory f t T x a b (t + σ))| ≤
      C * σ + C * (T + 1) := by
  have h1 : |∫ s in t..t + σ, h (gameTrajectory f t T x a b s) (a s) (b s)| ≤ C * σ := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + σ) (C := C)
      (f := fun s => h (gameTrajectory f t T x a b s) (a s) (b s)) fun s _ => by
        rw [Real.norm_eq_abs]; exact hdata.h_bound _ _ _
    rwa [Real.norm_eq_abs, show t + σ - t = σ by ring, abs_of_pos hσ] at h3
  exact (abs_add_le _ _).trans
    (add_le_add h1 (abs_upperGameValue_le hdata (by linarith) htσ _))

/-- If, for every strategy of player I, some control of player II keeps the dynamic programming
expression below `K`, then `U ≤ K`. -/
private lemma upperGameValue_le_of_dpp [Nonempty A] [Nonempty B] (hdata : IsGameData f h g C)
    {t σ T : ℝ} (ht0 : 0 ≤ t) (hσ : 0 < σ) (htσ : t + σ ≤ T) (x : E n) {K : ℝ}
    (hK : ∀ α : (ℝ → B) → (ℝ → A), IsNonAnticipating t T α →
      ∃ b : ℝ → B, Measurable b ∧
        (∫ s in t..t + σ, h (gameTrajectory f t T x (α b) b s) (α b s) (b s)) +
          upperGameValue f h g T (t + σ) (gameTrajectory f t T x (α b) b (t + σ)) ≤ K) :
    upperGameValue f h g T t x ≤ K := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  rw [upperGameValue_dpp hdata ht0 hσ htσ x]
  refine csSup_le ⟨_, fun _ => fun _ => a₀, isNonAnticipating_const t T a₀, rfl⟩ ?_
  rintro r ⟨α, hα, rfl⟩
  obtain ⟨b, hb, hbK⟩ := hK α hα
  refine le_trans (csInf_le ⟨-(C * σ + C * (T + 1)), ?_⟩ ⟨b, hb, rfl⟩) hbK
  rintro c ⟨b', hb', rfl⟩
  exact (abs_le.mp (abs_dpp_term_le hdata ht0 hσ htσ x (α b') b')).1

/-- If some strategy of player I keeps the dynamic programming expression above `K` against every
control of player II, then `K ≤ U`. -/
private lemma le_upperGameValue_of_dpp [Nonempty A] [Nonempty B] (hdata : IsGameData f h g C)
    {t σ T : ℝ} (ht0 : 0 ≤ t) (hσ : 0 < σ) (htσ : t + σ ≤ T) (x : E n) {K : ℝ}
    (hK : ∃ α : (ℝ → B) → (ℝ → A), IsNonAnticipating t T α ∧
      ∀ b : ℝ → B, Measurable b →
        K ≤ (∫ s in t..t + σ, h (gameTrajectory f t T x (α b) b s) (α b s) (b s)) +
          upperGameValue f h g T (t + σ) (gameTrajectory f t T x (α b) b (t + σ))) :
    K ≤ upperGameValue f h g T t x := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  obtain ⟨α, hα, hK⟩ := hK
  rw [upperGameValue_dpp hdata ht0 hσ htσ x]
  have hbb : ∀ α' : (ℝ → B) → (ℝ → A), BddBelow {c : ℝ | ∃ b : ℝ → B, Measurable b ∧
      c = (∫ s in t..t + σ, h (gameTrajectory f t T x (α' b) b s) (α' b s) (b s)) +
        upperGameValue f h g T (t + σ) (gameTrajectory f t T x (α' b) b (t + σ))} := fun α' =>
    ⟨-(C * σ + C * (T + 1)), by
      rintro c ⟨b', hb', rfl⟩
      exact (abs_le.mp (abs_dpp_term_le hdata ht0 hσ htσ x (α' b') b')).1⟩
  have hbdd : BddAbove {r : ℝ | ∃ α' : (ℝ → B) → (ℝ → A), IsNonAnticipating t T α' ∧
      r = sInf {c : ℝ | ∃ b : ℝ → B, Measurable b ∧
        c = (∫ s in t..t + σ, h (gameTrajectory f t T x (α' b) b s) (α' b s) (b s)) +
          upperGameValue f h g T (t + σ) (gameTrajectory f t T x (α' b) b (t + σ))}} :=
    ⟨C * σ + C * (T + 1), by
      rintro r ⟨α', hα', rfl⟩
      exact (csInf_le (hbb α') ⟨fun _ => b₀, measurable_const, rfl⟩).trans
        (abs_le.mp (abs_dpp_term_le hdata ht0 hσ htσ x (α' fun _ => b₀) fun _ => b₀)).2⟩
  refine le_trans ?_ (le_csSup hbdd ⟨α, hα, rfl⟩)
  exact le_csInf ⟨_, fun _ => b₀, measurable_const, rfl⟩ (by rintro c ⟨b, hb, rfl⟩; exact hK b hb)

end Trajectory

/-! ### The integrand of the argument -/

/-- The integrand in the proofs of the two halves of Theorem 3.4: the running payoff plus the
derivative of the test function `φ` in the direction `(1, f)` of the motion. -/
private def gameIntegrand {n : ℕ} {A B : Type*} (f : E n → A → B → E n) (h : E n → A → B → ℝ)
    (φ : ℝ × E n → ℝ) (z : ℝ × E n) (a : A) (b : B) : ℝ :=
  h z.2 a b + fderiv ℝ φ z (1, f z.2 a b)

private lemma continuous_gameIntegrand {n : ℕ} {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : E n → A → B → E n} {h : E n → A → B → ℝ} {φ : ℝ × E n → ℝ}
    (hf : Continuous (fun p : E n × (A × B) => f p.1 p.2.1 p.2.2))
    (hh : Continuous (fun p : E n × (A × B) => h p.1 p.2.1 p.2.2)) (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun q : (ℝ × E n) × (A × B) => gameIntegrand f h φ q.1 q.2.1 q.2.2) := by
  have hq : Continuous (fun q : (ℝ × E n) × (A × B) => (q.1.2, q.2)) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hD : Continuous (fun z : ℝ × E n => fderiv ℝ φ z) := hφ.continuous_fderiv one_ne_zero
  exact (hh.comp hq).add ((hD.comp continuous_fst).clm_apply
    (continuous_const.prodMk (hf.comp hq)))

/-- At the point of touching, the integrand is the sum of `φ_t` and the Hamiltonian expression. -/
private lemma gameIntegrand_eq {n : ℕ} {A B : Type*} (f : E n → A → B → E n)
    (h : E n → A → B → ℝ) (φ : ℝ × E n → ℝ) (t₀ : ℝ) (x₀ : E n) (a : A) (b : B) :
    gameIntegrand f h φ (t₀, x₀) a b =
      fderiv ℝ φ (t₀, x₀) (1, 0) +
        (inner ℝ (f x₀ a b) ((InnerProductSpace.toDual ℝ (E n)).symm
          ((fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (E n)))) + h x₀ a b) := by
  have hv : ((1 : ℝ), f x₀ a b) = ((1 : ℝ), (0 : E n)) + ((0 : ℝ), f x₀ a b) := by simp
  have hi : inner ℝ (f x₀ a b) ((InnerProductSpace.toDual ℝ (E n)).symm
      ((fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (E n)))) =
      fderiv ℝ φ (t₀, x₀) (0, f x₀ a b) := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    simp
  simp only [gameIntegrand]
  rw [hv, map_add, hi]
  ring

/-! ### A Borel selection taking finitely many values -/

/-- A map into `A` that is constant `a i` on the part of `B` first covered by the open set `N i`
(`i ∈ s`, `s` finite) is Borel measurable. -/
private lemma exists_measurable_selection {B A ι : Type*} [TopologicalSpace B] [MeasurableSpace B]
    [OpensMeasurableSpace B] [MeasurableSpace A] [Nonempty A] (s : Finset ι) (N : ι → Set B)
    (hN : ∀ i, IsOpen (N i)) (a : ι → A) :
    ∃ sel : B → A, Measurable sel ∧
      ∀ b, (∃ i ∈ s, b ∈ N i) → ∃ i ∈ s, b ∈ N i ∧ sel b = a i := by
  classical
  refine Finset.induction_on s ⟨fun _ => Classical.arbitrary A, measurable_const, by simp⟩ ?_
  intro j s hj ih
  obtain ⟨sel, hsel, hprop⟩ := ih
  refine ⟨fun b => if b ∈ N j then a j else sel b, ?_, ?_⟩
  · exact Measurable.ite (hN j).measurableSet measurable_const hsel
  · rintro b ⟨i, hi, hbi⟩
    by_cases hbj : b ∈ N j
    · exact ⟨j, Finset.mem_insert_self j s, hbj, by simp [hbj]⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · exact absurd hbi hbj
      · obtain ⟨i', hi', hbi', hsi'⟩ := hprop b ⟨i, his, hbi⟩
        exact ⟨i', Finset.mem_insert_of_mem hi', hbi', by simp [hbj, hsi']⟩

/-! ### The upper value is a terminal-value viscosity solution (Theorem 3.4, `U`) -/

section UpperHalves

variable {n : ℕ} {A B : Type*}
  [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
  {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}

/-- **Theorem 3.4, `U` is a viscosity subsolution** (Tran, *Hamilton-Jacobi Equations: Theory and
Applications*, `chapter3-HJ.tex`, statement lines 184-203, proof lines 433-478).

The upper value `U` is a terminal-value viscosity subsolution, in the sense of Definition 3.1, of
`U_t + H⁺(x, DU) = 0` on `(0, T) × ℝⁿ`. -/
theorem upperGameValue_isTerminalViscositySubsolution (hdata : IsGameData f h g C) :
    IsTerminalViscositySubsolution (Set.Ioo 0 T)
      (fun _ x p => upperIsaacsHamiltonian f h x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
      (fun z => upperGameValue f h g T z.1 z.2) := by
  intro φ hφ t₀ ht₀ x₀ hmax
  by_contra hneg
  obtain ⟨q₀, hq₀⟩ : ∃ q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      q = (fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = fderiv ℝ φ (t₀, x₀) (1, 0) := ⟨_, rfl⟩
  obtain ⟨H₀, hH₀⟩ : ∃ H : ℝ, H = upperIsaacsHamiltonian f h x₀
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q₀) := ⟨_, rfl⟩
  have hneg' : c₀ + H₀ < 0 := by
    rw [hc₀, hH₀, hq₀]; exact not_le.mp hneg
  have heq : ∀ (a : A) (b : B), gameIntegrand f h φ (t₀, x₀) a b =
      c₀ + (inner ℝ (f x₀ a b)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q₀) + h x₀ a b) := by
    intro a b
    rw [hc₀, hq₀]
    exact gameIntegrand_eq f h φ t₀ x₀ a b
  have hC := hdata.C_nonneg
  obtain ⟨b₀, -, hb₀⟩ := (upperIsaacsHamiltonian_attained hdata.f_cont hdata.h_cont x₀
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q₀)).2
  have hbound : ∀ a : A, gameIntegrand f h φ (t₀, x₀) a b₀ ≤ c₀ + H₀ := by
    intro a
    have hcont : Continuous (fun a' : A => inner ℝ (f x₀ a' b₀)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q₀) + h x₀ a' b₀) := by
      have h1 : Continuous (fun a' : A => f x₀ a' b₀) :=
        hdata.f_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      have h2 : Continuous (fun a' : A => h x₀ a' b₀) :=
        hdata.h_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      exact (h1.inner continuous_const).add h2
    have h3 : inner ℝ (f x₀ a b₀)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q₀) + h x₀ a b₀ ≤
        ⨆ a' : A, (inner ℝ (f x₀ a' b₀)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q₀) + h x₀ a' b₀) :=
      le_ciSup (isCompact_range hcont).bddAbove a
    rw [heq]
    linarith [hb₀, hH₀]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = -(c₀ + H₀) / 2 := ⟨_, rfl⟩
  have hθpos : 0 < θ := by rw [hθ]; linarith
  have hev1 : ∀ᶠ z in 𝓝 ((t₀, x₀) : ℝ × EuclideanSpace ℝ (Fin n)),
      ∀ a : A, gameIntegrand f h φ z a b₀ < -θ := by
    have := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := ((t₀, x₀) : ℝ × EuclideanSpace ℝ (Fin n)))
      (P := fun z a => gameIntegrand f h φ z a b₀ < -θ) (fun a _ => by
        have hc : Continuous (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × A =>
            gameIntegrand f h φ q.1 q.2 b₀) :=
          (continuous_gameIntegrand hdata.f_cont hdata.h_cont hφ).comp
            (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
        have hlt : gameIntegrand f h φ (t₀, x₀) a b₀ < -θ := by
          have := hbound a
          linarith
        exact hc.continuousAt.eventually_mem (Iio_mem_nhds hlt))
    exact this.mono fun z hz a => hz a (mem_univ a)
  have hev2 : ∀ᶠ z in 𝓝 ((t₀, x₀) : ℝ × EuclideanSpace ℝ (Fin n)),
      upperGameValue f h g T z.1 z.2 - φ z ≤ upperGameValue f h g T t₀ x₀ - φ (t₀, x₀) := hmax
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = min (T - t₀) (ε / (2 * (C + 1))) := ⟨_, rfl⟩
  have hσpos : 0 < σ := by
    rw [hσdef]
    exact lt_min (by linarith [ht₀.2]) (div_pos hε (by linarith))
  have hσ1 : σ ≤ T - t₀ := by rw [hσdef]; exact min_le_left _ _
  have hσ2 : σ ≤ ε / (2 * (C + 1)) := by rw [hσdef]; exact min_le_right _ _
  have hσ3 : σ * (2 * (C + 1)) ≤ ε := (le_div_iff₀ (by linarith)).mp hσ2
  have hσT : t₀ + σ ≤ T := by linarith
  have hσε : σ < ε := by nlinarith [mul_nonneg hσpos.le hC]
  have hCσε : C * σ < ε := by nlinarith [mul_nonneg hσpos.le hC]
  have ht₀T : t₀ ≤ T := ht₀.2.le
  have key : ∀ a : ℝ → A, Measurable a →
      (∫ s in t₀..t₀ + σ, h (gameTrajectory f t₀ T x₀ a (fun _ => b₀) s) (a s) b₀) +
        upperGameValue f h g T (t₀ + σ)
          (gameTrajectory f t₀ T x₀ a (fun _ => b₀) (t₀ + σ)) ≤
        upperGameValue f h g T t₀ x₀ - θ * σ := by
    intro a ha
    have htraj := (gameTrajectory_exists_unique hdata ht₀T x₀ ha
      (measurable_const : Measurable fun _ : ℝ => b₀)).1
    set y := gameTrajectory f t₀ T x₀ a (fun _ => b₀) with hy
    have hdist : ∀ s ∈ Icc t₀ (t₀ + σ),
        dist ((s, y s) : ℝ × EuclideanSpace ℝ (Fin n)) (t₀, x₀) < ε := by
      intro s hs
      have e1 : dist s t₀ ≤ σ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1] : (0 : ℝ) ≤ s - t₀)]
        linarith [hs.2]
      have e2 : dist (y s) x₀ ≤ C * σ := by
        rw [dist_eq_norm]
        calc ‖y s - x₀‖ ≤ C * (s - t₀) := norm_traj_sub_le hdata htraj ⟨hs.1, hs.2.trans hσT⟩
          _ ≤ C * σ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hC
      rw [Prod.dist_eq]
      exact max_lt (lt_of_le_of_lt e1 hσε) (lt_of_le_of_lt e2 hCσε)
    obtain ⟨hc1, hc2⟩ : (φ (t₀ + σ, y (t₀ + σ)) - φ (t₀, x₀) =
        ∫ s in t₀..t₀ + σ, fderiv ℝ φ (s, y s) (1, f (y s) (a s) b₀)) ∧
        IntervalIntegrable (fun s => fderiv ℝ φ (s, y s) (1, f (y s) (a s) b₀)) volume
          t₀ (t₀ + σ) := chain_rule_traj hdata hσpos.le hσT htraj hφ
    have hint_h : IntervalIntegrable (fun s => h (y s) (a s) b₀) volume t₀ (t₀ + σ) :=
      intervalIntegrable_h_traj hdata (by linarith) hσT ha measurable_const htraj
    have hpt : ∀ s ∈ Icc t₀ (t₀ + σ),
        h (y s) (a s) b₀ + fderiv ℝ φ (s, y s) (1, f (y s) (a s) b₀) ≤ -θ := fun s hs =>
      ((hball (hdist s hs)).1 (a s)).le
    have hsum := intervalIntegral.integral_mono_on (by linarith : t₀ ≤ t₀ + σ)
      (hint_h.add hc2)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => -θ) volume t₀ (t₀ + σ)) hpt
    rw [intervalIntegral.integral_add hint_h hc2, ← hc1] at hsum
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hsum
    have hz₁ : upperGameValue f h g T (t₀ + σ) (y (t₀ + σ)) - φ (t₀ + σ, y (t₀ + σ)) ≤
        upperGameValue f h g T t₀ x₀ - φ (t₀, x₀) :=
      (hball (hdist (t₀ + σ) ⟨by linarith, le_rfl⟩)).2
    nlinarith
  have hle : upperGameValue f h g T t₀ x₀ ≤ upperGameValue f h g T t₀ x₀ - θ * σ :=
    upperGameValue_le_of_dpp hdata ht₀.1.le hσpos hσT x₀ fun α hα =>
      ⟨fun _ => b₀, measurable_const, key (α fun _ => b₀) (hα.1 _ measurable_const)⟩
  nlinarith [mul_pos hθpos hσpos]

/-- **Theorem 3.4, `U` is a viscosity supersolution** (Tran, *Hamilton-Jacobi Equations: Theory
and Applications*, `chapter3-HJ.tex`, statement lines 184-203, proof lines 479-506).

The upper value `U` is a terminal-value viscosity supersolution, in the sense of Definition 3.1,
of `U_t + H⁺(x, DU) = 0` on `(0, T) × ℝⁿ`. The strategy of player I that the proof needs is the
composition of a control of player II with a Borel map `B → A` taking finitely many values. -/
theorem upperGameValue_isTerminalViscositySupersolution (hdata : IsGameData f h g C) :
    IsTerminalViscositySupersolution (Set.Ioo 0 T)
      (fun _ x p => upperIsaacsHamiltonian f h x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
      (fun z => upperGameValue f h g T z.1 z.2) := by
  intro φ hφ t₀ ht₀ x₀ hmin
  by_contra hneg
  obtain ⟨q₀, hq₀⟩ : ∃ q : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      q = (fderiv ℝ φ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = fderiv ℝ φ (t₀, x₀) (1, 0) := ⟨_, rfl⟩
  obtain ⟨H₀, hH₀⟩ : ∃ H : ℝ, H = upperIsaacsHamiltonian f h x₀
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q₀) := ⟨_, rfl⟩
  have hneg' : 0 < c₀ + H₀ := by
    rw [hc₀, hH₀, hq₀]; exact not_le.mp hneg
  have heq : ∀ (a : A) (b : B), gameIntegrand f h φ (t₀, x₀) a b =
      c₀ + (inner ℝ (f x₀ a b)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q₀) + h x₀ a b) := by
    intro a b
    rw [hc₀, hq₀]
    exact gameIntegrand_eq f h φ t₀ x₀ a b
  have hC := hdata.C_nonneg
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (c₀ + H₀) / 3 := ⟨_, rfl⟩
  have hθpos : 0 < θ := by rw [hθ]; linarith
  -- for each `b`, an `a` that works at the point of touching
  have hex : ∀ b : B, ∃ a : A, 2 * θ < gameIntegrand f h φ (t₀, x₀) a b := by
    intro b
    obtain ⟨b₁, hb₁min, hb₁⟩ := (upperIsaacsHamiltonian_attained hdata.f_cont hdata.h_cont x₀
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q₀)).2
    have h1 : H₀ ≤ ⨆ a : A, (inner ℝ (f x₀ a b)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q₀) + h x₀ a b) := by
      rw [hH₀, hb₁]; exact hb₁min b
    have h2 : 2 * θ - c₀ < ⨆ a : A, (inner ℝ (f x₀ a b)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q₀) + h x₀ a b) := by
      linarith
    obtain ⟨a, ha⟩ := exists_lt_of_lt_ciSup h2
    exact ⟨a, by rw [heq]; linarith⟩
  choose a₀ ha₀ using hex
  -- continuity: the choice persists for nearby `b` and nearby `(t, x)`
  have hW : ∀ b : B, ∃ U ∈ 𝓝 ((t₀, x₀) : ℝ × EuclideanSpace ℝ (Fin n)), ∃ N ∈ 𝓝 b,
      ∀ z ∈ U, ∀ b' ∈ N, θ < gameIntegrand f h φ z (a₀ b) b' := by
    intro b
    have hc : Continuous (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × B =>
        gameIntegrand f h φ q.1 (a₀ b) q.2) :=
      (continuous_gameIntegrand hdata.f_cont hdata.h_cont hφ).comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have hmem : {q : (ℝ × EuclideanSpace ℝ (Fin n)) × B |
        θ < gameIntegrand f h φ q.1 (a₀ b) q.2} ∈
        𝓝 (((t₀, x₀), b) : (ℝ × EuclideanSpace ℝ (Fin n)) × B) :=
      (isOpen_lt continuous_const hc).mem_nhds (by
        show θ < gameIntegrand f h φ (t₀, x₀) (a₀ b) b
        linarith [ha₀ b])
    obtain ⟨U, hU, N, hN, hUN⟩ := mem_nhds_prod_iff.mp hmem
    exact ⟨U, hU, N, hN, fun z hz b' hb' => hUN (mk_mem_prod hz hb')⟩
  choose U hU N hN hUN using hW
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun b : B => interior (N b))
    (fun _ => isOpen_interior)
    (fun b _ => mem_iUnion.mpr ⟨b, mem_interior_iff_mem_nhds.mpr (hN b)⟩)
  obtain ⟨sel, hsel, hselP⟩ := exists_measurable_selection s (fun b => interior (N b))
    (fun _ => isOpen_interior) a₀
  have hnhds : (⋂ i ∈ s, U i) ∈ 𝓝 ((t₀, x₀) : ℝ × EuclideanSpace ℝ (Fin n)) :=
    (Filter.biInter_finset_mem s).mpr fun i _ => hU i
  have hgood : ∀ z ∈ ⋂ i ∈ s, U i, ∀ b' : B, θ < gameIntegrand f h φ z (sel b') b' := by
    intro z hz b'
    obtain ⟨i, hi, hb'⟩ := mem_iUnion₂.mp (hs (mem_univ b'))
    obtain ⟨i', hi', hbi', hsi'⟩ := hselP b' ⟨i, hi, hb'⟩
    rw [hsi']
    exact hUN i' z (mem_iInter₂.mp hz i' hi') b' (interior_subset hbi')
  have hα : IsNonAnticipating t₀ T (fun (b : ℝ → B) (r : ℝ) => sel (b r)) :=
    ⟨fun b hb => hsel.comp hb, fun b₁ b₂ _ _ r _ hae => hae.fun_comp sel⟩
  have hev1 : ∀ᶠ z in 𝓝 ((t₀, x₀) : ℝ × EuclideanSpace ℝ (Fin n)), z ∈ ⋂ i ∈ s, U i := hnhds
  have hev2 : ∀ᶠ z in 𝓝 ((t₀, x₀) : ℝ × EuclideanSpace ℝ (Fin n)),
      upperGameValue f h g T t₀ x₀ - φ (t₀, x₀) ≤ upperGameValue f h g T z.1 z.2 - φ z := hmin
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = min (T - t₀) (ε / (2 * (C + 1))) := ⟨_, rfl⟩
  have hσpos : 0 < σ := by
    rw [hσdef]
    exact lt_min (by linarith [ht₀.2]) (div_pos hε (by linarith))
  have hσ1 : σ ≤ T - t₀ := by rw [hσdef]; exact min_le_left _ _
  have hσ2 : σ ≤ ε / (2 * (C + 1)) := by rw [hσdef]; exact min_le_right _ _
  have hσ3 : σ * (2 * (C + 1)) ≤ ε := (le_div_iff₀ (by linarith)).mp hσ2
  have hσT : t₀ + σ ≤ T := by linarith
  have hσε : σ < ε := by nlinarith [mul_nonneg hσpos.le hC]
  have hCσε : C * σ < ε := by nlinarith [mul_nonneg hσpos.le hC]
  have ht₀T : t₀ ≤ T := ht₀.2.le
  have key : ∀ b : ℝ → B, Measurable b →
      upperGameValue f h g T t₀ x₀ + θ * σ ≤
        (∫ s in t₀..t₀ + σ, h (gameTrajectory f t₀ T x₀ (fun r => sel (b r)) b s)
          (sel (b s)) (b s)) +
        upperGameValue f h g T (t₀ + σ)
          (gameTrajectory f t₀ T x₀ (fun r => sel (b r)) b (t₀ + σ)) := by
    intro b hb
    have ha : Measurable fun r => sel (b r) := hsel.comp hb
    have htraj := (gameTrajectory_exists_unique hdata ht₀T x₀ ha hb).1
    set y := gameTrajectory f t₀ T x₀ (fun r => sel (b r)) b with hy
    have hdist : ∀ s ∈ Icc t₀ (t₀ + σ),
        dist ((s, y s) : ℝ × EuclideanSpace ℝ (Fin n)) (t₀, x₀) < ε := by
      intro s hs
      have e1 : dist s t₀ ≤ σ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1] : (0 : ℝ) ≤ s - t₀)]
        linarith [hs.2]
      have e2 : dist (y s) x₀ ≤ C * σ := by
        rw [dist_eq_norm]
        calc ‖y s - x₀‖ ≤ C * (s - t₀) := norm_traj_sub_le hdata htraj ⟨hs.1, hs.2.trans hσT⟩
          _ ≤ C * σ := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hC
      rw [Prod.dist_eq]
      exact max_lt (lt_of_le_of_lt e1 hσε) (lt_of_le_of_lt e2 hCσε)
    obtain ⟨hc1, hc2⟩ : (φ (t₀ + σ, y (t₀ + σ)) - φ (t₀, x₀) =
        ∫ s in t₀..t₀ + σ, fderiv ℝ φ (s, y s) (1, f (y s) (sel (b s)) (b s))) ∧
        IntervalIntegrable (fun s => fderiv ℝ φ (s, y s) (1, f (y s) (sel (b s)) (b s)))
          volume t₀ (t₀ + σ) := chain_rule_traj hdata hσpos.le hσT htraj hφ
    have hint_h : IntervalIntegrable (fun s => h (y s) (sel (b s)) (b s)) volume t₀ (t₀ + σ) :=
      intervalIntegrable_h_traj hdata (by linarith) hσT ha hb htraj
    have hpt : ∀ s ∈ Icc t₀ (t₀ + σ),
        θ ≤ h (y s) (sel (b s)) (b s) +
          fderiv ℝ φ (s, y s) (1, f (y s) (sel (b s)) (b s)) := fun s hs =>
      (hgood (s, y s) (hball (hdist s hs)).1 (b s)).le
    have hsum := intervalIntegral.integral_mono_on (by linarith : t₀ ≤ t₀ + σ)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => θ) volume t₀ (t₀ + σ))
      (hint_h.add hc2) hpt
    rw [intervalIntegral.integral_add hint_h hc2, ← hc1] at hsum
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hsum
    have hz₁ : upperGameValue f h g T t₀ x₀ - φ (t₀, x₀) ≤
        upperGameValue f h g T (t₀ + σ) (y (t₀ + σ)) - φ (t₀ + σ, y (t₀ + σ)) :=
      (hball (hdist (t₀ + σ) ⟨by linarith, le_rfl⟩)).2
    nlinarith
  have hge : upperGameValue f h g T t₀ x₀ + θ * σ ≤ upperGameValue f h g T t₀ x₀ :=
    le_upperGameValue_of_dpp hdata ht₀.1.le hσpos hσT x₀ ⟨_, hα, key⟩
  nlinarith [mul_pos hθpos hσpos]

end UpperHalves

/-! ### Exchanging the players and negating the payoff -/

/-- The lower value is minus the upper value of the game with the players exchanged and the
payoff negated (the exchange applied twice to `lowerGameValue_swap`). -/
private lemma lowerGameValue_eq_neg_upper {n : ℕ} {A B : Type*}
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    {f : E n → A → B → E n} {h : E n → A → B → ℝ} {g : E n → ℝ} (T t : ℝ) (x : E n) :
    lowerGameValue f h g T t x =
      -upperGameValue (fun x b a => f x a b) (fun x b a => -h x a b) (fun x => -g x) T t x := by
  have key := lowerGameValue_swap (f := fun x b a => f x a b) (h := fun x b a => -h x a b)
    (g := fun x => -g x) T t x
  simpa only [neg_neg] using key

private lemma real_neg_iSup {ι : Sort*} (u : ι → ℝ) : -(⨆ i, u i) = ⨅ i, -u i := by
  have h1 : -(Set.range fun i => -u i) = Set.range u := by
    ext r
    simp only [Set.mem_neg, Set.mem_range]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, by linarith⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by linarith⟩
  show -sSup (Set.range u) = sInf (Set.range fun i => -u i)
  rw [Real.sInf_def, h1]

private lemma real_neg_iInf {ι : Sort*} (u : ι → ℝ) : -(⨅ i, u i) = ⨆ i, -u i := by
  have := real_neg_iSup (fun i => -u i)
  simp only [neg_neg] at this
  rw [← this, neg_neg]

/-- `H⁻(x, p) = -H⁺'(x, -p)`, where `H⁺'` is the upper Hamiltonian of the game with the players
exchanged and the payoff negated. -/
private lemma lowerIsaacs_eq_neg_upperIsaacs_swap {n : ℕ} {A B : Type*}
    (f : E n → A → B → E n) (h : E n → A → B → ℝ) (x p : E n) :
    lowerIsaacsHamiltonian f h x p =
      -upperIsaacsHamiltonian (fun x b a => f x a b) (fun x b a => -h x a b) x (-p) := by
  unfold lowerIsaacsHamiltonian upperIsaacsHamiltonian
  rw [real_neg_iInf]
  refine iSup_congr fun a => ?_
  beta_reduce
  rw [real_neg_iSup]
  refine iInf_congr fun b => ?_
  rw [inner_neg_right]
  ring

/-! ### Negation and viscosity solutions -/

private lemma isTerminalViscositySubsolution_neg {d : ℕ} {I : Set ℝ}
    {H₁ H₂ : ℝ → E d → (E d →L[ℝ] ℝ) → ℝ} (hH : ∀ t x p, H₁ t x p = -H₂ t x (-p))
    {w : ℝ × E d → ℝ} (hw : IsTerminalViscositySupersolution I H₂ w) :
    IsTerminalViscositySubsolution I H₁ (fun z => -w z) := by
  intro φ hφ t₀ ht₀ x₀ hmax
  have hmin : IsLocalMin (fun p => w p - (fun z => -φ z) p) (t₀, x₀) := by
    unfold IsLocalMax IsMaxFilter at hmax
    unfold IsLocalMin IsMinFilter
    filter_upwards [hmax] with z hz
    linarith
  have h1 := hw (fun z => -φ z) hφ.neg t₀ ht₀ x₀ hmin
  rw [fderiv_fun_neg, ContinuousLinearMap.neg_comp] at h1
  have e : (-fderiv ℝ φ (t₀, x₀)) (1, 0) = -(fderiv ℝ φ (t₀, x₀) (1, 0)) := rfl
  rw [e] at h1
  rw [hH]
  linarith

private lemma isTerminalViscositySupersolution_neg {d : ℕ} {I : Set ℝ}
    {H₁ H₂ : ℝ → E d → (E d →L[ℝ] ℝ) → ℝ} (hH : ∀ t x p, H₁ t x p = -H₂ t x (-p))
    {w : ℝ × E d → ℝ} (hw : IsTerminalViscositySubsolution I H₂ w) :
    IsTerminalViscositySupersolution I H₁ (fun z => -w z) := by
  intro φ hφ t₀ ht₀ x₀ hmin
  have hmax : IsLocalMax (fun p => w p - (fun z => -φ z) p) (t₀, x₀) := by
    unfold IsLocalMin IsMinFilter at hmin
    unfold IsLocalMax IsMaxFilter
    filter_upwards [hmin] with z hz
    linarith
  have h1 := hw (fun z => -φ z) hφ.neg t₀ ht₀ x₀ hmax
  rw [fderiv_fun_neg, ContinuousLinearMap.neg_comp] at h1
  have e : (-fderiv ℝ φ (t₀, x₀)) (1, 0) = -(fderiv ℝ φ (t₀, x₀) (1, 0)) := rfl
  rw [e] at h1
  rw [hH]
  linarith

private lemma isTerminalViscositySubsolution_mono {d : ℕ} {I : Set ℝ}
    {H₁ H₂ : ℝ → E d → (E d →L[ℝ] ℝ) → ℝ} (hle : ∀ t x p, H₁ t x p ≤ H₂ t x p)
    {u : ℝ × E d → ℝ} (hu : IsTerminalViscositySubsolution I H₁ u) :
    IsTerminalViscositySubsolution I H₂ u := fun φ hφ t₀ ht₀ x₀ hmax =>
  (hu φ hφ t₀ ht₀ x₀ hmax).trans (add_le_add_right (hle _ _ _) _)

private lemma isTerminalViscositySupersolution_mono {d : ℕ} {I : Set ℝ}
    {H₁ H₂ : ℝ → E d → (E d →L[ℝ] ℝ) → ℝ} (hle : ∀ t x p, H₁ t x p ≤ H₂ t x p)
    {u : ℝ × E d → ℝ} (hu : IsTerminalViscositySupersolution I H₂ u) :
    IsTerminalViscositySupersolution I H₁ u := fun φ hφ t₀ ht₀ x₀ hmin =>
  (add_le_add_right (hle _ _ _) _).trans (hu φ hφ t₀ ht₀ x₀ hmin)

/-! ### The lower value, and bounds -/

section Values

variable {n : ℕ} {A B : Type*}
  [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
  {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}

/-- **Theorem 3.4, `V` is a viscosity subsolution** (Tran, *Hamilton-Jacobi Equations: Theory and
Applications*, `chapter3-HJ.tex`, statement lines 184-203; the book proves only the assertion for
`U`).

The lower value `V` is a terminal-value viscosity subsolution, in the sense of Definition 3.1, of
`V_t + H⁻(x, DV) = 0` on `(0, T) × ℝⁿ`. The proof exchanges the players and negates the payoff, so
that `V` is minus the upper value of the new game, and `V` is a subsolution because that upper
value is a supersolution. -/
theorem lowerGameValue_isTerminalViscositySubsolution (hdata : IsGameData f h g C) :
    IsTerminalViscositySubsolution (Set.Ioo 0 T)
      (fun _ x p => lowerIsaacsHamiltonian f h x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
      (fun z => lowerGameValue f h g T z.1 z.2) := by
  have hU := upperGameValue_isTerminalViscositySupersolution (T := T) (isGameData_swap hdata)
  have hneg := isTerminalViscositySubsolution_neg
    (H₁ := fun _ x p => lowerIsaacsHamiltonian f h x
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
    (fun t x p => by
      show lowerIsaacsHamiltonian f h x
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p) =
        -upperIsaacsHamiltonian (fun x b a => f x a b) (fun x b a => -h x a b) x
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (-p))
      rw [map_neg, lowerIsaacs_eq_neg_upperIsaacs_swap f h x]) hU
  have e : (fun z : ℝ × EuclideanSpace ℝ (Fin n) => lowerGameValue f h g T z.1 z.2) =
      fun z => -upperGameValue (fun x b a => f x a b) (fun x b a => -h x a b)
        (fun x => -g x) T z.1 z.2 :=
    funext fun z => lowerGameValue_eq_neg_upper T z.1 z.2
  rw [e]
  exact hneg

/-- **Theorem 3.4, `V` is a viscosity supersolution** (Tran, *Hamilton-Jacobi Equations: Theory
and Applications*, `chapter3-HJ.tex`, statement lines 184-203; the book proves only the assertion
for `U`).

The lower value `V` is a terminal-value viscosity supersolution, in the sense of Definition 3.1,
of `V_t + H⁻(x, DV) = 0` on `(0, T) × ℝⁿ`: it is minus the upper value of the game with the
players exchanged and the payoff negated, and that upper value is a subsolution. -/
theorem lowerGameValue_isTerminalViscositySupersolution (hdata : IsGameData f h g C) :
    IsTerminalViscositySupersolution (Set.Ioo 0 T)
      (fun _ x p => lowerIsaacsHamiltonian f h x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
      (fun z => lowerGameValue f h g T z.1 z.2) := by
  have hU := upperGameValue_isTerminalViscositySubsolution (T := T) (isGameData_swap hdata)
  have hneg := isTerminalViscositySupersolution_neg
    (H₁ := fun _ x p => lowerIsaacsHamiltonian f h x
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
    (fun t x p => by
      show lowerIsaacsHamiltonian f h x
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p) =
        -upperIsaacsHamiltonian (fun x b a => f x a b) (fun x b a => -h x a b) x
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (-p))
      rw [map_neg, lowerIsaacs_eq_neg_upperIsaacs_swap f h x]) hU
  have e : (fun z : ℝ × EuclideanSpace ℝ (Fin n) => lowerGameValue f h g T z.1 z.2) =
      fun z => -upperGameValue (fun x b a => f x a b) (fun x b a => -h x a b)
        (fun x => -g x) T z.1 z.2 :=
    funext fun z => lowerGameValue_eq_neg_upper T z.1 z.2
  rw [e]
  exact hneg

end Values

/-! ### Boundedness and uniform continuity -/

private lemma uniformContinuousOn_of_lipschitz {n : ℕ} {u : ℝ × E n → ℝ} {S : Set (ℝ × E n)}
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hu : ∀ z ∈ S, ∀ z' ∈ S, |u z - u z'| ≤ K₁ * |z.1 - z'.1| + K₂ * ‖z.2 - z'.2‖) :
    UniformContinuousOn u S := by
  have hL : LipschitzOnWith (Real.toNNReal (K₁ + K₂)) u S := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
    rw [Real.coe_toNNReal _ (add_nonneg hK₁ hK₂)]
    simp only [dist_eq_norm, Real.norm_eq_abs]
    have h1 : |z.1 - z'.1| ≤ max |z.1 - z'.1| ‖z.2 - z'.2‖ := le_max_left _ _
    have h2 : ‖z.2 - z'.2‖ ≤ max |z.1 - z'.1| ‖z.2 - z'.2‖ := le_max_right _ _
    calc |u z - u z'| ≤ K₁ * |z.1 - z'.1| + K₂ * ‖z.2 - z'.2‖ := hu z hz z' hz'
      _ ≤ K₁ * max |z.1 - z'.1| ‖z.2 - z'.2‖ + K₂ * max |z.1 - z'.1| ‖z.2 - z'.2‖ := by
        gcongr
      _ = (K₁ + K₂) * max |z.1 - z'.1| ‖z.2 - z'.2‖ := by ring
  exact hL.uniformContinuousOn

section Final

variable {n : ℕ} {A B : Type*}
  [MetricSpace A] [CompactSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A]
  [MetricSpace B] [CompactSpace B] [Nonempty B] [MeasurableSpace B] [BorelSpace B]
  {f : EuclideanSpace ℝ (Fin n) → A → B → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin n) → A → B → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {C T : ℝ}

private lemma upperGameValue_bounded (hdata : IsGameData f h g C) :
    Bornology.IsBounded ((fun z : ℝ × EuclideanSpace ℝ (Fin n) => upperGameValue f h g T z.1 z.2) ''
      (Set.Icc 0 T ×ˢ Set.univ)) := by
  refine (Metric.isBounded_Icc (-(C * (T + 1))) (C * (T + 1))).subset ?_
  rintro _ ⟨z, ⟨hz1, -⟩, rfl⟩
  exact abs_le.mp (abs_upperGameValue_le hdata hz1.1 hz1.2 z.2)

private lemma lowerGameValue_bounded (hdata : IsGameData f h g C) :
    Bornology.IsBounded ((fun z : ℝ × EuclideanSpace ℝ (Fin n) => lowerGameValue f h g T z.1 z.2) ''
      (Set.Icc 0 T ×ˢ Set.univ)) := by
  refine (Metric.isBounded_Icc (-(C * (T + 1))) (C * (T + 1))).subset ?_
  rintro _ ⟨z, ⟨hz1, -⟩, rfl⟩
  exact abs_le.mp (abs_lowerGameValue_le hdata hz1.1 hz1.2 z.2)

private lemma lipschitz_constants_nonneg (hdata : IsGameData f h g C) (hT : 0 < T) :
    0 ≤ C * (1 + C * (T + 1) * Real.exp (C * T)) ∧ 0 ≤ C * (T + 1) * Real.exp (C * T) := by
  have hC := hdata.C_nonneg
  have h2 : 0 ≤ C * (T + 1) * Real.exp (C * T) :=
    mul_nonneg (mul_nonneg hC (by linarith)) (Real.exp_pos _).le
  exact ⟨mul_nonneg hC (add_nonneg zero_le_one h2), h2⟩

private lemma upperGameValue_uniformContinuousOn (hdata : IsGameData f h g C) (hT : 0 < T) :
    UniformContinuousOn
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) => upperGameValue f h g T z.1 z.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  obtain ⟨h1, h2⟩ := lipschitz_constants_nonneg hdata hT
  refine uniformContinuousOn_of_lipschitz h1 h2 ?_
  rintro z ⟨hz, -⟩ z' ⟨hz', -⟩
  exact upperGameValue_lipschitz hdata hz.1 hz.2 hz'.1 hz'.2 z.2 z'.2

private lemma lowerGameValue_uniformContinuousOn (hdata : IsGameData f h g C) (hT : 0 < T) :
    UniformContinuousOn
      (fun z : ℝ × EuclideanSpace ℝ (Fin n) => lowerGameValue f h g T z.1 z.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  obtain ⟨h1, h2⟩ := lipschitz_constants_nonneg hdata hT
  refine uniformContinuousOn_of_lipschitz h1 h2 ?_
  rintro z ⟨hz, -⟩ z' ⟨hz', -⟩
  exact lowerGameValue_lipschitz hdata hz.1 hz.2 hz'.1 hz'.2 z.2 z'.2

/-- **Theorem 3.4 (ii), existence** (Tran, *Hamilton-Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 184-203, proof lines 433-506).

For `T > 0`, the upper value `U` is a bounded, uniformly continuous terminal-value viscosity
solution, in the sense of Definition 3.1, of `U_t + H⁺(x, DU) = 0` on `(0, T) × ℝⁿ`, and
`U(T, ·) = g`. -/
theorem upperGameValue_isViscositySolution (hdata : IsGameData f h g C) (hT : 0 < T) :
    IsTerminalViscositySolution (Set.Ioo 0 T)
        (fun _ x p => upperIsaacsHamiltonian f h x
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
        (fun z => upperGameValue f h g T z.1 z.2) ∧
      (∀ x, upperGameValue f h g T T x = g x) ∧
      Bornology.IsBounded
        ((fun z : ℝ × EuclideanSpace ℝ (Fin n) => upperGameValue f h g T z.1 z.2) ''
          (Set.Icc 0 T ×ˢ Set.univ)) ∧
      UniformContinuousOn
        (fun z : ℝ × EuclideanSpace ℝ (Fin n) => upperGameValue f h g T z.1 z.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
  ⟨⟨upperGameValue_isTerminalViscositySubsolution hdata,
      upperGameValue_isTerminalViscositySupersolution hdata⟩,
    upperGameValue_terminal hdata T, upperGameValue_bounded hdata,
    upperGameValue_uniformContinuousOn hdata hT⟩

/-- **Theorem 3.4 (i), existence** (Tran, *Hamilton-Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 184-203; the book proves only the assertion for `U`).

For `T > 0`, the lower value `V` is a bounded, uniformly continuous terminal-value viscosity
solution, in the sense of Definition 3.1, of `V_t + H⁻(x, DV) = 0` on `(0, T) × ℝⁿ`, and
`V(T, ·) = g`. -/
theorem lowerGameValue_isViscositySolution (hdata : IsGameData f h g C) (hT : 0 < T) :
    IsTerminalViscositySolution (Set.Ioo 0 T)
        (fun _ x p => lowerIsaacsHamiltonian f h x
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
        (fun z => lowerGameValue f h g T z.1 z.2) ∧
      (∀ x, lowerGameValue f h g T T x = g x) ∧
      Bornology.IsBounded
        ((fun z : ℝ × EuclideanSpace ℝ (Fin n) => lowerGameValue f h g T z.1 z.2) ''
          (Set.Icc 0 T ×ˢ Set.univ)) ∧
      UniformContinuousOn
        (fun z : ℝ × EuclideanSpace ℝ (Fin n) => lowerGameValue f h g T z.1 z.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
  ⟨⟨lowerGameValue_isTerminalViscositySubsolution hdata,
      lowerGameValue_isTerminalViscositySupersolution hdata⟩,
    lowerGameValue_terminal hdata T, lowerGameValue_bounded hdata,
    lowerGameValue_uniformContinuousOn hdata hT⟩

/-- **Theorem 3.4 (ii), uniqueness** (Tran, *Hamilton-Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 184-203): for `T > 0`, the upper value `U` is the only bounded,
uniformly continuous terminal-value viscosity solution of `v_t + H⁺(x, Dv) = 0` on
`(0, T) × ℝⁿ` with `v(T, ·) = g`. It follows from the comparison principle for terminal value
problems, since `H⁺` is Lipschitz (Lemma 3.3). -/
theorem upperGameValue_unique (hdata : IsGameData f h g C) (hT : 0 < T)
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_sol : IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun _ x p => upperIsaacsHamiltonian f h x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) v)
    (hv_term : ∀ x, v (T, x) = g x) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      v p = upperGameValue f h g T p.1 p.2 := by
  obtain ⟨-, -, hpp, hpx⟩ := isaacsHamiltonians_dual_lipschitz hdata.C_nonneg hdata.f_cont
    hdata.f_bound hdata.f_lip hdata.h_cont hdata.h_bound hdata.h_lip
  obtain ⟨hsol, hterm, hbdd, huc⟩ := upperGameValue_isViscositySolution hdata hT
  exact terminalViscositySolution_unique (H₀ := fun p x => upperIsaacsHamiltonian f h x
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) hT hdata.C_nonneg hpp hpx
    hv_bdd hv_uc hbdd huc hv_sol hsol hv_term hterm

/-- **Theorem 3.4 (i), uniqueness** (Tran, *Hamilton-Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 184-203): for `T > 0`, the lower value `V` is the only bounded,
uniformly continuous terminal-value viscosity solution of `v_t + H⁻(x, Dv) = 0` on
`(0, T) × ℝⁿ` with `v(T, ·) = g`. -/
theorem lowerGameValue_unique (hdata : IsGameData f h g C) (hT : 0 < T)
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_bdd : Bornology.IsBounded (v '' (Set.Icc 0 T ×ˢ Set.univ)))
    (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
    (hv_sol : IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun _ x p => lowerIsaacsHamiltonian f h x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) v)
    (hv_term : ∀ x, v (T, x) = g x) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      v p = lowerGameValue f h g T p.1 p.2 := by
  obtain ⟨hmp, hmx, -, -⟩ := isaacsHamiltonians_dual_lipschitz hdata.C_nonneg hdata.f_cont
    hdata.f_bound hdata.f_lip hdata.h_cont hdata.h_bound hdata.h_lip
  obtain ⟨hsol, hterm, hbdd, huc⟩ := lowerGameValue_isViscositySolution hdata hT
  exact terminalViscositySolution_unique (H₀ := fun p x => lowerIsaacsHamiltonian f h x
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) hT hdata.C_nonneg hmp hmx
    hv_bdd hv_uc hbdd huc hv_sol hsol hv_term hterm

/-- **The order of the values** (Tran, *Hamilton-Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, line 206): `V ≤ U` on `[0, T] × ℝⁿ`.

Since `H⁻ ≤ H⁺` (Lemma 3.3), the lower value `V`, a subsolution of the lower Isaacs equation, is
also a subsolution of the upper one, whose solution is `U`; the two share the terminal value `g`,
so the comparison principle for terminal value problems gives `V ≤ U`. -/
theorem lowerGameValue_le_upperGameValue (hdata : IsGameData f h g C) (hT : 0 < T) :
    ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      lowerGameValue f h g T p.1 p.2 ≤ upperGameValue f h g T p.1 p.2 := by
  obtain ⟨-, -, hpp, hpx⟩ := isaacsHamiltonians_dual_lipschitz hdata.C_nonneg hdata.f_cont
    hdata.f_bound hdata.f_lip hdata.h_cont hdata.h_bound hdata.h_lip
  have hle := (isaacsHamiltonians_lipschitz_and_le hdata.C_nonneg hdata.f_cont hdata.f_bound
    hdata.f_lip hdata.h_cont hdata.h_bound hdata.h_lip).2.2.2.2
  obtain ⟨-, -, hbdd, huc⟩ := upperGameValue_isViscositySolution hdata hT
  obtain ⟨-, hVterm, hVbdd, hVuc⟩ := lowerGameValue_isViscositySolution hdata hT
  have hVsub := isTerminalViscositySubsolution_mono
    (H₂ := fun _ x p => upperIsaacsHamiltonian f h x
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
    (fun _ x p => hle x _) (lowerGameValue_isTerminalViscositySubsolution (T := T) hdata)
  exact terminalViscosity_comparison (H₀ := fun p x => upperIsaacsHamiltonian f h x
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) hT hdata.C_nonneg hpp hpx
    hVbdd hVuc hbdd huc hVsub (upperGameValue_isTerminalViscositySupersolution hdata)
    (fun x => by rw [hVterm x, upperGameValue_terminal hdata T])

/-- **Corollary 3.6** (Tran, *Hamilton-Jacobi Equations: Theory and Applications*,
`chapter3-HJ.tex`, statement lines 218-230): if the minimax condition `H⁻ = H⁺` holds (Definition
3.5), then `U = V` on `[0, T] × ℝⁿ`, and this common function is the viscosity solution of
`u_t + H(x, Du) = 0` with `u(T, ·) = g`, where `H = H⁻ = H⁺`. -/
theorem upperGameValue_eq_lowerGameValue_of_minimax (hdata : IsGameData f h g C) (hT : 0 < T)
    (hminimax : IsaacsMinimaxCondition f h) :
    (∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      upperGameValue f h g T p.1 p.2 = lowerGameValue f h g T p.1 p.2) ∧
    IsTerminalViscositySolution (Set.Ioo 0 T)
      (fun _ x p => lowerIsaacsHamiltonian f h x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p))
      (fun z => upperGameValue f h g T z.1 z.2) := by
  obtain ⟨hsol, hterm, hbdd, huc⟩ := upperGameValue_isViscositySolution hdata hT
  have hH : (fun (_ : ℝ) x p => upperIsaacsHamiltonian f h x
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p)) =
      fun (_ : ℝ) x p => lowerIsaacsHamiltonian f h x
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm p) := by
    funext _ x p
    exact (hminimax x _).symm
  rw [hH] at hsol
  exact ⟨fun p hp => lowerGameValue_unique hdata hT hbdd huc hsol hterm p hp, hsol⟩

end Final

end PDEBase.HamiltonJacobi
