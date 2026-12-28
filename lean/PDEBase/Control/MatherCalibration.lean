/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.MatherMinimization
import PDEBase.Control.AubryLagrangian
import PDEBase.Control.AubryLineCalibrated
import PDEBase.HamiltonJacobi.AubrySet.Representation
import PDEBase.HamiltonJacobi.StaticViscosity

/-!
# Calibration and energy level of the Mather set (Lemmas 7.12 and 7.13)

Helper file for `PDEBase.Control.MatherMeasures`: formalizes Lemma 7.12 (`lem: invariant of
points in Mather set`, `chapter-weakkam.tex`, lines 427–435, proof lines 440–452) and
Lemma 7.13 (`chapter-weakkam.tex`, lines 455–461, proof lines 464–471) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*.

## Proof outline

* **Lemma 7.12 (`isCalibrated_matherSet_aux`):** For `t ≤ t'` and a continuous periodic cell
  solution `u` at `c`, the action excess `D(q) = ∫ₜ^{t'} (L(Φ_s q) + c) - (u(π Φ_{t'} q) -
  u(π Φ_t q))` is continuous and nonnegative everywhere on `𝕋ⁿ × ℝⁿ`. For any Mather measure `μ`,
  `∫ D dμ = 0` by Fubini and Theorem 7.9, so `D = 0` on `spt μ`. Since `{D = 0}` is closed,
  `D = 0` on `matherSetTorus L`, which lifts to `matherSet L`.
* **Differentiability and Lemma 7.13 (`matherSet_subset_energyLevel_aux`):** By Lemma 7.12, the
  orbit through `(x, v) ∈ matherSet L` is calibrated on `[-1, 1]`, so Theorem 7.6 for subsolutions
  (`differentiableAt_of_isCalibratedOn`) makes `u` differentiable at `x` with `Du(x) = D_vL(x, v)`.
  Consistency of viscosity solutions at points of differentiability gives
  `H(x, D_vL(x, v)) = H(x, Du(x)) = c`.

## Main declarations

* `PDEBase.Control.isCalibrated_matherSet_aux`: Lemma 7.12.
* `PDEBase.Control.differentiableAt_and_gradient_eq_DvL_of_mem_matherSet`
* `PDEBase.Control.matherSet_subset_energyLevel_aux`: Lemma 7.13.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology intervalIntegral

open scoped NNReal

noncomputable section

namespace PDEBase.Control

open AnalysisBase.Domains PDEBase.HamiltonJacobi

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

private lemma periodic_section_quotient_cal {E : Type*} {f : Euc n → E} (hf : IsPeriodic f)
    (x : Euc n) : f (torusSection n (torusQuotient n x)) = f x := by
  have h : torusQuotient n (torusSection n (torusQuotient n x)) = torusQuotient n x :=
    (cellEquiv n).symm_apply_apply (torusQuotient n x)
  obtain ⟨k, hk⟩ := (torusQuotient_eq_iff _ _).1 h
  rw [hk]
  exact hf k x

private lemma torusLagrangian_flow_eq_cal (hL : IsPeriodicTonelli L θ) (s : ℝ)
    (q : TorusPhase n) :
    torusLagrangian L (torusEulerLagrangeFlow L s q) =
      L (eulerLagrangeFlow L s (torusPhaseLift n q)).1
        (eulerLagrangeFlow L s (torusPhaseLift n q)).2 := by
  unfold torusLagrangian torusEulerLagrangeFlow torusPhaseProj
  simp only
  exact periodic_section_quotient_cal (hL.periodic _) _

/-- **Lemma 7.12** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`lem: invariant of points in Mather set`, `chapter-weakkam.tex`, lines 427–435): every point of
the Mather set `matherSet L` generates a flow orbit calibrated by every continuous periodic cell
solution `u`. -/
theorem isCalibrated_matherSet_aux (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : Euc n → ℝ}
    (hu_cont : Continuous u) (hu_per : IsPeriodic u)
    (hu : IsCellSolution (hamOfTonelli L) 0 c u)
    {z : Euc n × Euc n} (hz : z ∈ matherSet L) {t t' : ℝ} (htt' : t ≤ t') :
    u (eulerLagrangeFlow L t' z).1 - u (eulerLagrangeFlow L t z).1 =
      ∫ s in t..t', (L (eulerLagrangeFlow L s z).1 (eulerLagrangeFlow L s z).2 + c) := by
  rcases eq_or_lt_of_le htt' with rfl | hlt
  · simp
  have hc : IsCellConstant (hamOfTonelli L) 0 c := ⟨u, hu_cont, hu_per, hu⟩
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  obtain ⟨Ku, hKu⟩ := hH.exists_lipschitz_of_subsolution 0 c hu_cont
    (by simpa only [zero_add] using hu.1)
  have hu_sub : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c :=
    ⟨⟨Ku, hKu⟩, hu_per, by simpa only [zero_add] using hu.1⟩
  have hflow_cont : Continuous (fun p : ℝ × TorusPhase n => torusEulerLagrangeFlow L p.1 p.2) :=
    continuous_torusEulerLagrangeFlow hL
  have hL_cont : Continuous (torusLagrangian L) := continuous_torusLagrangian hL
  let uT : TorusPhase n → ℝ := fun q => u (torusSection n q.1)
  have huT_cont : Continuous uT := (continuous_torusLiftFn hu_cont hu_per).comp continuous_fst
  let F : ℝ × TorusPhase n → ℝ := fun p => torusLagrangian L (torusEulerLagrangeFlow L p.1 p.2)
  have hF_cont : Continuous F := hL_cont.comp hflow_cont
  let D : TorusPhase n → ℝ := fun q =>
    (∫ s in t..t', (F (s, q) + c)) -
      (uT (torusEulerLagrangeFlow L t' q) - uT (torusEulerLagrangeFlow L t q))
  have hI_cont : Continuous (fun q => ∫ s in t..t', (F (s, q) + c)) := by
    rw [continuous_iff_continuousAt]
    intro q₀
    let K₀ : Set (TorusPhase n) := Set.univ ×ˢ Metric.closedBall q₀.2 1
    have hK₀_nhds : K₀ ∈ 𝓝 q₀ :=
      prod_mem_nhds Filter.univ_mem (Metric.closedBall_mem_nhds q₀.2 zero_lt_one)
    have hK_comp : IsCompact (Icc t t' ×ˢ K₀) :=
      isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall q₀.2 1))
    obtain ⟨M_raw, hM_raw⟩ := hK_comp.exists_bound_of_continuousOn
      (hF_cont.add continuous_const).continuousOn
    let M : ℝ := max M_raw 0
    have hF_meas : ∀ᶠ q in 𝓝 q₀, AEStronglyMeasurable (fun s => F (s, q) + c)
        (volume.restrict (uIoc t t')) :=
      Eventually.of_forall fun q =>
        ((hF_cont.add continuous_const).comp
          (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    have h_bound : ∀ᶠ q in 𝓝 q₀, ∀ᵐ s ∂volume, s ∈ uIoc t t' → ‖F (s, q) + c‖ ≤ M := by
      refine Filter.eventually_of_mem hK₀_nhds fun q hq => ae_of_all _ fun s hs => ?_
      rw [uIoc_of_le htt'] at hs
      exact (hM_raw (s, q) ⟨⟨hs.1.le, hs.2⟩, hq⟩).trans (le_max_left _ _)
    have h_cont_at : ∀ᵐ s ∂volume, s ∈ uIoc t t' →
        ContinuousAt (fun q => F (s, q) + c) q₀ :=
      ae_of_all _ fun s _ =>
        ((hF_cont.add continuous_const).comp (continuous_const.prodMk continuous_id)).continuousAt
    exact intervalIntegral.continuousAt_of_dominated_interval hF_meas h_bound
      intervalIntegrable_const h_cont_at
  have hD_cont : Continuous D := by
    have hflow_t' : Continuous (torusEulerLagrangeFlow L t') :=
      hflow_cont.comp (continuous_const.prodMk continuous_id)
    have hflow_t : Continuous (torusEulerLagrangeFlow L t) :=
      hflow_cont.comp (continuous_const.prodMk continuous_id)
    exact hI_cont.sub ((huT_cont.comp hflow_t').sub (huT_cont.comp hflow_t))
  have hD_nonneg : ∀ q : TorusPhase n, 0 ≤ D q := by
    intro q
    obtain ⟨γ, ⟨hγ, hγ0, hγd0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL (torusPhaseLift n q)
    have hflow_eq : ∀ s, eulerLagrangeFlow L s (torusPhaseLift n q) = (γ s, deriv γ s) :=
      eulerLagrangeFlow_eq hL hγ hγ0 hγd0
    have hact := action_inequality_Icc hL hu_sub htt' hγ.1.contDiffOn
    have hderiv_eq : ∀ s ∈ uIcc t t', derivWithin γ (Icc t t') s = deriv γ s := fun s hs =>
      (hγ.1.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hlt _ (by simpa [uIcc_of_le htt'] using hs))
    have hcongr : ∫ s in t..t', (L (γ s) (derivWithin γ (Icc t t') s) + c) =
        ∫ s in t..t', (F (s, q) + c) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [hderiv_eq s hs]
      dsimp only [F]
      rw [torusLagrangian_flow_eq_cal hL s q, hflow_eq s]
    have ht_eq : u (γ t) = uT (torusEulerLagrangeFlow L t q) := by
      change u (γ t) = u (torusSection n (torusQuotient n (eulerLagrangeFlow L t
        (torusPhaseLift n q)).1))
      rw [periodic_section_quotient_cal hu_per, hflow_eq t]
    have ht'_eq : u (γ t') = uT (torusEulerLagrangeFlow L t' q) := by
      change u (γ t') = u (torusSection n (torusQuotient n (eulerLagrangeFlow L t'
        (torusPhaseLift n q)).1))
      rw [periodic_section_quotient_cal hu_per, hflow_eq t']
    rw [hcongr, ht_eq, ht'_eq] at hact
    exact sub_nonneg.2 hact
  have hD_mather : ∀ (μ : ProbabilityMeasure (TorusPhase n)),
      IsMatherMeasure L μ → ∀ q ∈ (μ : Measure (TorusPhase n)).support, D q = 0 := by
    intro μ hμ
    let m : Measure (TorusPhase n) := (μ : Measure (TorusPhase n))
    have hm_prob : IsProbabilityMeasure m := μ.prop
    have hmin := integral_eq_neg_of_isMatherMeasure hL hc μ hμ
    have hint_prod : Integrable (fun p : ℝ × TorusPhase n => F p + c)
        ((volume.restrict (Ioc t t')).prod m) := by
      have hmeas : Measurable (fun p : ℝ × TorusPhase n => F p + c) :=
        (hF_cont.add continuous_const).measurable
      rw [integrable_prod_iff hmeas.aestronglyMeasurable]
      refine ⟨ae_of_all _ fun s => ?_, ?_⟩
      · exact (((hμ.1 s).integrable_comp hL_cont.measurable.aestronglyMeasurable).2
          hμ.2.1).add (integrable_const c)
      · have hnorm_bdd : ∀ s : ℝ, ∫ q, ‖F (s, q) + c‖ ∂m ≤
            (∫ q, ‖torusLagrangian L q‖ ∂m) + ‖c‖ := by
          intro s
          have hint1 : Integrable (fun q => ‖F (s, q)‖) m :=
            ((hμ.1 s).integrable_comp hL_cont.measurable.aestronglyMeasurable).2 hμ.2.1 |>.norm
          have heq1 : ∫ q, ‖F (s, q)‖ ∂m = ∫ q, ‖torusLagrangian L q‖ ∂m := by
            have hs_meas : Measurable (torusEulerLagrangeFlow L s) :=
              (hflow_cont.comp (continuous_const.prodMk continuous_id)).measurable
            rw [← integral_map hs_meas.aemeasurable hL_cont.measurable.norm.aestronglyMeasurable,
              (hμ.1 s).map_eq]
          have hint_Fs : Integrable (fun q => F (s, q)) m :=
            ((hμ.1 s).integrable_comp hL_cont.measurable.aestronglyMeasurable).2 hμ.2.1
          have hint_rhs : Integrable (fun q => ‖F (s, q)‖ + ‖c‖) m :=
            hint1.add (integrable_const ‖c‖)
          calc ∫ q, ‖F (s, q) + c‖ ∂m
              ≤ ∫ q, (‖F (s, q)‖ + ‖c‖) ∂m :=
                integral_mono (hint_Fs.add (integrable_const c)).norm hint_rhs
                  (fun q => norm_add_le _ _)
            _ = (∫ q, ‖F (s, q)‖ ∂m) + ‖c‖ := by
                rw [integral_add hint1 (integrable_const ‖c‖), MeasureTheory.integral_const,
                  Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
            _ = (∫ q, ‖torusLagrangian L q‖ ∂m) + ‖c‖ := by rw [heq1]
        have hmeas_norm : StronglyMeasurable (fun s : ℝ => ∫ q, ‖F (s, q) + c‖ ∂m) :=
          ((hF_cont.add continuous_const).norm.stronglyMeasurable.integral_prod_right' (ν := m))
        exact Integrable.mono' (integrable_const ((∫ q, ‖torusLagrangian L q‖ ∂m) + ‖c‖))
          hmeas_norm.aestronglyMeasurable (ae_of_all _ fun s => by
            rw [Real.norm_of_nonneg (integral_nonneg fun q => norm_nonneg _)]
            exact hnorm_bdd s)
    have hI_int : Integrable (fun q => ∫ s in t..t', (F (s, q) + c)) m := by
      have : (fun q => ∫ s in t..t', (F (s, q) + c)) =
          fun q => ∫ s in Ioc t t', (F (s, q) + c) :=
        funext fun q => intervalIntegral.integral_of_le htt'
      rw [this]
      exact hint_prod.integral_prod_right
    have hI_eq : ∫ q, (∫ s in t..t', (F (s, q) + c)) ∂m = 0 := by
      have hswap := integral_integral_swap (f := fun s q => F (s, q) + c) hint_prod
      have hleft : (fun q => ∫ s in t..t', (F (s, q) + c)) =
          fun q => ∫ s in Ioc t t', (F (s, q) + c) :=
        funext fun q => intervalIntegral.integral_of_le htt'
      rw [hleft, ← hswap]
      have hinner : ∀ s : ℝ, ∫ q, (F (s, q) + c) ∂m = 0 := by
        intro s
        have hint_Fs : Integrable (fun q => F (s, q)) m :=
          ((hμ.1 s).integrable_comp hL_cont.measurable.aestronglyMeasurable).2 hμ.2.1
        rw [integral_add hint_Fs (integrable_const c)]
        have hs_meas : Measurable (torusEulerLagrangeFlow L s) :=
          (hflow_cont.comp (continuous_const.prodMk continuous_id)).measurable
        have hF_map : ∫ q, F (s, q) ∂m = ∫ q, torusLagrangian L q ∂m := by
          rw [← integral_map hs_meas.aemeasurable hL_cont.measurable.aestronglyMeasurable,
            (hμ.1 s).map_eq]
        rw [hF_map, hmin, MeasureTheory.integral_const, Measure.real, measure_univ,
          ENNReal.toReal_one, one_smul, neg_add_cancel]
      simp [hinner]
    obtain ⟨Mu_raw, hMu⟩ := exists_bound_periodic_prod (f := fun z : Euc n × Euc n => u z.1)
      (hu_cont.comp continuous_fst) (fun k y _ => hu_per k y) 0
    have huT_bdd : ∀ q, ‖uT q‖ ≤ max Mu_raw 0 := fun q =>
      (by simpa using hMu (torusSection n q.1) 0 (by simp : ‖(0 : Euc n)‖ ≤ 0) :
        |uT q| ≤ Mu_raw).trans (le_max_left _ _)
    have huT_int : Integrable uT m :=
      Integrable.mono' (integrable_const (max Mu_raw 0)) huT_cont.aestronglyMeasurable
        (ae_of_all _ huT_bdd)
    have huT_t' : Integrable (fun q => uT (torusEulerLagrangeFlow L t' q)) m :=
      ((hμ.1 t').integrable_comp huT_cont.measurable.aestronglyMeasurable).2 huT_int
    have huT_t : Integrable (fun q => uT (torusEulerLagrangeFlow L t q)) m :=
      ((hμ.1 t).integrable_comp huT_cont.measurable.aestronglyMeasurable).2 huT_int
    have hu_sub_int : Integrable (fun q => uT (torusEulerLagrangeFlow L t' q) -
        uT (torusEulerLagrangeFlow L t q)) m := huT_t'.sub huT_t
    have hu_diff_eq : ∫ q, (uT (torusEulerLagrangeFlow L t' q) -
        uT (torusEulerLagrangeFlow L t q)) ∂m = 0 := by
      rw [integral_sub huT_t' huT_t]
      have ht'_meas : Measurable (torusEulerLagrangeFlow L t') :=
        (hflow_cont.comp (continuous_const.prodMk continuous_id)).measurable
      have ht_meas : Measurable (torusEulerLagrangeFlow L t) :=
        (hflow_cont.comp (continuous_const.prodMk continuous_id)).measurable
      rw [← integral_map ht'_meas.aemeasurable huT_cont.aestronglyMeasurable, (hμ.1 t').map_eq,
        ← integral_map ht_meas.aemeasurable huT_cont.aestronglyMeasurable, (hμ.1 t).map_eq,
        sub_self]
    have hD_int : Integrable D m := hI_int.sub hu_sub_int
    have hD_int0 : ∫ q, D q ∂m = 0 := by
      change ∫ q, ((∫ s in t..t', (F (s, q) + c)) -
        (uT (torusEulerLagrangeFlow L t' q) - uT (torusEulerLagrangeFlow L t q))) ∂m = 0
      rw [integral_sub hI_int hu_sub_int, hI_eq, hu_diff_eq, sub_zero]
    have hD_ae : D =ᵐ[m] 0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hD_nonneg) hD_int).1
      hD_int0
    intro q hq
    by_contra hne
    have hU_open : IsOpen {p : TorusPhase n | D p ≠ 0} :=
      (isClosed_eq hD_cont continuous_const).isOpen_compl
    have hqU : q ∈ {p : TorusPhase n | D p ≠ 0} := hne
    have hmU : 0 < m {p : TorusPhase n | D p ≠ 0} :=
      (Measure.mem_support_iff_forall q).1 hq {p : TorusPhase n | D p ≠ 0}
        (hU_open.mem_nhds hqU)
    have h0U : m {p : TorusPhase n | D p ≠ 0} = 0 := by
      rw [← ae_iff]
      exact hD_ae
    exact hmU.ne' h0U
  have hD_closed : IsClosed {q : TorusPhase n | D q = 0} :=
    isClosed_eq hD_cont continuous_const
  have hD_matherSet : matherSetTorus L ⊆ {q : TorusPhase n | D q = 0} := by
    unfold matherSetTorus
    refine closure_minimal ?_ hD_closed
    simp only [iUnion_subset_iff]
    exact hD_mather
  have hDq := hD_matherSet hz
  dsimp only [Set.mem_ofPred_eq, D] at hDq
  have hLHS : uT (torusEulerLagrangeFlow L t' (torusPhaseProj n z)) -
      uT (torusEulerLagrangeFlow L t (torusPhaseProj n z)) =
      u (eulerLagrangeFlow L t' z).1 - u (eulerLagrangeFlow L t z).1 := by
    rw [torusEulerLagrangeFlow_proj hL t' z, torusEulerLagrangeFlow_proj hL t z]
    change u (torusSection n (torusQuotient n (eulerLagrangeFlow L t' z).1)) -
      u (torusSection n (torusQuotient n (eulerLagrangeFlow L t z).1)) = _
    rw [periodic_section_quotient_cal hu_per, periodic_section_quotient_cal hu_per]
  have hRHS : (∫ s in t..t', (F (s, torusPhaseProj n z) + c)) =
      ∫ s in t..t', (L (eulerLagrangeFlow L s z).1 (eulerLagrangeFlow L s z).2 + c) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [F]
    rw [torusEulerLagrangeFlow_proj hL s z]
    change L (torusSection n (torusQuotient n (eulerLagrangeFlow L s z).1))
      (eulerLagrangeFlow L s z).2 + c = _
    rw [periodic_section_quotient_cal (hL.periodic _)]
  rw [hLHS, hRHS] at hDq
  linarith

/-- Every continuous periodic cell solution `u` is differentiable at every point `x` of a pair
`(x, v) ∈ matherSet L`, with `Du(x) = D_vL(x, v)`. -/
lemma differentiableAt_and_gradient_eq_DvL_of_mem_matherSet (hL : IsPeriodicTonelli L θ)
    {c : ℝ} {u : Euc n → ℝ} (hu_cont : Continuous u) (hu_per : IsPeriodic u)
    (hu : IsCellSolution (hamOfTonelli L) 0 c u)
    {z : Euc n × Euc n} (hz : z ∈ matherSet L) :
    DifferentiableAt ℝ u z.1 ∧ gradient u z.1 = DvL L z.1 z.2 := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  obtain ⟨Ku, hKu⟩ := hH.exists_lipschitz_of_subsolution 0 c hu_cont
    (by simpa only [zero_add] using hu.1)
  have hu_sub : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c :=
    ⟨⟨Ku, hKu⟩, hu_per, by simpa only [zero_add] using hu.1⟩
  obtain ⟨γ, ⟨hγ, hγ0, hγd0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL z
  have hflow_eq : ∀ s, eulerLagrangeFlow L s z = (γ s, deriv γ s) :=
    eulerLagrangeFlow_eq hL hγ hγ0 hγd0
  have hex : ∀ a b : ℝ, a ≤ b →
      u (γ b) - u (γ a) = ∫ s in a..b, (L (γ s) (deriv γ s) + c) := by
    intro a b hab
    have hcal := isCalibrated_matherSet_aux hL hu_cont hu_per hu hz hab
    simpa [hflow_eq] using hcal
  have hcal : IsCalibratedOn L c u γ (Set.Icc (-1 : ℝ) 1) :=
    isCalibratedOn_Icc_of_exact hL c hγ.1 hex
  have hdiff := differentiableAt_of_isCalibratedOn hL hu_sub hγ.1.contDiffOn hcal
    (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
  rwa [hγ0, hγd0] at hdiff

/-- **Lemma 7.13** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, lines 455–461): the Mather set lies in the energy level
`H(x, D_vL(x, v)) = c`. -/
theorem matherSet_subset_energyLevel_aux (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    matherSet L ⊆ {z : Euc n × Euc n | hamOfTonelli L z.1 (DvL L z.1 z.2) = c} := by
  intro z hz
  obtain ⟨u, hu_cont, hu_per, hu⟩ := hc
  obtain ⟨hdiff, hgrad⟩ :=
    differentiableAt_and_gradient_eq_DvL_of_mem_matherSet hL hu_cont hu_per hu hz
  have hsol : IsStaticViscositySolution Set.univ (fun y _ q => hamOfTonelli L y q - c) u :=
    isCellSolution_zero_iff.1 hu
  have heq := staticViscositySolution_eq_zero_of_differentiableAt hsol (Set.mem_univ z.1) hdiff
  change hamOfTonelli L z.1 (gradient u z.1) - c = 0 at heq
  rw [hgrad] at heq
  exact sub_eq_zero.1 heq

end PDEBase.Control

end
