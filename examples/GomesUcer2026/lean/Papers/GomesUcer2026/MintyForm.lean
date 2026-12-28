/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MintyPair

/-!
# The inequality `variational-ineq-epsi`, expanded (`main.tex` 2074-2084)

For a regularized solution `(m, u)` and the comparison pair `(ρ, φ)` the right-hand side of
`variational-ineq-epsi` is nonnegative:

`0 ≤ ∫ (ρ - m) h + ∫ ρ (u_t - φ_t) + ∫ ⟨k, Dφ - Du⟩ - ∫ m₀ (φ(0) - u(0)) + ε ∫ reg(φ, φ - u)`,

with `h = φ_t - H(Dφ, ρ)` and `k = ρ D_pH(Dφ, ρ)`. Here each integral is shown to be finite and the
combination is split into the pieces that pass to the limit separately.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderGreen
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Form

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {ρ : Q d → ℝ} {φ : C1PeriodicTest d}

include D

theorem hj_ae (hρc : ContinuousOn ρ (closedQ d T)) :
    hj D (rhoL (b := b) hρc) (phiS D φ) =ᵐ[cylinderMeasure d T] hfun D ρ φ := by
  filter_upwards [phiS_dt D φ, phiS_dx D φ, rhoL_ae (b := b) hρc] with z h1 h2 h3
  simp only [hj, hfun, h1, h2, h3]

omit D in
theorem exists_rho_bound (hρc : ContinuousOn ρ (closedQ d T)) :
    ∃ K : ℝ, ∀ᵐ z ∂cylinderMeasure d T, ‖ρ z‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_closedQ.exists_bound_of_continuousOn hρc
  exact ⟨K, by filter_upwards [ae_mem_closedQ (d := d) (T := T)] with z hz; exact hK z hz⟩

omit D in
theorem integrable_rho_mul (hρc : ContinuousOn ρ (closedQ d T)) {f : Q d → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) :
    Integrable (fun z => ρ z * f z) (cylinderMeasure d T) := by
  obtain ⟨K, hK⟩ := exists_rho_bound hρc
  exact hf.bdd_mul (aesm_of_continuousOn hρc) hK

theorem integrable_hj_mul (hρc : ContinuousOn ρ (closedQ d T)) (η : CylinderLp d T b) :
    Integrable (fun z => hj D (rhoL (b := b) hρc) (phiS D φ) z * η z) (cylinderMeasure d T) := by
  haveI : b.HolderConjugate (ENNReal.ofReal (bp β)) := by rw [D.hb]; exact holder_bp D.hβ
  have h := (Lp.memLp η).integrable_mul (memLp_hfun D hρc (φ := φ))
  refine h.congr ?_
  filter_upwards [hj_ae D hρc (φ := φ)] with z hz
  simp only [Pi.mul_apply, hz]
  ring

theorem transport_ae (hρc : ContinuousOn ρ (closedQ d T)) (u : SobolevGraph d T g) :
    transport D (rhoL (b := b) hρc) (phiS D φ) (phiS D φ - u) =ᵐ[cylinderMeasure d T]
      fun z => (-(ρ z * φ.timeDeriv z) + ρ z * dt u z) +
        (inner ℝ (kfun D ρ φ z) (testGradient φ z) - inner ℝ (kfun D ρ φ z) (dx u z)) := by
  filter_upwards [phiS_dt D φ, phiS_dx D φ, rhoL_ae (b := b) hρc, dt_sub (phiS D φ) u,
    dx_sub (phiS D φ) u] with z h1 h2 h3 h4 h5
  simp only [transport, kfun, h1, h2, h3, h4, h5, inner_smul_left, inner_sub_right, conj_trivial]
  ring

theorem transport_pieces (hρc : ContinuousOn ρ (closedQ d T)) (u : SobolevGraph d T g) :
    Integrable (fun z => ρ z * φ.timeDeriv z) (cylinderMeasure d T) ∧
    Integrable (fun z => ρ z * dt u z) (cylinderMeasure d T) ∧
    Integrable (fun z => inner ℝ (kfun D ρ φ z) (testGradient φ z)) (cylinderMeasure d T) ∧
    Integrable (fun z => inner ℝ (kfun D ρ φ z) (dx u z)) (cylinderMeasure d T) :=
  ⟨integrable_rho_mul hρc ((φ.timeDeriv_memLp_top T).integrable (by simp)),
    integrable_rho_mul hρc (integrable_dt D u),
    integrable_inner_of_memLp (memLp_kfun D hρc) ((memLp_top_testGradient φ).mono_exponent le_top)
      D.hα,
    integrable_inner_of_memLp (memLp_kfun D hρc) (memLp_dx_alpha D u) D.hα⟩

theorem integrable_transport (hρc : ContinuousOn ρ (closedQ d T)) (u : SobolevGraph d T g) :
    Integrable (transport D (rhoL (b := b) hρc) (phiS D φ) (phiS D φ - u))
      (cylinderMeasure d T) := by
  obtain ⟨i1, i2, i3, i4⟩ := transport_pieces D hρc (φ := φ) u
  refine ((i1.neg.add i2).add (i3.sub i4)).congr ?_
  filter_upwards [transport_ae D hρc (φ := φ) u] with z hz
  rw [hz]
  rfl

theorem regularizer_ae (u : SobolevGraph d T g) :
    regularizer (gamma α β) (phiS D φ) (phiS D φ - u) =ᵐ[cylinderMeasure d T] fun z =>
      inner ℝ (AnalysisBase.Monotone.powerMap (gamma α β) (testGradient φ z))
        (testGradient φ z - dx u z) +
      (|φ.timeDeriv z| ^ (gamma α β - 2) * φ.timeDeriv z) * (φ.timeDeriv z - dt u z) := by
  filter_upwards [phiS_dt D φ, phiS_dx D φ, dt_sub (phiS D φ) u, dx_sub (phiS D φ) u]
    with z h1 h2 h4 h5
  simp only [regularizer, h1, h2, h4, h5, AnalysisBase.Monotone.powerMap]

theorem integrable_regularizer (hρc : ContinuousOn ρ (closedQ d T)) (u : SobolevGraph d T g) :
    Integrable (regularizer (gamma α β) (phiS D φ) (phiS D φ - u)) (cylinderMeasure d T) := by
  have hγ : 1 < gamma α β := D.gamma_gt_one
  obtain ⟨K, hK0, hK⟩ := exists_test_bound (T := T) hρc φ
  set γ := gamma α β with hγdef
  have hg1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal γ := by rw [ENNReal.one_le_ofReal]; exact hγ.le
  have hQ : Integrable (fun z => ‖dx u z‖) (cylinderMeasure d T) :=
    ((memLp_dx D u).integrable hg1).norm
  have hR : Integrable (fun z => |dt u z|) (cylinderMeasure d T) := (integrable_dt D u).abs
  have hB : Integrable (fun z => K ^ (γ - 1) * (K + ‖dx u z‖) + K ^ (γ - 1) * (K + |dt u z|))
      (cylinderMeasure d T) :=
    ((integrable_const K).add hQ).const_mul _ |>.add (((integrable_const K).add hR).const_mul _)
  have hmeas : AEStronglyMeasurable (fun z =>
      inner ℝ (AnalysisBase.Monotone.powerMap γ (testGradient φ z)) (testGradient φ z - dx u z) +
      (|φ.timeDeriv z| ^ (γ - 2) * φ.timeDeriv z) * (φ.timeDeriv z - dt u z))
      (cylinderMeasure d T) := by
    have htg := aesm_testGradient (T := T) φ
    have hdx : AEStronglyMeasurable (dx u) (cylinderMeasure d T) :=
      (memLp_dx D u).aestronglyMeasurable
    have hdt : AEStronglyMeasurable (dt u) (cylinderMeasure d T) :=
      (integrable_dt D u).aestronglyMeasurable
    have hts : AEStronglyMeasurable φ.timeDeriv (cylinderMeasure d T) :=
      (φ.timeDeriv_memLp_top T).aestronglyMeasurable
    exact (((AnalysisBase.Monotone.continuous_powerMap hγ).comp_aestronglyMeasurable
      htg).inner (htg.sub hdx)).add
      (((AnalysisBase.Monotone.continuous_rpow_sub_two_mul hγ).comp_aestronglyMeasurable
        hts).mul (hts.sub hdt))
  refine (Integrable.mono' hB hmeas ?_).congr (regularizer_ae D (φ := φ) u).symm
  filter_upwards [ae_mem_closedQ (d := d) (T := T)] with z hz
  obtain ⟨-, hs, hP⟩ := hK z hz
  have e1 : ‖AnalysisBase.Monotone.powerMap γ (testGradient φ z)‖ ≤ K ^ (γ - 1) := by
    rw [AnalysisBase.Monotone.norm_powerMap hγ]
    exact Real.rpow_le_rpow (norm_nonneg _) hP (by linarith)
  have e2 : |(|φ.timeDeriv z| ^ (γ - 2) * φ.timeDeriv z)| ≤ K ^ (γ - 1) := by
    rw [AnalysisBase.Monotone.abs_rpow_sub_two_mul hγ]
    exact Real.rpow_le_rpow (abs_nonneg _) hs (by linarith)
  have hK1 : 0 ≤ K ^ (γ - 1) := Real.rpow_nonneg hK0 _
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right e1 (norm_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK1
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right e2 (abs_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK1
    exact (abs_sub _ _).trans (by linarith)

theorem integrable_m₀_mul {f : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (torusMeasure d)) :
    Integrable (fun x => D.m₀ x * f x) (torusMeasure d) := by
  obtain ⟨M, -, hM⟩ := exists_bound_m₀ D
  exact hf.bdd_mul D.m₀_continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x)

omit D in
theorem integrable_test_face (φ : C1PeriodicTest d) (s : ℝ) :
    Integrable (fun x => φ.toCylinder (s, x)) (torusMeasure d) :=
  ((continuous_toCylinder φ).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem boundary_eq (φ : C1PeriodicTest d) (u : SobolevGraph d T g) :
    boundary D (phiS D φ - u) = (∫ x, D.m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) -
      ∫ x, D.m₀ x * initialTrace D.hT g u x ∂torusMeasure d := by
  have hi : Integrable (initialTrace D.hT g u) (torusMeasure d) :=
    (Lp.memLp _).integrable Fact.out
  unfold boundary
  rw [← integral_sub (integrable_m₀_mul D (integrable_test_face φ 0)) (integrable_m₀_mul D hi)]
  refine integral_congr_ae ?_
  filter_upwards [phiS_initial D φ, Lp.coeFn_sub (initialTrace D.hT g (phiS D φ))
    (initialTrace D.hT g u)] with x h1 h2
  rw [map_sub, h2, Pi.sub_apply, h1]
  ring

/-- **`variational-ineq-epsi`, expanded** (`main.tex` 2074-2084): the right-hand side of the
variational inequality against the comparison pair `(ρ, φ)` is nonnegative, with every integral
split into the piece that passes to the limit. -/
theorem vi_expanded (hρc : ContinuousOn ρ (closedQ d T)) (hρ0 : ∀ z ∈ closedQ d T, 0 ≤ ρ z)
    {ε : ℝ} (hε : 0 < ε) {m : CylinderLp d T b} {u : SobolevGraph d T g}
    (hreg : Regularized D ε m u) (hφT : ∀ x, φ.toCylinder (T, x) = terminalValue D x) :
    0 ≤ ((∫ z, ρ z * hfun D ρ φ z ∂cylinderMeasure d T) -
        ∫ z, m z * hfun D ρ φ z ∂cylinderMeasure d T) +
      ((-(∫ z, ρ z * φ.timeDeriv z ∂cylinderMeasure d T) +
          ∫ z, ρ z * dt u z ∂cylinderMeasure d T) +
        ((∫ z, inner ℝ (kfun D ρ φ z) (testGradient φ z) ∂cylinderMeasure d T) -
          ∫ z, inner ℝ (kfun D ρ φ z) (dx u z) ∂cylinderMeasure d T)) -
      ((∫ x, D.m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) -
        ∫ x, D.m₀ x * initialTrace D.hT g u x ∂torusMeasure d) +
      ε * ∫ z, regularizer (gamma α β) (phiS D φ) (phiS D φ - u) z ∂cylinderMeasure d T := by
  haveI : b.HolderConjugate (ENNReal.ofReal (bp β)) := by rw [D.hb]; exact holder_bp D.hβ
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (bp β) := by
    rw [ENNReal.one_le_ofReal]; exact (bp_gt_one D.hβ).le
  have hρL := rhoL_nonneg (b := b) hρc hρ0
  have h0 := hreg.2.2.2 (rhoL (b := b) hρc) (phiS D φ) hρL (phiS_terminal D φ hφT)
  obtain ⟨g1, g2, g3, -⟩ := hreg.2.2.1 (rhoL (b := b) hρc - m) (phiS D φ - u)
  have hmon := form_le_of_monotone D hε.le hreg.1 hρL (integrable_hj_mul D hρc (φ := φ) _)
    (integrable_transport D hρc (φ := φ) u) (integrable_regularizer D hρc (φ := φ) u) g1 g2 g3
  have hh : Integrable (hfun D ρ φ) (cylinderMeasure d T) := (memLp_hfun D hρc).integrable hq1
  have j1 : Integrable (fun z => ρ z * hfun D ρ φ z) (cylinderMeasure d T) :=
    integrable_rho_mul hρc hh
  have j2 : Integrable (fun z => m z * hfun D ρ φ z) (cylinderMeasure d T) :=
    (Lp.memLp m).integrable_mul (memLp_hfun D hρc)
  obtain ⟨i1, i2, i3, i4⟩ := transport_pieces D hρc (φ := φ) u
  have e1 : (∫ z, hj D (rhoL (b := b) hρc) (phiS D φ) z * ((rhoL (b := b) hρc - m : CylinderLp d T b) : Q d → ℝ) z ∂cylinderMeasure d T) =
      (∫ z, ρ z * hfun D ρ φ z ∂cylinderMeasure d T) -
        ∫ z, m z * hfun D ρ φ z ∂cylinderMeasure d T := by
    rw [← integral_sub j1 j2]
    refine integral_congr_ae ?_
    filter_upwards [hj_ae D hρc (φ := φ), Lp.coeFn_sub (rhoL (b := b) hρc) m, rhoL_ae (b := b) hρc]
      with z h1 h2 h3
    rw [h1, h2, Pi.sub_apply, h3]
    ring
  have e2 : (∫ z, transport D (rhoL (b := b) hρc) (phiS D φ) (phiS D φ - u) z ∂cylinderMeasure d T) =
      (-(∫ z, ρ z * φ.timeDeriv z ∂cylinderMeasure d T) +
          ∫ z, ρ z * dt u z ∂cylinderMeasure d T) +
        ((∫ z, inner ℝ (kfun D ρ φ z) (testGradient φ z) ∂cylinderMeasure d T) -
          ∫ z, inner ℝ (kfun D ρ φ z) (dx u z) ∂cylinderMeasure d T) := by
    have j1' : Integrable (fun z => -(ρ z * φ.timeDeriv z)) (cylinderMeasure d T) := i1.neg
    have j12 : Integrable (fun z => -(ρ z * φ.timeDeriv z) + ρ z * dt u z)
        (cylinderMeasure d T) := j1'.add i2
    have j34 : Integrable (fun z => inner ℝ (kfun D ρ φ z) (testGradient φ z) -
        inner ℝ (kfun D ρ φ z) (dx u z)) (cylinderMeasure d T) := i3.sub i4
    rw [integral_congr_ae (transport_ae D hρc (φ := φ) u), integral_add j12 j34,
      integral_add j1' i2, integral_neg, integral_sub i3 i4]
  have hfm : form D ε (rhoL (b := b) hρc) (phiS D φ) (rhoL (b := b) hρc - m) (phiS D φ - u) =
      ((∫ z, ρ z * hfun D ρ φ z ∂cylinderMeasure d T) -
        ∫ z, m z * hfun D ρ φ z ∂cylinderMeasure d T) +
      ((-(∫ z, ρ z * φ.timeDeriv z ∂cylinderMeasure d T) +
          ∫ z, ρ z * dt u z ∂cylinderMeasure d T) +
        ((∫ z, inner ℝ (kfun D ρ φ z) (testGradient φ z) ∂cylinderMeasure d T) -
          ∫ z, inner ℝ (kfun D ρ φ z) (dx u z) ∂cylinderMeasure d T)) -
      ((∫ x, D.m₀ x * φ.toCylinder (0, x) ∂torusMeasure d) -
        ∫ x, D.m₀ x * initialTrace D.hT g u x ∂torusMeasure d) +
      ε * ∫ z, regularizer (gamma α β) (phiS D φ) (phiS D φ - u) z ∂cylinderMeasure d T := by
    unfold form
    rw [e1, e2, boundary_eq D φ u]
  rw [← hfm]
  exact h0.trans hmon

end Form

end

end Papers.GomesUcer2026
