/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.LimitData
import AnalysisBase.Sobolev.CylinderPositivity
import AnalysisBase.BoundedVariation.SignedMeasureCompactness
import AnalysisBase.BoundedVariation.SignedDomination
import AnalysisBase.BoundedVariation.WithDensityIntegral
import AnalysisBase.BoundedVariation.CylinderMeasureLimit

/-!
# Common extraction of limits (`main.tex` lines 2047-2068)

`extract_limits`: along one subsequence the regularized solutions converge as in the paper:
`m` weakly in `L^β`, `u` in `L¹` with BV structure (spatial gradient weakly in `L^α`, time measure
tested against `C¹` functions), the negative part of `(uₑ)_t` weakly in `L^{β′}`, and the initial
traces `uₑ(0,·)` weak-* as measures. The time measure `τ` of the limit satisfies
`τ + n dz ≥ 0` (the paper's "`du_t + g dxdt` is nonnegative"), and the positive part of the limit
`u₀` of the initial traces has an `L^{β′}` density.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators BoundedContinuousFunction
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

/-- The convergence modes of the paper's first limit passage, with one common subsequence. -/
structure Limits {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
    [Fact (1 ≤ ENNReal.ofReal α)] [Fact (1 ≤ ENNReal.ofReal (bp β))]
    (D : Data d T α β b g) (mn : ℕ → CylinderLp d T b) (un : ℕ → SobolevGraph d T g) where
  k : ℕ → ℕ
  strict : StrictMono k
  m : CylinderLp d T b
  m_nonneg : 0 ≤ᵐ[cylinderMeasure d T] m
  mass_weak : ∀ ℓ : StrongDual ℝ (CylinderLp d T b),
    Tendsto (fun n => ℓ (mn (k n))) atTop (𝓝 (ℓ m))
  u : Q d → ℝ
  grad : Lp (E d) (ENNReal.ofReal α) (cylinderMeasure d T)
  τ : SignedMeasure (Q d)
  bv : HasAnisotropicBV T u grad τ
  a : UnitAddTorus (Fin d) → ℝ
  bT : UnitAddTorus (Fin d) → ℝ
  traces : HasTimeTraces T u a bT
  bulk : Tendsto (fun n => ∫ z, |val (un (k n)) z - u z| ∂cylinderMeasure d T) atTop (𝓝 0)
  gradient_weak : ∀ ℓ : StrongDual ℝ (Lp (E d) (ENNReal.ofReal α) (cylinderMeasure d T)),
    Tendsto (fun n => ℓ (dxL D (un (k n)))) atTop (𝓝 (ℓ grad))
  negative_time : CylinderLp d T (ENNReal.ofReal (bp β))
  negative_nonneg : 0 ≤ᵐ[cylinderMeasure d T] negative_time
  negative_weak : ∀ ℓ : StrongDual ℝ (CylinderLp d T (ENNReal.ofReal (bp β))),
    Tendsto (fun n => ℓ (negL D (un (k n)))) atTop (𝓝 (ℓ negative_time))
  time_tests : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
    Tendsto (fun n => ∫ᵛ z, φ.toCylinder z ∂•((cylinderMeasure d T).withDensityᵥ (dt (un (k n)))))
      atTop (𝓝 (∫ᵛ z, φ.toCylinder z ∂•τ))
  time_domination : 0 ≤ τ + (cylinderMeasure d T).withDensityᵥ negative_time
  initial : SignedMeasure (UnitAddTorus (Fin d))
  initial_weak : ∀ ψ : C(UnitAddTorus (Fin d), ℝ),
    Tendsto (fun n => ∫ x, ψ x * initialTrace D.hT g (un (k n)) x ∂torusMeasure d)
      atTop (𝓝 (∫ᵛ x, ψ x ∂•initial))
  initial_positive : ∃ p : UnitAddTorus (Fin d) → ℝ,
    (∀ᵐ x ∂torusMeasure d, 0 ≤ p x) ∧ MemLp p (ENNReal.ofReal (bp β)) (torusMeasure d) ∧
    initial.toJordanDecomposition.posPart ≤ (torusMeasure d).withDensity
      (fun x => ENNReal.ofReal (p x))

section Domination

variable {d : ℕ} {T : ℝ}

/-- The time measure of the limit plus the weak limit of the negative parts is nonnegative
(`main.tex` 2059-2061: "`du_t + g dxdt` is nonnegative"). -/
theorem time_domination_of_limit (hT : 0 < T) (σ : SignedMeasure (Q d))
    (hσs : σ.variation (openCylinder d T)ᶜ = 0)
    (hσint : ∀ φ : C1PeriodicTest d, φ.InteriorTime T → σ.Integrable φ.toCylinder)
    (N : Q d → ℝ) (hN : Integrable N (cylinderMeasure d T))
    (f Nn : ℕ → Q d → ℝ) (hf : ∀ n, Integrable (f n) (cylinderMeasure d T))
    (hNn : ∀ n, Integrable (Nn n) (cylinderMeasure d T))
    (hnonneg : ∀ n, ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f n z + Nn n z)
    (h1 : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      Tendsto (fun n => ∫ᵛ z, φ.toCylinder z ∂•((cylinderMeasure d T).withDensityᵥ (f n)))
        atTop (𝓝 (∫ᵛ z, φ.toCylinder z ∂•σ)))
    (h2 : ∀ φ : C1PeriodicTest d,
      Tendsto (fun n => ∫ z, Nn n z * φ.toCylinder z ∂cylinderMeasure d T) atTop
        (𝓝 (∫ z, N z * φ.toCylinder z ∂cylinderMeasure d T))) :
    0 ≤ σ + (cylinderMeasure d T).withDensityᵥ N := by
  set μ := cylinderMeasure d T with hμ
  have hsupp : (σ + μ.withDensityᵥ N).variation (openCylinder d T)ᶜ = 0 := by
    have h0 : (μ.withDensityᵥ N).variation (openCylinder d T)ᶜ = 0 := by
      have hm : MeasurableSet (openCylinder d T)ᶜ :=
        (measurableSet_Ioo.prod MeasurableSet.univ).compl
      rw [Measure.variation_withDensityᵥ hN, withDensity_apply _ hm,
        Measure.restrict_eq_zero.mpr (cylinderMeasure_compl_openCylinder d T)]
      simp
    have := VectorMeasure.variation_add_le (μ := σ) (ν := μ.withDensityᵥ N)
    have h3 := this (openCylinder d T)ᶜ
    rw [Measure.coe_add, Pi.add_apply, hσs, h0, add_zero] at h3
    exact nonpos_iff_eq_zero.mp h3
  refine AnalysisBase.Sobolev.CylinderPositivity.signedMeasure_nonneg_of_test_nonneg hT _ hsupp
    (fun φ hφ hφ0 => ?_)
  obtain ⟨Cφ, hCφ⟩ := exists_ae_bound_of_memLp_top (φ.toCylinder_memLp_top T)
  have hφm := (φ.toCylinder_memLp_top T).aestronglyMeasurable
  have hNi : (μ.withDensityᵥ N).Integrable φ.toCylinder :=
    integrable_withDensityᵥ_bounded hN hφm hCφ
  rw [VectorMeasure.integral_add_vectorMeasure (hσint φ hφ) hNi,
    integral_withDensityᵥ_bounded hN hφm hCφ]
  have hc : (∫ z, φ.toCylinder z * N z ∂μ) = ∫ z, N z * φ.toCylinder z ∂μ :=
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [hc]
  have hlim : Tendsto (fun n => (∫ᵛ z, φ.toCylinder z ∂•(μ.withDensityᵥ (f n))) +
      ∫ z, Nn n z * φ.toCylinder z ∂μ) atTop
      (𝓝 ((∫ᵛ z, φ.toCylinder z ∂•σ) + ∫ z, N z * φ.toCylinder z ∂μ)) :=
    (h1 φ hφ).add (h2 φ)
  refine ge_of_tendsto' hlim (fun n => ?_)
  rw [integral_withDensityᵥ_bounded (hf n) hφm hCφ]
  have e1 := (hf n).mul_bdd hφm hCφ
  have e2 := (hNn n).mul_bdd hφm hCφ
  have : (∫ z, φ.toCylinder z * f n z ∂μ) + ∫ z, Nn n z * φ.toCylinder z ∂μ =
      ∫ z, φ.toCylinder z * (f n z + Nn n z) ∂μ := by
    rw [← integral_add (by simpa [mul_comm] using e1) e2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    ring
  rw [this]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hnonneg n] with z hz
  exact mul_nonneg (hφ0 z) hz

end Domination

section Initial

variable {d : ℕ}

/-- The positive Jordan part of a weak-* limit of functions `aₙ ≤ pₙ`, with `pₙ ⇀ p`, is dominated
by `p` (`main.tex` 2063-2068: "the positive part `u₀⁺` is absolutely continuous"). -/
theorem posPart_le_of_weak_limit (A : SignedMeasure (UnitAddTorus (Fin d)))
    (p : UnitAddTorus (Fin d) → ℝ) (hp : Integrable p (torusMeasure d))
    (hp0 : 0 ≤ᵐ[torusMeasure d] p)
    (a pn : ℕ → UnitAddTorus (Fin d) → ℝ)
    (ha : ∀ n, Integrable (a n) (torusMeasure d)) (hpn : ∀ n, Integrable (pn n) (torusMeasure d))
    (hle : ∀ n, a n ≤ᵐ[torusMeasure d] pn n)
    (h1 : ∀ ψ : C(UnitAddTorus (Fin d), ℝ),
      Tendsto (fun n => ∫ x, ψ x * a n x ∂torusMeasure d) atTop (𝓝 (∫ᵛ x, ψ x ∂•A)))
    (h2 : ∀ ψ : C(UnitAddTorus (Fin d), ℝ),
      Tendsto (fun n => ∫ x, ψ x * pn n x ∂torusMeasure d) atTop
        (𝓝 (∫ x, ψ x * p x ∂torusMeasure d))) :
    A.toJordanDecomposition.posPart ≤
      (torusMeasure d).withDensity (fun x => ENNReal.ofReal (p x)) := by
  set w := (torusMeasure d).withDensityᵥ p with hw
  have hbdd : ∀ ψ : UnitAddTorus (Fin d) →ᵇ ℝ, ∀ᵐ x ∂torusMeasure d, ‖ψ x‖ ≤ ‖ψ‖ :=
    fun ψ => Eventually.of_forall fun x => ψ.norm_coe_le_norm x
  have hnonneg : 0 ≤ w - A := by
    refine AnalysisBase.Lp.signedMeasure_nonneg_of_integral_nonneg _ (fun ψ hψ => ?_)
    have hwi : w.Integrable ψ :=
      integrable_withDensityᵥ_bounded hp ψ.continuous.aestronglyMeasurable (hbdd ψ)
    have hAi : A.Integrable ψ := by
      refine integrable_of_bounded_signed A ψ.continuous.aestronglyMeasurable (M := ‖ψ‖) ?_
      exact Eventually.of_forall fun x => ψ.norm_coe_le_norm x
    rw [VectorMeasure.integral_sub_vectorMeasure hwi hAi,
      integral_withDensityᵥ_bounded hp ψ.continuous.aestronglyMeasurable (hbdd ψ)]
    have hlim := (h2 ψ.toContinuousMap).sub (h1 ψ.toContinuousMap)
    have : 0 ≤ (∫ x, ψ x * p x ∂torusMeasure d) - ∫ᵛ x, ψ x ∂•A := by
      refine ge_of_tendsto' hlim (fun n => ?_)
      rw [← integral_sub]
      · refine integral_nonneg_of_ae ?_
        filter_upwards [hle n] with x hx
        have : ψ x * pn n x - ψ x * a n x = ψ x * (pn n x - a n x) := by ring
        show 0 ≤ ψ x * pn n x - ψ x * a n x
        rw [this]
        exact mul_nonneg (hψ x) (by linarith)
      · refine (hpn n).bdd_mul ψ.continuous.aestronglyMeasurable (hbdd ψ)
      · refine (ha n).bdd_mul ψ.continuous.aestronglyMeasurable (hbdd ψ)
    exact this
  have hdom : A ≤ w := by
    rw [VectorMeasure.le_iff]
    intro s hs
    have := (VectorMeasure.le_iff.1 hnonneg) s hs
    simp only [VectorMeasure.coe_zero, Pi.zero_apply, VectorMeasure.coe_sub, Pi.sub_apply] at this
    linarith
  refine Measure.le_iff.2 fun s hs => ?_
  exact AnalysisBase.BoundedVariation.posPart_le_of_le_withDensityᵥ hp hp0 hdom s hs

end Initial

section Extract

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

theorem fact_one_le_ofReal_of {r : ℝ} (h : 1 ≤ r) : Fact (1 ≤ ENNReal.ofReal r) :=
  ⟨by rw [ENNReal.one_le_ofReal]; exact h⟩

/-- Bounds on the `L¹`-norm of the data of one solution. -/
theorem bv_bounds {C : ℝ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    [Fact (1 ≤ ENNReal.ofReal α)]
    (u : SobolevGraph d T g)
    (h1 : (∫ z, ‖dx u z‖ ^ α ∂cylinderMeasure d T) ≤ C)
    (h3 : (∫ z, (max (-dt u z) 0) ^ bp β ∂cylinderMeasure d T) ≤ C)
    (h4 : (∫ z, |val u z| ∂cylinderMeasure d T) ≤ C)
    (h5 : (∫ z, max (dt u z) 0 ∂cylinderMeasure d T) ≤ C) :
    (∫ z, |val u z| ∂cylinderMeasure d T) + ‖dxL D u‖ +
      (((cylinderMeasure d T).withDensityᵥ (dt u)).variation univ).toReal ≤
      C + C ^ (1 / α) + (C + ((cylinderMeasure d T).real univ + C)) := by
  have hα0 : 0 < α := by linarith [D.hα]
  have hnorm : ‖dxL D u‖ ≤ C ^ (1 / α) := by
    refine norm_le_of_integral_le hα0 (dxL D u) ?_
    refine le_trans (le_of_eq ?_) h1
    refine integral_congr_ae ?_
    filter_upwards [dxL_ae D u] with z hz
    rw [hz]
  have hdt : Integrable (dt u) (cylinderMeasure d T) := by
    have hg1 : (1 : ℝ≥0∞) ≤ g := Fact.out
    exact (Lp.memLp (u.1 (some none))).integrable hg1
  rw [variation_withDensity_toReal hdt]
  have hneg : Integrable (fun z => max (-dt u z) 0) (cylinderMeasure d T) := hdt.neg.pos_part
  have hpos : Integrable (fun z => max (dt u z) 0) (cylinderMeasure d T) := hdt.pos_part
  have habs : ∀ z, |dt u z| = max (dt u z) 0 + max (-dt u z) 0 := fun z => by
    rcases le_total 0 (dt u z) with h | h
    · simp [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have e1 : (∫ z, |dt u z| ∂cylinderMeasure d T) =
      (∫ z, max (dt u z) 0 ∂cylinderMeasure d T) + ∫ z, max (-dt u z) 0 ∂cylinderMeasure d T := by
    simp only [habs]
    exact integral_add hpos hneg
  have e2 := integral_le_measure_add_pow D (μ := cylinderMeasure d T) (bp_gt_one D.hβ)
    (fun z => le_max_right _ _) hneg (integrable_neg_dt_pow D u)
  have : (∫ z, |dt u z| ∂cylinderMeasure d T) ≤ C + ((cylinderMeasure d T).real univ + C) := by
    rw [e1]; linarith
  linarith

/-- **Common extraction** (`main.tex` 2047-2068). -/
theorem extract_limits [Fact (1 ≤ ENNReal.ofReal α)] [Fact (1 ≤ ENNReal.ofReal (bp β))]
    (hAB : Alternative D) (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1)
    (mn : ℕ → CylinderLp d T b) (un : ℕ → SobolevGraph d T g)
    (hsol : ∀ n, Regularized D (ε n) (mn n) (un n)) : Nonempty (Limits D mn un) := by
  classical
  obtain ⟨C, hC, hb⟩ := uniform_bounds D hAB
  have hb' := fun n => hb (ε n) (hε n).1 (hε n).2 (mn n) (un n) (hsol n)
  set μ := cylinderMeasure d T with hμ
  have hα0 : 0 < α := by linarith [D.hα]
  have hβ0 : 0 < β := by linarith [D.hβ]
  have hbp0 : 0 < bp β := bp_pos D.hβ
  haveI : IsSeparable μ := isSeparable_of_sigmaFinite μ
  haveI : IsSeparable (torusMeasure d) := isSeparable_of_sigmaFinite _
  haveI hfβ : Fact (1 ≤ ENNReal.ofReal β) := fact_one_le_ofReal_of D D.hβ.le
  haveI hcj : (ENNReal.ofReal (bp β)).HolderConjugate (ENNReal.ofReal β) :=
    (holder_bp D.hβ).symm
  haveI hcj2 : b.HolderConjugate (ENNReal.ofReal (bp β)) := by
    rw [D.hb]; exact holder_bp D.hβ
  -- first extraction: BV compactness
  have hα1 : 1 < ENNReal.ofReal α := ENNReal.one_lt_ofReal.2 D.hα
  obtain ⟨k1, v, h, σ, hk1, hbv, hL1, hgw, hσ⟩ :=
    anisotropic_compactness (T := T) hα1 ENNReal.ofReal_lt_top
      (fun n => val (un n)) (fun n => dxL D (un n))
      (fun n => μ.withDensityᵥ (dt (un n))) (fun n => bv_of_sobolev D (un n))
      ⟨C + C ^ (1 / α) + (C + (μ.real univ + C)), fun n => by
        obtain ⟨-, h2, h3, h4, h5, -, -⟩ := hb' n
        exact bv_bounds D (hε n).1 (hε n).2 (un n) h2 h3 h4 h5⟩
  -- the densities
  have hbt : b ≠ ⊤ := by rw [D.hb]; exact ENNReal.ofReal_ne_top
  have hb1 : 1 < b := by rw [D.hb]; exact ENNReal.one_lt_ofReal.2 D.hβ
  have hm_nn : ∀ n, 0 ≤ᵐ[μ] mn n := fun n => (Lp.coeFn_nonneg _).2 (hsol n).1
  obtain ⟨k2, m₀, hk2, hm⟩ := exists_weak_subseq μ hb1 hbt (fun n => mn (k1 n))
    (R := C ^ (1 / β)) (fun n => by
      refine norm_le_of_integral_le' hβ0 D.hb (mn (k1 n)) ?_
      refine le_trans (le_of_eq (integral_congr_ae ?_)) (hb' (k1 n)).1
      filter_upwards [hm_nn (k1 n)] with z hz
      rw [Real.norm_of_nonneg hz])
  -- the negative parts
  have hq : 1 < ENNReal.ofReal (bp β) := ENNReal.one_lt_ofReal.2 (bp_gt_one D.hβ)
  have hneg_nn : ∀ n, 0 ≤ᵐ[μ] negL D (un n) := fun n => by
    filter_upwards [negL_ae D (un n)] with z hz
    rw [hz]; exact le_max_right _ _
  obtain ⟨k3, N, hk3, hN⟩ := exists_weak_subseq μ hq ENNReal.ofReal_ne_top
    (fun n => negL D (un (k1 (k2 n)))) (R := C ^ (1 / bp β)) (fun n => by
      refine norm_le_of_integral_le hbp0 (negL D (un (k1 (k2 n)))) ?_
      refine le_trans (le_of_eq (integral_congr_ae ?_)) (hb' (k1 (k2 n))).2.2.1
      filter_upwards [negL_ae D (un (k1 (k2 n)))] with z hz
      rw [hz, Real.norm_of_nonneg (le_max_right _ _)])
  -- the initial traces
  have hpos_nn : ∀ n, 0 ≤ᵐ[torusMeasure d] posInitL D (un n) := fun n => by
    filter_upwards [posInitL_ae D (un n)] with x hx
    rw [hx]; exact le_max_right _ _
  obtain ⟨k4, P, hk4, hP⟩ := exists_weak_subseq (torusMeasure d) hq ENNReal.ofReal_ne_top
    (fun n => posInitL D (un (k1 (k2 (k3 n))))) (R := C ^ (1 / bp β)) (fun n => by
      refine norm_le_of_integral_le hbp0 (posInitL D (un (k1 (k2 (k3 n))))) ?_
      refine le_trans (le_of_eq (integral_congr_ae ?_)) (hb' (k1 (k2 (k3 n)))).2.2.2.2.2.1
      filter_upwards [posInitL_ae D (un (k1 (k2 (k3 n))))] with x hx
      rw [hx, Real.norm_of_nonneg (le_max_right _ _)])
  -- initial traces as measures
  have hainteg : ∀ n, Integrable (initialTrace D.hT g (un n)) (torusMeasure d) := fun n =>
    (Lp.memLp _).integrable (by
      have hg1 : (1 : ℝ≥0∞) ≤ g := Fact.out
      exact hg1)
  have hR5 : ∀ n, ((torusMeasure d).withDensityᵥ (initialTrace D.hT g (un n))).variation.real
      univ ≤ (torusMeasure d).real univ + C + C := fun n => by
    obtain ⟨-, -, -, -, -, h6, h7⟩ := hb' n
    rw [measureReal_def, variation_withDensity_toReal (hainteg n)]
    have hpos : Integrable (fun x => max (initialTrace D.hT g (un n) x) 0) (torusMeasure d) :=
      (hainteg n).pos_part
    have hneg : Integrable (fun x => max (-initialTrace D.hT g (un n) x) 0) (torusMeasure d) :=
      (hainteg n).neg.pos_part
    have habs : ∀ x, |initialTrace D.hT g (un n) x| =
        max (initialTrace D.hT g (un n) x) 0 + max (-initialTrace D.hT g (un n) x) 0 :=
      fun x => by
        rcases le_total 0 (initialTrace D.hT g (un n) x) with h | h
        · simp [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        · simp [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    have e1 : (∫ x, |initialTrace D.hT g (un n) x| ∂torusMeasure d) =
        (∫ x, max (initialTrace D.hT g (un n) x) 0 ∂torusMeasure d) +
          ∫ x, max (-initialTrace D.hT g (un n) x) 0 ∂torusMeasure d := by
      simp only [habs]; exact integral_add hpos hneg
    have e2 := integral_le_measure_add_pow D (μ := torusMeasure d) (bp_gt_one D.hβ)
      (fun x => le_max_right _ _) hpos (integrable_slice_pos_pow D (left_mem_Icc.2 D.hT.le) (un n))
    rw [e1]; linarith
  obtain ⟨k5, A, hk5, hA⟩ := exists_subseq_signedMeasure_weakStar
    (fun n => (torusMeasure d).withDensityᵥ (initialTrace D.hT g (un (k1 (k2 (k3 (k4 n)))))))
    (C := (torusMeasure d).real univ + C + C) (fun n => hR5 _)
  -- the composed subsequence
  have hk : StrictMono (fun n => k1 (k2 (k3 (k4 (k5 n))))) :=
    hk1.comp (hk2.comp (hk3.comp (hk4.comp hk5)))
  have c2 := (hk2.comp (hk3.comp (hk4.comp hk5))).tendsto_atTop
  have c3 := (hk3.comp (hk4.comp hk5)).tendsto_atTop
  have c4 := (hk4.comp hk5).tendsto_atTop
  have c5 := hk5.tendsto_atTop
  have c1 := (hk1.comp (hk2.comp (hk3.comp (hk4.comp hk5)))).tendsto_atTop
  -- traces of the limit
  obtain ⟨a₀, bT, htr, -, -⟩ := bv_time_trace_green v h σ hbv
  -- the weak limit of the masses is nonnegative
  have hm0 : 0 ≤ᵐ[μ] m₀ := ae_nonneg_of_weak (p := b) (ENNReal.ofReal (bp β)) (μ := μ)
    (hweak := hm) (fun n => hm_nn _)
  have hN0 : 0 ≤ᵐ[μ] N := ae_nonneg_of_weak (p := ENNReal.ofReal (bp β)) (ENNReal.ofReal β)
    (μ := μ) (hweak := hN) (fun n => hneg_nn _)
  have hP0 : 0 ≤ᵐ[torusMeasure d] P := ae_nonneg_of_weak (p := ENNReal.ofReal (bp β))
    (ENNReal.ofReal β) (μ := torusMeasure d) (hweak := hP) (fun n => hpos_nn _)
  -- initial convergence
  have hinit : ∀ ψ : C(UnitAddTorus (Fin d), ℝ),
      Tendsto (fun n => ∫ x, ψ x * initialTrace D.hT g (un (k1 (k2 (k3 (k4 (k5 n)))))) x
        ∂torusMeasure d) atTop (𝓝 (∫ᵛ x, ψ x ∂•A)) := by
    intro ψ
    refine (hA ψ).congr (fun n => ?_)
    refine integral_withDensityᵥ_bounded (hainteg _) ψ.continuous.aestronglyMeasurable
      (C := ‖ψ‖) (Eventually.of_forall fun x => ψ.norm_coe_le_norm x)
  have hMLpβ : ∀ {f : UnitAddTorus (Fin d) → ℝ} {C' : ℝ}, Continuous f → (∀ x, ‖f x‖ ≤ C') →
      MemLp f (ENNReal.ofReal β) (torusMeasure d) := fun hc hC' =>
    (memLp_top_of_bound hc.aestronglyMeasurable _ (Eventually.of_forall hC')).mono_exponent
      le_top
  refine ⟨{
    k := fun n => k1 (k2 (k3 (k4 (k5 n))))
    strict := hk
    m := m₀
    m_nonneg := hm0
    mass_weak := fun ℓ => (hm ℓ).comp (hk3.comp (hk4.comp hk5)).tendsto_atTop
    u := v
    grad := h
    τ := σ
    bv := hbv
    a := a₀
    bT := bT
    traces := htr
    bulk := hL1.comp c2
    gradient_weak := fun ℓ => (hgw ℓ).comp c2
    negative_time := N
    negative_nonneg := hN0
    negative_weak := fun ℓ => (hN ℓ).comp (hk4.comp hk5).tendsto_atTop
    time_tests := fun φ hφ => (hσ φ hφ).comp c2
    time_domination := ?_
    initial := A
    initial_weak := hinit
    initial_positive := ?_ }⟩
  · have hdt_int : ∀ n, Integrable (dt (un n)) μ := fun n => by
      have hg1 : (1 : ℝ≥0∞) ≤ g := Fact.out
      exact (Lp.memLp ((un n).1 (some none))).integrable hg1
    refine time_domination_of_limit D.hT σ hbv.2.2.2.1
      (fun φ hφ => (hbv.2.2.2.2.1 φ hφ).1) (N : Q d → ℝ) ((Lp.memLp N).integrable hq.le)
      (fun n => dt (un (k1 (k2 (k3 (k4 (k5 n)))))))
      (fun n => negL D (un (k1 (k2 (k3 (k4 (k5 n)))))))
      (fun n => hdt_int _) (fun n => (Lp.memLp _).integrable hq.le) (fun n => ?_)
      (fun φ hφ => (hσ φ hφ).comp c2) (fun φ => ?_)
    · filter_upwards [negL_ae D (un (k1 (k2 (k3 (k4 (k5 n))))))] with z hz
      rw [hz]
      have := le_max_left (-dt (un (k1 (k2 (k3 (k4 (k5 n)))))) z) 0
      linarith
    · exact tendsto_pairing_of_weak (q := ENNReal.ofReal β) (g := fun n => negL D (un (k1 (k2 (k3 (k4 (k5 n)))))))
        (fun ℓ => (hN ℓ).comp (hk4.comp hk5).tendsto_atTop)
        ((φ.toCylinder_memLp_top T).mono_exponent le_top)
  · refine ⟨P, hP0, Lp.memLp P, ?_⟩
    refine posPart_le_of_weak_limit A P ((Lp.memLp P).integrable hq.le) hP0
      (fun n => initialTrace D.hT g (un (k1 (k2 (k3 (k4 (k5 n)))))))
      (fun n => posInitL D (un (k1 (k2 (k3 (k4 (k5 n)))))))
      (fun n => hainteg _) (fun n => (Lp.memLp _).integrable hq.le) (fun n => ?_) hinit
      (fun ψ => ?_)
    · filter_upwards [posInitL_ae D (un (k1 (k2 (k3 (k4 (k5 n))))))] with x hx
      rw [hx]; exact le_max_left _ _
    · have := tendsto_pairing_of_weak (q := ENNReal.ofReal β) (g := fun n => posInitL D (un (k1 (k2 (k3 (k4 (k5 n)))))))
        (fun ℓ => (hP ℓ).comp c5)
        (hMLpβ ψ.continuous (C' := ‖ψ‖) (fun x => ψ.norm_coe_le_norm x))
      simpa only [mul_comm] using this

end Extract

end

end Papers.GomesUcer2026
