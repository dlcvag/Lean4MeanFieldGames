/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxationInitial
import Papers.GomesRicciardi2026.RelaxationBulk
import Papers.GomesRicciardi2026.RelaxationLateral
import Papers.GomesRicciardi2026.DualityTheorem
import Papers.GomesRicciardi2026.DualityTransfer

/-!
# The relaxation theorem `thm:duality` (packet P8, paper 1731–1802)

Record: `docs/proposals/GR-RELAXATION.md`.

`FinalDuality` (1337): `inf_{(v,α) ∈ 𝒦} 𝒦(v,α) = inf_{v ∈ 𝓘} 𝓘(v)`. The inequality `≤` is
`relaxedValue_le_primalValue`. The inequality `≥` is the recovery argument of 1743–1790; it uses
`BoundaryHolder` (`RelaxationInitial.lean`, proved by `boundaryHolder`) at the initial term; the
bulk term (`RelaxationBulk`) and the lateral term (`RelaxationLateral`) need nothing else.

* `primalValue_le_relaxedValue_of_boundaryHolder`: the hard inequality, conditional on
  `BoundaryHolder`;
* `relaxedValue_eq_primalValue_of_boundaryHolder`: `FinalDuality`;
* `thm_duality_of_boundaryHolder`: `inf 𝒦 = inf 𝓘 = -min 𝓜`, with the minimizer of `dualityA`.

Tacit hypotheses, made explicit: `HypothesisPositive` (`m₀` and `j` bounded: the integrals
`∫ u₀ m₀`, `∫ j v` are those of `L¹` functions against bounded ones), `HypothesisEven` and
`HypothesisHolder` (the rectangular recovery lemma).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

/-- On a finite measure, `L^r` convergence to zero (`r ≥ 1`) implies `L¹` convergence to zero. -/
theorem tendsto_eLpNorm_one_of_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {r : ℝ} (hr : 1 ≤ r) {F : ℕ → α → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) μ)
    (h : Tendsto (fun n => eLpNorm (F n) (ENNReal.ofReal r) μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) 1 μ) atTop (𝓝 0) := by
  have hp : (1 : ENNReal) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  have hc : ∀ n, eLpNorm (F n) 1 μ ≤ eLpNorm (F n) (ENNReal.ofReal r) μ *
      μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal r).toReal) :=
    fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hF n)
  have hexp : 0 ≤ 1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal r).toReal := by
    rw [ENNReal.toReal_ofReal (by linarith)]
    simp only [ENNReal.toReal_one, div_one]
    have : 1 / r ≤ 1 := by rw [div_le_one (by linarith)]; exact hr
    linarith
  have hne : μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal r).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ _)
  have h2 : Tendsto (fun n => eLpNorm (F n) (ENNReal.ofReal r) μ *
      μ Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (ENNReal.ofReal r).toReal)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const h (Or.inr hne)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => bot_le) hc

section Main

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **The hard inequality of `FinalDuality`**, conditional on `BoundaryHolder`:
`inf_{𝓘} 𝓘 ≤ inf_{𝒦} 𝒦` (paper 1743–1790). -/
theorem primalValue_le_relaxedValue_of_boundaryHolder
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
    (hHe : HypothesisEven a b H) (hHold : HypothesisHolder a b H q r)
    (hBH : BoundaryHolder a b T H uT q r) :
    primalValue a b T f H m0 j uT ≤ relaxedValue a b T f H m0 j uT q r := by
  classical
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  obtain ⟨Cb, κ, hκ, hBH⟩ := hBH
  unfold relaxedValue
  refine le_iInf fun d => ?_
  by_cases hd : d.IsAdmissible a b T H uT q r
  swap
  · rw [ite_eq_right hd]; exact le_top
  rw [ite_eq_left hd]
  set X : ℝ := relaxedK a b T f m0 j d with hX
  obtain ⟨v, S, ε, hε, lam, hvT, hSs, hvineq, hv1, hS1, hvr, hε0, hεab, hε1, hinit, hlam⟩ :=
    recovery_sequence hp hHe hHold hd
  have hμ : IsFiniteMeasure (cylMeasure a b T) := inferInstance
  -- the sources are in `L^{q'}`
  have hSmem : ∀ n, MemLp (S n) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T) := by
    intro n
    have hc : IsCompact (closedCylinder a b T) := by
      rw [closedCylinder_eq_Icc_gen]; exact isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (hSs n).continuous.continuousOn
    refine MemLp.of_bound (hSs n).continuous.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    exact hB z (cylinder_subset_closedCylinder a b T hz)
  -- bulk
  have hbulk := tendsto_integral_Fstar hp hSmem hd.alpha_mem hS1
  have hbulk_le : ∀ n, (∫ z, Fstar f z.1 z.2 (-((v n).dt z) + H z.2 ((v n).grad z))
      ∂(cylMeasure a b T)) ≤ ∫ z, Fstar f z.1 z.2 (S n z) ∂(cylMeasure a b T) := by
    intro n
    refine integral_mono_ae (GG_Aop_eq hp (v n)).1 (integrable_Fstar_comp hp (hSmem n)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    exact Fstar_monotone hp (Ioo_subset_Icc_self hz.1) hz.2 (hvineq n z hz)
  -- lateral
  have hjm : AEStronglyMeasurable j (lateralMeasure a b T) := by
    have h := hp.j_continuous.aestronglyMeasurable (μ := lateralMeasure a b T)
      (measurableSet_lateralSet a b T)
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_lateralSet a b T (fun i => (hab i).le))] at h
  have hjtop : MemLp j ⊤ (lateralMeasure a b T) := by
    refine MemLp.of_bound hjm Cd ?_
    filter_upwards [ae_lateralSet a b T (fun i => (hab i).le)] with z hz
    obtain ⟨h1, h2⟩ := hpos.j_bounds z hz
    rw [Real.norm_of_nonneg (le_trans (by have := hpos.C_pos; positivity) h1)]
    exact h2
  have hg1 : ∀ i, Tendsto (fun n => eLpNorm (fun z => (v n).grad z i - d.g z i) 1
      (cylMeasure a b T)) atTop (𝓝 0) := by
    intro i
    refine tendsto_eLpNorm_one_of_rpow hp.r_gt.le (fun n => ?_) (hvr i)
    refine AEStronglyMeasurable.sub ?_ (hd.bv.integrable_g i).aestronglyMeasurable
    have hcont : ContinuousOn (fun z => (v n).grad z i) (cylinder a b T) :=
      ((v n).continuousOn_grad_Icc i).mono (fun z hz => by
        have := cylinder_subset_closedCylinder a b T hz
        rwa [closedCylinder_eq_Icc_gen] at this)
    exact hcont.aestronglyMeasurable (measurableSet_cylinder a b T)
  have hlat := tendsto_lateral_of_C1_gen hp.dim_pos hab hT hjtop hd.bv hv1 hg1
  -- the target
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
  obtain ⟨R, hXR, hRy⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  have hXR' : X < R := by exact_mod_cast hXR
  refine le_trans ?_ hRy.le
  set δ : ℝ := (R - X) / 4 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hini := fun δ hδ => initial_liminf hp hpos hHe hd hlam hκ (hBH d hd) hε hεab hε1 hε0
    hinit δ hδ
  obtain ⟨n, h1, h2, h3⟩ := ((hbulk.eventually (gt_mem_nhds (lt_add_of_pos_right
    (∫ z, Fstar f z.1 z.2 (d.α z) ∂(cylMeasure a b T)) hδ))).and
    ((hini δ hδ).and (hlat.eventually (lt_mem_nhds (sub_lt_self
    (∫ z, j z * d.uLat z ∂(lateralMeasure a b T)) hδ))))).exists
  have hv : primalValue a b T f H m0 j uT ≤ ((primalI f H m0 j (v n) : ℝ) : EReal) := by
    unfold primalValue
    refine (iInf_le _ (v n)).trans ?_
    rw [ite_eq_left (hvT n)]
  refine hv.trans ?_
  rw [EReal.coe_le_coe_iff]
  have hb := hbulk_le n
  unfold primalI
  have hXe : X = (∫ z, Fstar f z.1 z.2 (d.α z) ∂(cylMeasure a b T)) -
      (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) - ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) :=
    rfl
  have h1' := h1
  have h2' := h2
  have h3' := h3
  linarith

/-- **`FinalDuality`** (paper 1337): `inf_𝒦 𝒦 = inf_𝓘 𝓘`, conditional on `BoundaryHolder`
(proved by `boundaryHolder`; see `relaxationHolds_unconditional`). -/
theorem relaxedValue_eq_primalValue_of_boundaryHolder
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
    (hHe : HypothesisEven a b H) (hHold : HypothesisHolder a b H q r)
    (hBH : BoundaryHolder a b T H uT q r) :
    relaxedValue a b T f H m0 j uT q r = primalValue a b T f H m0 j uT := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hp.dim_pos; omega⟩
  exact le_antisymm (relaxedValue_le_primalValue hp)
    (primalValue_le_relaxedValue_of_boundaryHolder hp hpos hHe hHold hBH)

/-- **`thm:duality`** (paper 1100–1121 with `FinalDuality`), conditional on `BoundaryHolder`:
there is a minimizer `(m,w)` of `𝓜` over `𝓜`, of finite action, and
`inf 𝒦 = inf 𝓘 = -min 𝓜`. -/
theorem thm_duality_of_boundaryHolder
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
    (hHe : HypothesisEven a b H) (hHold : HypothesisHolder a b H q r)
    (hBH : BoundaryHolder a b T H uT q r) :
    ∃ (m : SpaceTime N → ℝ) (w : SpaceTime N → Point N),
      IsAdmissible a b T m0 j m w ∧ actionM a b T f H m0 j uT m w < ⊤ ∧
      (∀ m' w', IsAdmissible a b T m0 j m' w' →
        actionM a b T f H m0 j uT m w ≤ actionM a b T f H m0 j uT m' w') ∧
      relaxedValue a b T f H m0 j uT q r = primalValue a b T f H m0 j uT ∧
      primalValue a b T f H m0 j uT = -(actionM a b T f H m0 j uT m w) ∧
      relaxedValue a b T f H m0 j uT q r = -(actionM a b T f H m0 j uT m w) ∧
      dualValue a b T f H m0 j uT = actionM a b T f H m0 j uT m w := by
  obtain ⟨m, w, hadm, hfin, hmin, hval⟩ := dualityA hp hpos
  have heq := relaxedValue_eq_primalValue_of_boundaryHolder hp hpos hHe hHold hBH
  refine ⟨m, w, hadm, hfin, hmin, heq, hval, heq.trans hval, ?_⟩
  refine le_antisymm (iInf_le_of_le ⟨(m, w), hadm⟩ le_rfl) (le_iInf fun p => ?_)
  exact hmin p.1.1 p.1.2 p.2

end Main

end GomesRicciardiChallenge
end
