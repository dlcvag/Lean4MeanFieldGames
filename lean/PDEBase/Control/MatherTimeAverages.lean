/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.MatherMeasures
import PDEBase.Control.EulerLagrangeFlow
import PDEBase.Control.BackwardCharacteristics
import PDEBase.Control.MinimizerSpeedBoundTorus
import PDEBase.Control.AubryLagrangianHamiltonian
import AnalysisBase.Sobolev.TorusDensity
import PDEBase.HamiltonJacobi.AubrySet.Compact

/-!
# Time averages along backward characteristics and the existence of Mather measures

Helper file for `PDEBase.Control.MatherMeasures`: constructs the time-average measures `μ_t`
along a calibrated backward characteristic and extracts a narrow cluster point `μ` that is
flow-invariant, supported in a compact phase-space cylinder, and attains `∫ L dμ = -c`.

This supplies the analytic core of Theorem 7.9 (`chapter-weakkam.tex`, lines 355–397) and
Theorem 7.14 (`chapter-weakkam.tex`, lines 483–509) of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, filling three steps left implicit in the book:
1. the backward characteristic `ξ` from Theorem 6.11 is an action minimizer on every compact
   subinterval `[a, b] ⊆ (-∞, 0]`, giving a uniform speed bound via `minimizer_speed_bound_torus`
   and agreement with a global Euler–Lagrange orbit on `ℝ`;
2. compactness of `{μ_t}` via Prokhorov's theorem in `𝕋ⁿ × B̄(0, C)`;
3. full flow invariance `Φ_t# μ = μ` for both `t ≥ 0` and `t < 0` via the group law.

## Main declarations

* `PDEBase.Control.continuous_torusLagrangian`: continuity of `torusLagrangian L`.
* `PDEBase.Control.continuous_torusEulerLagrangeFlow`: joint continuity of `torusEulerLagrangeFlow`.
* `PDEBase.Control.torusEulerLagrangeFlow_add`: the group law on `𝕋ⁿ × ℝⁿ`.
* `PDEBase.Control.isFlowInvariant_of_forall_integral_nonneg`: checking invariance for `t ≥ 0`.
* `PDEBase.Control.exists_timeAverage_matherMeasure`: the minimizing flow-invariant measure built
  as a narrow limit of time averages along a backward characteristic.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric intervalIntegral

open scoped BoundedContinuousFunction NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

open AnalysisBase.Domains PDEBase.HamiltonJacobi

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-! ### Continuity and group law of the torus flow -/

private lemma periodic_section_quotient' {E : Type*} {f : Euc n → E} (hf : IsPeriodic f)
    (x : Euc n) : f (torusSection n (torusQuotient n x)) = f x := by
  have h : torusQuotient n (torusSection n (torusQuotient n x)) = torusQuotient n x :=
    (cellEquiv n).symm_apply_apply (torusQuotient n x)
  obtain ⟨k, hk⟩ := (torusQuotient_eq_iff _ _).1 h
  rw [hk]
  exact hf k x

/-- The projection `(x, v) ↦ ([x], v)` from `ℝⁿ × ℝⁿ` to `𝕋ⁿ × ℝⁿ` is an open quotient map. -/
lemma torusPhaseProj_isOpenQuotientMap (n : ℕ) : IsOpenQuotientMap (torusPhaseProj n) := by
  change IsOpenQuotientMap (Prod.map (torusQuotient n) id)
  exact (AnalysisBase.Sobolev.TorusDensity.torusQuotient_isOpenQuotientMap n).prodMap
    IsOpenQuotientMap.id

/-- A continuous `ℤⁿ`-periodic function descends continuously to the torus via `torusSection`. -/
lemma continuous_torusLiftFn {E : Type*} [TopologicalSpace E] {f : Euc n → E}
    (hf : Continuous f) (hper : IsPeriodic f) :
    Continuous (fun q : UnitAddTorus (Fin n) => f (torusSection n q)) := by
  have hq : IsQuotientMap (torusQuotient n) :=
    (AnalysisBase.Sobolev.TorusDensity.torusQuotient_isOpenQuotientMap n).isQuotientMap
  rw [hq.continuous_iff]
  change Continuous (fun x : Euc n => f (torusSection n (torusQuotient n x)))
  have hfn : (fun x : Euc n => f (torusSection n (torusQuotient n x))) = f :=
    funext (periodic_section_quotient' hper)
  rw [hfn]
  exact hf

/-- For a periodic Tonelli Lagrangian `L`, `torusLagrangian L` is continuous on `𝕋ⁿ × ℝⁿ`. -/
lemma continuous_torusLagrangian (hL : IsPeriodicTonelli L θ) :
    Continuous (torusLagrangian L) := by
  rw [(torusPhaseProj_isOpenQuotientMap n).isQuotientMap.continuous_iff]
  change Continuous (fun z : Euc n × Euc n => torusLagrangian L (torusPhaseProj n z))
  have hfn : (fun z : Euc n × Euc n => torusLagrangian L (torusPhaseProj n z)) =
      Function.uncurry L := by
    ext ⟨x, v⟩
    change L (torusSection n (torusQuotient n x)) v = L x v
    rw [periodic_section_quotient' (hL.periodic v) x]
  rw [hfn]
  exact hL.contDiff.continuous

/-- The torus flow commutes with `torusPhaseProj`. -/
lemma torusEulerLagrangeFlow_proj (hL : IsPeriodicTonelli L θ) (t : ℝ) (z : Euc n × Euc n) :
    torusEulerLagrangeFlow L t (torusPhaseProj n z) =
      torusPhaseProj n (eulerLagrangeFlow L t z) := by
  unfold torusEulerLagrangeFlow torusPhaseLift torusPhaseProj
  simp only
  have h : torusQuotient n (torusSection n (torusQuotient n z.1)) = torusQuotient n z.1 :=
    (cellEquiv n).symm_apply_apply (torusQuotient n z.1)
  obtain ⟨k, hk⟩ := (torusQuotient_eq_iff _ _).1 h
  change torusPhaseProj n (eulerLagrangeFlow L t (torusSection n (torusQuotient n z.1), z.2)) =
    torusPhaseProj n (eulerLagrangeFlow L t z)
  rw [hk, eulerLagrangeFlow_periodic hL k t z]
  unfold torusPhaseProj
  simp only [Prod.mk.injEq, and_true]
  exact torusQuotient_integer n (eulerLagrangeFlow L t z).1 k

/-- The flow `(t, q) ↦ Φ_t(q)` is jointly continuous on `ℝ × 𝕋ⁿ × ℝⁿ`. -/
lemma continuous_torusEulerLagrangeFlow (hL : IsPeriodicTonelli L θ) :
    Continuous (fun p : ℝ × TorusPhase n => torusEulerLagrangeFlow L p.1 p.2) := by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (torusPhaseProj n)) :=
    IsOpenQuotientMap.id.prodMap (torusPhaseProj_isOpenQuotientMap n)
  rw [hq.isQuotientMap.continuous_iff]
  change Continuous (fun p : ℝ × (Euc n × Euc n) =>
    torusEulerLagrangeFlow L p.1 (torusPhaseProj n p.2))
  have hfn : (fun p : ℝ × (Euc n × Euc n) =>
      torusEulerLagrangeFlow L p.1 (torusPhaseProj n p.2)) =
      fun p => torusPhaseProj n (eulerLagrangeFlow L p.1 p.2) := by
    funext ⟨t, z⟩
    exact torusEulerLagrangeFlow_proj hL t z
  rw [hfn]
  have hproj : Continuous (torusPhaseProj n) :=
    ((continuous_torusQuotient n).comp continuous_fst).prodMk continuous_snd
  exact hproj.comp (continuous_eulerLagrangeFlow hL)

/-- At time `0`, `torusEulerLagrangeFlow L 0` is the identity on `𝕋ⁿ × ℝⁿ`. -/
lemma torusEulerLagrangeFlow_zero (hL : IsPeriodicTonelli L θ) (q : TorusPhase n) :
    torusEulerLagrangeFlow L 0 q = q := by
  unfold torusEulerLagrangeFlow
  obtain ⟨γ, ⟨hγ, h0, hd0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL (torusPhaseLift n q)
  have hfl : eulerLagrangeFlow L 0 (torusPhaseLift n q) = torusPhaseLift n q := by
    rw [eulerLagrangeFlow_eq hL hγ h0 hd0 0, h0, hd0]
  rw [hfl]
  unfold torusPhaseProj torusPhaseLift
  simp only
  ext i
  · change (torusQuotient n (torusSection n q.1)) i = q.1 i
    have hi : (torusQuotient n (torusSection n q.1)) i =
        ((cellEquiv n).symm (cellEquiv n q.1)) i := rfl
    rw [hi, (cellEquiv n).symm_apply_apply]
  · simp

/-- The group law on `𝕋ⁿ × ℝⁿ`: `Φ_{s+t} = Φ_s ∘ Φ_t`. -/
lemma torusEulerLagrangeFlow_add (hL : IsPeriodicTonelli L θ) (s t : ℝ) (q : TorusPhase n) :
    torusEulerLagrangeFlow L (s + t) q =
      torusEulerLagrangeFlow L s (torusEulerLagrangeFlow L t q) := by
  unfold torusEulerLagrangeFlow
  rw [eulerLagrangeFlow_add hL s t (torusPhaseLift n q)]
  exact (torusEulerLagrangeFlow_proj hL s (eulerLagrangeFlow L t (torusPhaseLift n q))).symm

/-- For a finite measure on `𝕋ⁿ × ℝⁿ`, testing flow invariance against bounded continuous
functions for `t ≥ 0` implies `IsFlowInvariant` for all `t ∈ ℝ`. -/
lemma isFlowInvariant_of_forall_integral_nonneg (hL : IsPeriodicTonelli L θ)
    {μ : Measure (TorusPhase n)} [IsFiniteMeasure μ]
    (h : ∀ t : ℝ, 0 ≤ t → ∀ ψ : TorusPhase n →ᵇ ℝ,
      ∫ q, ψ (torusEulerLagrangeFlow L t q) ∂μ = ∫ q, ψ q ∂μ) :
    IsFlowInvariant L μ := by
  have hflow_cont : ∀ t : ℝ, Continuous (torusEulerLagrangeFlow L t) := fun t =>
    (continuous_torusEulerLagrangeFlow hL).comp (continuous_const.prodMk continuous_id)
  have hall : ∀ t : ℝ, ∀ ψ : TorusPhase n →ᵇ ℝ,
      ∫ q, ψ (torusEulerLagrangeFlow L t q) ∂μ = ∫ q, ψ q ∂μ := by
    intro t ψ
    rcases le_or_gt 0 t with ht | ht
    · exact h t ht ψ
    · let φ_cmap : C(TorusPhase n, ℝ) :=
        ⟨fun q => ψ (torusEulerLagrangeFlow L t q), ψ.continuous.comp (hflow_cont t)⟩
      let φ : TorusPhase n →ᵇ ℝ := BoundedContinuousFunction.mkOfBound φ_cmap (2 * ‖ψ‖)
        fun x y => by
          change dist (ψ (torusEulerLagrangeFlow L t x)) (ψ (torusEulerLagrangeFlow L t y)) ≤
            2 * ‖ψ‖
          calc dist (ψ _) (ψ _) ≤ ‖ψ _‖ + ‖ψ _‖ := dist_le_norm_add_norm _ _
            _ ≤ ‖ψ‖ + ‖ψ‖ := add_le_add (ψ.norm_coe_le_norm _) (ψ.norm_coe_le_norm _)
            _ = 2 * ‖ψ‖ := by ring
      have hnt := h (-t) (by linarith) φ
      have hcomp : (fun q => φ (torusEulerLagrangeFlow L (-t) q)) = ψ := by
        funext q
        change ψ (torusEulerLagrangeFlow L t (torusEulerLagrangeFlow L (-t) q)) = ψ q
        rw [← torusEulerLagrangeFlow_add hL t (-t) q, add_neg_cancel,
          torusEulerLagrangeFlow_zero hL q]
      rw [hcomp] at hnt
      exact hnt.symm
  intro t
  have hmeas : Measurable (torusEulerLagrangeFlow L t) := (hflow_cont t).measurable
  refine ⟨hmeas, ?_⟩
  have : IsFiniteMeasure (μ.map (torusEulerLagrangeFlow L t)) := inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun ψ => ?_
  rw [integral_map hmeas.aemeasurable ψ.continuous.aestronglyMeasurable]
  exact hall t ψ

/-! ### Backward characteristics as action minimizers and global Euler–Lagrange curves -/

private lemma path_shift_eq_xi {n : ℕ} {ξ : ℝ → Euc n} (hξ : ContDiffOn ℝ 1 ξ (Iic 0))
    {a b : ℝ} (_hab : a < b) (hb0 : b ≤ 0) {s : ℝ} (hs : s ∈ Icc 0 (b - a)) :
    path (ξ a) 0 (fun r => derivWithin ξ (Iic 0) (a + r)) s = ξ (a + s) := by
  let f : ℝ → Euc n := fun r => ξ (a + r)
  let f' : ℝ → Euc n := fun r => derivWithin ξ (Iic 0) (a + r)
  have hf_cd : ContDiffOn ℝ 1 f (Icc 0 s) := by
    have haff : ContDiff ℝ 1 (fun r : ℝ => a + r) := contDiff_const.add contDiff_id
    refine hξ.comp haff.contDiffOn fun r hr => ?_
    change a + r ≤ 0
    linarith [hr.2, hs.2, hb0]
  have hf_cont : ContinuousOn f (Icc 0 s) := hf_cd.continuousOn
  have hf'_cont : ContinuousOn f' (Icc 0 (b - a)) := by
    have hderiv_cont : ContinuousOn (derivWithin ξ (Iic 0)) (Iic 0) :=
      (hξ.continuousOn_derivWithin (uniqueDiffOn_Iic 0) le_rfl)
    refine hderiv_cont.comp (continuous_const.add continuous_id).continuousOn fun r hr => ?_
    change a + r ≤ 0
    linarith [hr.2, hb0]
  have hf_deriv : ∀ r ∈ Ioo 0 s, HasDerivAt f (f' r) r := by
    intro r hr
    have hmem : a + r ∈ Iio 0 := by
      change a + r < 0
      linarith [hr.2, hs.2, hb0]
    have hnhds : Iic (0 : ℝ) ∈ 𝓝 (a + r) := Iic_mem_nhds hmem
    have hd_ξ : HasDerivAt ξ (derivWithin ξ (Iic 0) (a + r)) (a + r) :=
      ((hξ.differentiableOn one_ne_zero _ (mem_Iic.mpr hmem.le)).hasDerivWithinAt).hasDerivAt
        hnhds
    have hadd : HasDerivAt (fun t : ℝ => a + t) 1 r := by
      simpa using (hasDerivAt_id r).const_add a
    convert hd_ξ.scomp r hadd using 1 <;> [rfl; (simp only [one_smul]; rfl)]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hf_cont hf_deriv
    ((hf'_cont.mono (Icc_subset_Icc le_rfl hs.2)).mono (by rw [uIcc_of_le hs.1])).intervalIntegrable
  unfold path
  change ξ a + ∫ r in (0 : ℝ)..s, f' r = f s
  rw [hint]
  simp [f]

private lemma shifted_isActionMinimizer (hL : IsPeriodicTonelli L θ)
    {c : ℝ} {v : Euc n → ℝ} (hv_cont : Continuous v) (hv_per : IsPeriodic v)
    (hv : IsCellSolution (hamOfTonelli L) 0 c v)
    {ξ : ℝ → Euc n} (hξ : ContDiffOn ℝ 1 ξ (Iic 0))
    (hcal : ∀ t₂ t₁ : ℝ, t₂ < t₁ → t₁ ≤ 0 →
      v (ξ t₁) - v (ξ t₂) = ∫ t in t₂..t₁, (L (ξ t) (derivWithin ξ (Iic 0) t) + c))
    {a b : ℝ} (hab : a < b) (hb0 : b ≤ 0) :
    IsActionMinimizer L (b - a) (ξ a) (fun r => derivWithin ξ (Iic 0) (a + r)) := by
  let T : ℝ := b - a
  have hT : 0 < T := sub_pos.mpr hab
  let ω : ℝ → Euc n := fun r => derivWithin ξ (Iic 0) (a + r)
  have hω_cont : ContinuousOn ω (Icc 0 T) := by
    have hderiv_cont : ContinuousOn (derivWithin ξ (Iic 0)) (Iic 0) :=
      hξ.continuousOn_derivWithin (uniqueDiffOn_Iic 0) le_rfl
    refine hderiv_cont.comp (continuous_const.add continuous_id).continuousOn fun r hr => ?_
    change a + r ≤ 0
    linarith [hr.2, hb0]
  have hω_adm : Admissible 2 T 0 ω := by
    unfold Admissible
    rw [show ENNReal.ofReal 2 = (2 : ENNReal) by norm_num]
    have hcont : ContinuousOn (fun r => ‖ω r‖ ^ 2) (Icc 0 T) := hω_cont.norm.pow 2
    have hint : IntervalIntegrable (fun r => ‖ω r‖ ^ 2) volume 0 T :=
      (hcont.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
    exact MeasureTheory.memLp_two_iff_integrable_sq_norm
      (hω_cont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) |>.2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hint)
  have hpath : ∀ s ∈ Icc 0 T, path (ξ a) 0 ω s = ξ (a + s) := fun s hs =>
    path_shift_eq_xi hξ hab hb0 hs
  have hL_cont : ContinuousOn (fun s => L (path (ξ a) 0 ω s) (ω s)) (Icc 0 T) := by
    have hpath_cont : ContinuousOn (path (ξ a) 0 ω) (Icc 0 T) :=
      continuousOn_path_Icc (by norm_num) hT.le hω_adm (ξ a)
    exact hL.contDiff.continuous.comp_continuousOn (hpath_cont.prodMk hω_cont)
  have hL_int : IntervalIntegrable (fun s => L (path (ξ a) 0 ω s) (ω s)) volume 0 T :=
    (hL_cont.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
  refine ⟨hT, hω_adm, hL_int, fun ω' hω'_adm hL'_int ⟨k, hk⟩ => ?_⟩
  have hω'_int : IntervalIntegrable ω' volume 0 T :=
    admissible_intervalIntegrable (by norm_num) hT.le hω'_adm
  have hend_ω : path (ξ a) 0 ω T = ξ b := by
    rw [hpath T ⟨hT.le, le_rfl⟩]
    congr 1
    ring
  have hWK := laxOleinikSemigroup_of_isCellSolution hL hv_cont hv_per hv T hT.le
    (ξ b + latticeVec k)
  obtain ⟨Klb, _, hKlb⟩ := hL.lower_bound
  obtain ⟨Mv_raw, hMv⟩ := exists_bound_periodic_prod (f := fun z : Euc n × Euc n => v z.1)
    (hv_cont.comp continuous_fst) (fun k y _ => hv_per k y) 0
  let Mv : ℝ := max Mv_raw 0
  have hMv' : ∀ z, |v z| ≤ Mv := fun z =>
    (by simpa using hMv z 0 (by simp : ‖(0 : Euc n)‖ ≤ 0) : |v z| ≤ Mv_raw).trans (le_max_left _ _)
  have hv_lb : ∀ z, -Mv ≤ v z := fun z => by
    linarith [(abs_le.mp (hMv' z)).1]
  have hpath_rev : ∀ r ∈ Icc 0 T,
      path (ξ b + latticeVec k) T ω' r = path (ξ a) 0 ω' r := by
    intro r hr
    have hr0 := hω'_int.mono_set
      (by rw [uIcc_of_le hr.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl hr.2)
    have hrt := hω'_int.mono_set
      (by rw [uIcc_of_le hr.2, uIcc_of_le hT.le]; exact Icc_subset_Icc hr.1 le_rfl)
    have hadd : (∫ σ in (0 : ℝ)..r, ω' σ) + ∫ σ in r..T, ω' σ =
        ∫ σ in (0 : ℝ)..T, ω' σ :=
      intervalIntegral.integral_add_adjacent_intervals hr0 hrt
    have hk' : ξ b + latticeVec k = ξ a + ∫ σ in (0 : ℝ)..T, ω' σ := by
      calc ξ b + latticeVec k = path (ξ a) 0 ω T + latticeVec k := by rw [hend_ω]
        _ = path (ξ a) 0 ω' (b - a) := hk.symm
        _ = ξ a + ∫ σ in (0 : ℝ)..T, ω' σ := rfl
    unfold path
    rw [hk', ← hadd, intervalIntegral.integral_symm r T]
    abel
  have hcadm' : CauchyAdmissible L (ξ b + latticeVec k) T ω' := by
    refine ⟨hω'_int, hL'_int.congr fun r hr => ?_⟩
    rw [uIoc_of_le hT.le] at hr
    rw [hpath_rev r ⟨hr.1.le, hr.2⟩]
  have hle : laxOleinikSemigroup L T v (ξ b + latticeVec k) ≤
      cauchyAction L v (ξ b + latticeVec k) T ω' :=
    cauchyValue_le_action hKlb hv_lb hT.le hcadm'
  have hca : cauchyAction L v (ξ b + latticeVec k) T ω' = lagAction L T (ξ a) ω' + v (ξ a) := by
    unfold cauchyAction lagAction
    rw [hpath_rev 0 ⟨le_rfl, hT.le⟩]
    have hp0 : path (ξ a) 0 ω' 0 = ξ a := by simp [path]
    rw [hp0]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hT.le] at hr
    rw [hpath_rev r hr]
  have hcal_shift : v (ξ b) - v (ξ a) = lagAction L T (ξ a) ω + c * T := by
    rw [hcal a b hab hb0]
    have h1 : (∫ t in a..b, (L (ξ t) (derivWithin ξ (Iic 0) t) + c)) =
        (∫ t in a..b, L (ξ t) (derivWithin ξ (Iic 0) t)) + c * T := by
      rw [intervalIntegral.integral_add]
      · simp [intervalIntegral.integral_const, T]; ring
      · have hsub : Icc a b ⊆ Iic 0 := fun t ht => ht.2.trans hb0
        have hcomp : ContinuousOn (fun t => L (ξ t) (derivWithin ξ (Iic 0) t)) (Icc a b) := by
          have hderiv_cont : ContinuousOn (derivWithin ξ (Iic 0)) (Iic 0) :=
            hξ.continuousOn_derivWithin (uniqueDiffOn_Iic 0) le_rfl
          exact hL.contDiff.continuous.comp_continuousOn
            ((hξ.continuousOn.mono hsub).prodMk (hderiv_cont.mono hsub))
        exact (hcomp.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
      · exact intervalIntegrable_const
    have h2 : (∫ t in a..b, L (ξ t) (derivWithin ξ (Iic 0) t)) = lagAction L T (ξ a) ω := by
      unfold lagAction
      have hshift := intervalIntegral.integral_comp_add_left
        (fun r => L (ξ r) (derivWithin ξ (Iic 0) r)) a (a := 0) (b := T)
      have hb_eq : a + T = b := by ring
      rw [add_zero, hb_eq] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hT.le] at hr
      rw [hpath r hr]
    rw [h1, h2]
  have hv_per_k : v (ξ b + latticeVec k) = v (ξ b) := hv_per k (ξ b)
  linarith

private lemma backward_characteristic_speed_bound (hL : IsPeriodicTonelli L θ)
    {c : ℝ} {v : Euc n → ℝ} (hv_cont : Continuous v) (hv_per : IsPeriodic v)
    (hv : IsCellSolution (hamOfTonelli L) 0 c v)
    {ξ : ℝ → Euc n} (hξ : ContDiffOn ℝ 1 ξ (Iic 0))
    (hcal : ∀ t₂ t₁ : ℝ, t₂ < t₁ → t₁ ≤ 0 →
      v (ξ t₁) - v (ξ t₂) = ∫ t in t₂..t₁, (L (ξ t) (derivWithin ξ (Iic 0) t) + c)) :
    ∃ C > 0, ∀ s ≤ (0 : ℝ), ‖derivWithin ξ (Iic 0) s‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := minimizer_speed_bound_torus hL zero_lt_one
  refine ⟨C, hC0, fun s hs0 => ?_⟩
  have hmin := shifted_isActionMinimizer hL hv_cont hv_per hv hξ hcal (a := s - 1) (b := s)
    (by linarith) hs0
  have hT : s - (s - 1) = 1 := by ring
  rw [hT] at hmin
  have hbound := hC (ξ (s - 1)) (fun r => derivWithin ξ (Iic 0) (s - 1 + r)) hmin 1
    ⟨zero_le_one, le_rfl⟩
  have hpath_eq : ∀ r ∈ Icc (0 : ℝ) 1,
      path (ξ (s - 1)) 0 (fun t => derivWithin ξ (Iic 0) (s - 1 + t)) r = ξ (s - 1 + r) := by
    intro r hr
    simpa [hT] using path_shift_eq_xi hξ (a := s - 1) (b := s) (by linarith) hs0
      (by simpa [hT] using hr)
  have hd_path : HasDerivWithinAt (fun r => ξ (s - 1 + r))
      (derivWithin ξ (Iic 0) s) (Icc 0 1) 1 := by
    have hcomp : ContDiffOn ℝ 1 (fun r => ξ (s - 1 + r)) (Icc 0 1) := by
      refine hξ.comp (contDiff_const.add contDiff_id).contDiffOn fun r hr => ?_
      change s - 1 + r ≤ 0
      linarith [hr.2, hs0]
    have hsub : (fun r : ℝ => s - 1 + r) '' Icc (0 : ℝ) 1 ⊆ Iic 0 := by
      rintro _ ⟨r, hr, rfl⟩
      exact mem_Iic.mpr (by linarith [hr.2, hs0])
    have hd_ξ : HasDerivWithinAt ξ (derivWithin ξ (Iic 0) (s - 1 + 1)) (Iic 0) (s - 1 + 1) :=
      (hξ.differentiableOn one_ne_zero _ (mem_Iic.mpr (by linarith))).hasDerivWithinAt
    have hadd : HasDerivWithinAt (fun r : ℝ => s - 1 + r) 1 (Icc 0 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).const_add (s - 1)).hasDerivWithinAt
    have h1 := hd_ξ.scomp 1 hadd (fun r hr => mem_Iic.mpr (by linarith [hr.2, hs0]))
    simp only [one_smul, sub_add_cancel] at h1
    exact h1
  have hd_p : HasDerivWithinAt
      (path (ξ (s - 1)) 0 (fun t => derivWithin ξ (Iic 0) (s - 1 + t)))
      (derivWithin ξ (Iic 0) s) (Icc 0 1) 1 :=
    hd_path.congr (fun r hr => hpath_eq r hr) (by simpa using hpath_eq 1 ⟨zero_le_one, le_rfl⟩)
  rw [hd_p.derivWithin (uniqueDiffOn_Icc zero_lt_one _ ⟨zero_le_one, le_rfl⟩)] at hbound
  exact hbound

private lemma backward_characteristic_eq_flow (hL : IsPeriodicTonelli L θ)
    {c : ℝ} {v : Euc n → ℝ} (hv_cont : Continuous v) (hv_per : IsPeriodic v)
    (hv : IsCellSolution (hamOfTonelli L) 0 c v)
    {ξ : ℝ → Euc n} (hξ : ContDiffOn ℝ 1 ξ (Iic 0))
    (hcal : ∀ t₂ t₁ : ℝ, t₂ < t₁ → t₁ ≤ 0 →
      v (ξ t₁) - v (ξ t₂) = ∫ t in t₂..t₁, (L (ξ t) (derivWithin ξ (Iic 0) t) + c)) :
    let z₀ : Euc n × Euc n := (ξ 0, derivWithin ξ (Iic 0) 0)
    ∀ s ≤ (0 : ℝ), ξ s = (eulerLagrangeFlow L s z₀).1 ∧
      derivWithin ξ (Iic 0) s = (eulerLagrangeFlow L s z₀).2 := by
  intro z₀ s hs0
  obtain ⟨γ, ⟨hγ, hγ0, hγd0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL z₀
  have hflow_eq : ∀ t, eulerLagrangeFlow L t z₀ = (γ t, deriv γ t) :=
    eulerLagrangeFlow_eq hL hγ hγ0 hγd0
  rw [hflow_eq s]
  let N : ℝ := max (-s) 1
  have hN : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hs_mem : s ∈ Icc (-N) 0 := ⟨by linarith [le_max_left (-s) 1], hs0⟩
  have hmin := shifted_isActionMinimizer hL hv_cont hv_per hv hξ hcal (a := -N) (b := 0)
    (by linarith) le_rfl
  rw [sub_neg_eq_add, zero_add] at hmin
  obtain ⟨P, hγ_c2, _, hP_c1, hP_eq, hP_deriv, _, hH_const⟩ :=
    minimizer_regularity hL hN hmin
  let ω : ℝ → Euc n := fun r => derivWithin ξ (Iic 0) (-N + r)
  let g := path (ξ (-N)) 0 ω
  have hg_eq : ∀ r ∈ Icc 0 N, g r = ξ (-N + r) := fun r hr =>
    path_shift_eq_xi hξ (a := -N) (b := 0) (by linarith) le_rfl (by simpa [sub_neg_eq_add] using hr)
  have hd_g : ∀ r ∈ Icc 0 N,
      derivWithin g (Icc 0 N) r = derivWithin ξ (Iic 0) (-N + r) := by
    intro r hr
    have hr_le : -N + r ≤ 0 := by linarith [hr.2]
    have hd_ξ : HasDerivWithinAt ξ (derivWithin ξ (Iic 0) (-N + r)) (Iic 0) (-N + r) :=
      (hξ.differentiableOn one_ne_zero _ (mem_Iic.mpr hr_le)).hasDerivWithinAt
    have hadd : HasDerivWithinAt (fun t : ℝ => -N + t) 1 (Icc 0 N) r :=
      ((hasDerivAt_id r).const_add (-N)).hasDerivWithinAt
    have hmaps : MapsTo (fun t : ℝ => -N + t) (Icc 0 N) (Iic 0) :=
      fun t ht => mem_Iic.mpr (by linarith [ht.2])
    have hd_comp : HasDerivWithinAt (fun t => ξ (-N + t))
        (derivWithin ξ (Iic 0) (-N + r)) (Icc 0 N) r := by
      convert hd_ξ.scomp r hadd hmaps using 1 <;> [rfl; simp]
    have hd_gp : HasDerivWithinAt g (derivWithin ξ (Iic 0) (-N + r)) (Icc 0 N) r :=
      hd_comp.congr (fun t ht => hg_eq t ht) (hg_eq r hr)
    exact hd_gp.derivWithin (uniqueDiffOn_Icc hN _ hr)
  let ζ₁ : ℝ → Euc n × Euc n := fun t => (ξ t, DvL L (ξ t) (derivWithin ξ (Iic 0) t))
  let ζ₂ : ℝ → Euc n × Euc n := fun t => (γ t, DvL L (γ t) (deriv γ t))
  have hζ₁_eq : ∀ t ∈ Icc (-N) 0, ζ₁ t = (g (t + N), P (t + N)) := by
    intro t ht
    have hmem : t + N ∈ Icc 0 N := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hg1 : g (t + N) = ξ t := by rw [hg_eq (t + N) hmem]; ring_nf
    have hdg1 : derivWithin g (Icc 0 N) (t + N) = derivWithin ξ (Iic 0) t := by
      rw [hd_g (t + N) hmem]; ring_nf
    refine Prod.ext ?_ ?_
    · simp [ζ₁, hg1]
    · simp only [ζ₁, hP_eq (t + N) hmem]
      change DvL L (ξ t) (derivWithin ξ (Iic 0) t) =
        DvL L (g (t + N)) (derivWithin g (Icc 0 N) (t + N))
      rw [hg1, hdg1]
  have hζ₁_cont : ContinuousOn ζ₁ (Icc (-N) 0) := by
    have hadd : ContinuousOn (fun t : ℝ => t + N) (Icc (-N) 0) :=
      (continuous_id.add continuous_const).continuousOn
    have hmaps : MapsTo (fun t : ℝ => t + N) (Icc (-N) 0) (Icc 0 N) :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hgP : ContinuousOn (fun t => (g (t + N), P (t + N))) (Icc (-N) 0) :=
      ((hγ_c2.continuousOn.comp hadd hmaps).prodMk (hP_c1.continuousOn.comp hadd hmaps))
    exact hgP.congr hζ₁_eq
  have hζ₁_deriv : ∀ t ∈ Ioc (-N) 0,
      HasDerivWithinAt ζ₁ (elField L (ζ₁ t)) (Iic t) t := by
    intro t ht
    have ht_icc : t ∈ Icc (-N) 0 := ⟨ht.1.le, ht.2⟩
    have htN : t + N ∈ Icc 0 N := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmaps : MapsTo (fun r : ℝ => r + N) (Icc (-N) 0) (Icc 0 N) :=
      fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hd_gp : HasDerivWithinAt (fun r => g (r + N)) (derivWithin g (Icc 0 N) (t + N))
        (Icc (-N) 0) t := by
      have hg_d : HasDerivWithinAt g (derivWithin g (Icc 0 N) (t + N)) (Icc 0 N) (t + N) :=
        ((hγ_c2.of_le (by norm_num)).differentiableOn one_ne_zero _ htN).hasDerivWithinAt
      have hadd : HasDerivWithinAt (fun r : ℝ => r + N) 1 (Icc (-N) 0) t :=
        ((hasDerivAt_id t).add_const N).hasDerivWithinAt
      convert hg_d.scomp t hadd hmaps using 1 <;> [rfl; simp]
    have hd_Pp : HasDerivWithinAt (fun r => P (r + N)) (derivWithin P (Icc 0 N) (t + N))
        (Icc (-N) 0) t := by
      have hP_d : HasDerivWithinAt P (derivWithin P (Icc 0 N) (t + N)) (Icc 0 N) (t + N) :=
        (hP_c1.differentiableOn one_ne_zero _ htN).hasDerivWithinAt
      have hadd : HasDerivWithinAt (fun r : ℝ => r + N) 1 (Icc (-N) 0) t :=
        ((hasDerivAt_id t).add_const N).hasDerivWithinAt
      convert hP_d.scomp t hadd hmaps using 1 <;> [rfl; simp]
    have hd_pair := hd_gp.prodMk hd_Pp
    have hcongr := hd_pair.congr (fun r hr => hζ₁_eq r hr) (hζ₁_eq t ht_icc)
    have hnhds : Icc (-N) 0 ∈ 𝓝[Iic t] t := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Ioi (-N), isOpen_Ioi.mem_nhds ht.1, ?_⟩
      rintro r ⟨hr1, hr2⟩
      exact ⟨le_of_lt hr1, le_trans hr2 ht.2⟩
    have hfield : (derivWithin g (Icc 0 N) (t + N), derivWithin P (Icc 0 N) (t + N)) =
        elField L (ζ₁ t) := by
      rw [hP_deriv (t + N) htN, hζ₁_eq t ht_icc]
      have hvel : derivWithin g (Icc 0 N) (t + N) = velOfMom L (g (t + N)) (P (t + N)) := by
        rw [hP_eq (t + N) htN, velOfMom_DvL' hL]
      rw [hvel]
      rfl
    rw [hfield] at hcongr
    exact hcongr.mono_of_mem_nhdsWithin hnhds
  have hE₁ : ∀ t ∈ Icc (-N) 0, hamOfTonelli L (ζ₁ t).1 (ζ₁ t).2 =
      hamOfTonelli L z₀.1 (DvL L z₀.1 z₀.2) := by
    intro t ht
    have h1 := hH_const (t + N) ⟨by linarith [ht.1], by linarith [ht.2]⟩ N ⟨hN.le, le_rfl⟩
    have hN0 : g N = ξ 0 := by simpa using hg_eq N ⟨hN.le, le_rfl⟩
    have hdN0 : derivWithin g (Icc 0 N) N = derivWithin ξ (Iic 0) 0 := by
      simpa using hd_g N ⟨hN.le, le_rfl⟩
    have hP0 : P N = DvL L (ξ 0) (derivWithin ξ (Iic 0) 0) := by
      rw [hP_eq N ⟨hN.le, le_rfl⟩]
      change DvL L (g N) (derivWithin g (Icc 0 N) N) = _
      rw [hN0, hdN0]
    rw [hζ₁_eq t ht]
    change hamOfTonelli L (g (t + N)) (P (t + N)) = hamOfTonelli L z₀.1 (DvL L z₀.1 z₀.2)
    rw [h1]
    change hamOfTonelli L (g N) (P N) = _
    rw [hN0, hP0]
  have hbound_mom : ∃ R_mom : ℝ, 0 ≤ R_mom ∧
      (∀ t ∈ Icc (-N) 0, ‖(ζ₁ t).2‖ ≤ R_mom) ∧ (∀ t : ℝ, ‖(ζ₂ t).2‖ ≤ R_mom) := by
    have hE₂ := energy_const_of_hasDerivAt hL (c := fun _ => (1 : ℝ))
      (fun t => by simpa only [one_smul] using hasDerivAt_momentumCurve hL hγ t)
    obtain ⟨Rm, hRm0, hRm⟩ := exists_bound_of_energy_le hL (hamOfTonelli L z₀.1 (DvL L z₀.1 z₀.2))
    refine ⟨Rm, hRm0, fun t ht => hRm _ _ (hE₁ t ht).le, fun t => ?_⟩
    refine hRm (ζ₂ t).1 (ζ₂ t).2 ?_
    rw [hE₂ t]
    simp [hγ0, hγd0]
  obtain ⟨R_mom, hRm0, hRm1, hRm2⟩ := hbound_mom
  let b : ContDiffBump (0 : Euc n) := ⟨R_mom + 1, R_mom + 2, by linarith, by linarith⟩
  have hb_one : ∀ p : Euc n, ‖p‖ ≤ R_mom → b p = 1 := fun p hp =>
    b.one_of_mem_closedBall (by simpa [b] using hp.trans (by linarith))
  let G' : Euc n × Euc n → Euc n × Euc n := fun z => b z.2 • elField L z
  have hG'_c1 : ContDiff ℝ 1 G' :=
    ((b.contDiff (n := 1)).comp contDiff_snd).smul (contDiff_elField hL)
  have hG'_per : ∀ (k : Fin n → ℤ) y p, G' (y + latVec k, p) = G' (y, p) := by
    intro k y p
    change b p • elField L (y + latVec k, p) = b p • elField L (y, p)
    rw [elField_periodic hL k (y, p)]
  have hG'_zero : ∀ z : Euc n × Euc n, R_mom + 2 < ‖z.2‖ → G' z = 0 := by
    intro z hz
    have hb0 : b z.2 = 0 := b.zero_of_le_dist (by simpa [b] using hz.le)
    simp [G', hb0]
  obtain ⟨M, hM⟩ := exists_bound_fderiv_of_periodic hG'_c1 hG'_per hG'_zero
  have hG'_lip : LipschitzWith (Real.toNNReal M) G' :=
    lipschitzWith_of_nnnorm_fderiv_le (hG'_c1.differentiable one_ne_zero) fun z =>
      (hM z).trans (Real.le_coe_toNNReal M)
  have hζ₁_G' : ∀ t ∈ Ioc (-N) 0, HasDerivWithinAt ζ₁ (G' (ζ₁ t)) (Iic t) t := by
    intro t ht
    have h1 := hζ₁_deriv t ht
    have h2 : G' (ζ₁ t) = elField L (ζ₁ t) := by
      simp [G', hb_one (ζ₁ t).2 (hRm1 t ⟨ht.1.le, ht.2⟩)]
    rwa [h2]
  have hζ₂_G' : ∀ t ∈ Ioc (-N) 0, HasDerivWithinAt ζ₂ (G' (ζ₂ t)) (Iic t) t := by
    intro t _
    have h1 : HasDerivWithinAt ζ₂ (elField L (ζ₂ t)) (Iic t) t :=
      (hasDerivAt_momentumCurve hL hγ t).hasDerivWithinAt
    have h2 : G' (ζ₂ t) = elField L (ζ₂ t) := by
      simp [G', hb_one (ζ₂ t).2 (hRm2 t)]
    rwa [h2]
  have hζ₂_cont : ContinuousOn ζ₂ (Icc (-N) 0) := fun t _ =>
    (hasDerivAt_momentumCurve hL hγ t).continuousAt.continuousWithinAt
  have heq_Icc := ODE_solution_unique_of_mem_Icc_left
    (v := fun _ => G') (s := fun _ => Set.univ) (K := Real.toNNReal M)
    (fun _ _ => hG'_lip.lipschitzOnWith)
    hζ₁_cont hζ₁_G' (fun _ _ => trivial)
    hζ₂_cont
    hζ₂_G' (fun _ _ => trivial) (by dsimp only [ζ₁, ζ₂]; rw [hγ0, hγd0])
  have heq_s := heq_Icc hs_mem
  have hpos : ξ s = γ s := congrArg Prod.fst heq_s
  have hmom : DvL L (ξ s) (derivWithin ξ (Iic 0) s) = DvL L (γ s) (deriv γ s) :=
    congrArg Prod.snd heq_s
  rw [hpos] at hmom ⊢
  refine ⟨rfl, ?_⟩
  calc derivWithin ξ (Iic 0) s
      = velOfMom L (γ s) (DvL L (γ s) (derivWithin ξ (Iic 0) s)) := (velOfMom_DvL' hL _ _).symm
    _ = velOfMom L (γ s) (DvL L (γ s) (deriv γ s)) := by rw [hmom]
    _ = deriv γ s := velOfMom_DvL' hL _ _

/-! ### Time averages along a backward characteristic and Prokhorov compactness -/

private lemma integral_timeAverage {f : TorusPhase n → ℝ} (hf : Continuous f)
    {orbit : ℝ → TorusPhase n} (horb : Continuous orbit) {T : ℝ} (hT : 0 < T)
    {μT : ProbabilityMeasure (TorusPhase n)}
    (hμT : (μT : Measure (TorusPhase n)) =
      Measure.map orbit ((ENNReal.ofReal T)⁻¹ • volume.restrict (Ioc (-T) 0))) :
    ∫ q, f q ∂(μT : Measure (TorusPhase n)) = T⁻¹ * ∫ s in (-T)..0, f (orbit s) := by
  rw [hμT, integral_map horb.measurable.aemeasurable hf.aestronglyMeasurable]
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le]
  rw [smul_eq_mul, ← intervalIntegral.integral_of_le (by linarith : -T ≤ 0)]

/-- **Time-average Mather measure** (proof of Theorems 7.9 and 7.14, Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter-weakkam.tex`, lines 375–397 and
483–509): given a continuous `ℤⁿ`-periodic cell solution `v` of `H(y, Dv) = c` and `x ∈ ℝⁿ`,
there is a flow-invariant probability measure `μ` on `𝕋ⁿ × ℝⁿ` such that `L` and `‖v‖` are
`μ`-integrable, `∫ L dμ = -c`, and for every continuous `ℤⁿ`-periodic cell solution `w` at `c`,
`w(x) - v(x) ≤ ∫ (w - v) ∘ π dμ`. -/
theorem exists_timeAverage_matherMeasure (hL : IsPeriodicTonelli L θ)
    {c : ℝ} {v : Euc n → ℝ} (hv_cont : Continuous v) (hv_per : IsPeriodic v)
    (hv : IsCellSolution (hamOfTonelli L) 0 c v) (x : Euc n) :
    ∃ μ : ProbabilityMeasure (TorusPhase n),
      IsFlowInvariant L (μ : Measure (TorusPhase n)) ∧
      Integrable (fun q : TorusPhase n => ‖q.2‖) (μ : Measure (TorusPhase n)) ∧
      Integrable (torusLagrangian L) (μ : Measure (TorusPhase n)) ∧
      ∫ q, torusLagrangian L q ∂(μ : Measure (TorusPhase n)) = -c ∧
      ∀ {w : Euc n → ℝ}, Continuous w → IsPeriodic w → IsCellSolution (hamOfTonelli L) 0 c w →
        w x - v x ≤ ∫ q, (w (torusSection n q.1) - v (torusSection n q.1))
          ∂(μ : Measure (TorusPhase n)) := by
  obtain ⟨ξ, hξ0, hξ_cd, hcal0⟩ := exists_backward_characteristic hL 0 hv_cont hv_per hv x
  have hcal : ∀ t₂ t₁ : ℝ, t₂ < t₁ → t₁ ≤ 0 →
      v (ξ t₁) - v (ξ t₂) = ∫ t in t₂..t₁, (L (ξ t) (derivWithin ξ (Iic 0) t) + c) := by
    intro t₂ t₁ h21 h10
    simpa using hcal0 t₂ t₁ h21 h10
  obtain ⟨C, hC0, hC⟩ := backward_characteristic_speed_bound hL hv_cont hv_per hv hξ_cd hcal
  let z₀ : Euc n × Euc n := (ξ 0, derivWithin ξ (Iic 0) 0)
  have horb_flow : ∀ s ≤ (0 : ℝ),
      ξ s = (eulerLagrangeFlow L s z₀).1 ∧
      derivWithin ξ (Iic 0) s = (eulerLagrangeFlow L s z₀).2 :=
    backward_characteristic_eq_flow hL hv_cont hv_per hv hξ_cd hcal
  let orbit : ℝ → TorusPhase n := fun s => torusPhaseProj n (eulerLagrangeFlow L s z₀)
  have horb_cont : Continuous orbit :=
    ((continuous_torusQuotient n).comp continuous_fst).prodMk continuous_snd |>.comp
      ((continuous_eulerLagrangeFlow hL).comp (continuous_id.prodMk continuous_const))
  let K : Set (TorusPhase n) := Set.univ ×ˢ Metric.closedBall (0 : Euc n) C
  have hK_compact : IsCompact K := isCompact_univ.prod (isCompact_closedBall 0 C)
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have horb_mem : ∀ s ≤ (0 : ℝ), orbit s ∈ K := by
    intro s hs
    refine ⟨trivial, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(eulerLagrangeFlow L s z₀).2‖ ≤ C
    rw [← (horb_flow s hs).2]
    exact hC s hs
  let μ_of : ℕ → ProbabilityMeasure (TorusPhase n) := fun k =>
    let T : ℝ := (k : ℝ) + 1
    let ν : Measure ℝ := (ENNReal.ofReal T)⁻¹ • volume.restrict (Ioc (-T) 0)
    have hT : 0 < T := by positivity
    have hν_prob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
        Real.volume_Ioc, sub_neg_eq_add, zero_add]
      rw [ENNReal.inv_mul_cancel]
      · simp [hT]
      · simp
    let _ : IsProbabilityMeasure (Measure.map orbit ν) :=
      (Measure.isProbabilityMeasure_map_iff horb_cont.measurable.aemeasurable).2 hν_prob
    ⟨Measure.map orbit ν, inferInstance⟩
  have hμ_of_supp : ∀ k : ℕ, (μ_of k : Measure (TorusPhase n)) Kᶜ = 0 := by
    intro k
    let T : ℝ := (k : ℝ) + 1
    change Measure.map orbit ((ENNReal.ofReal T)⁻¹ • volume.restrict (Ioc (-T) 0)) Kᶜ = 0
    rw [Measure.map_apply horb_cont.measurable hK_meas.compl, Measure.smul_apply,
      Measure.restrict_apply (horb_cont.measurable hK_meas.compl)]
    have hsub : orbit ⁻¹' Kᶜ ∩ Ioc (-T) 0 = ∅ := by
      ext s
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_Ioc, mem_empty_iff_false,
        iff_false, not_and]
      intro hs _ hIoc
      exact hs (horb_mem s hIoc)
    rw [hsub, measure_empty, smul_zero]
  let S : Set (ProbabilityMeasure (TorusPhase n)) := {μ | ∀ _ : ℕ, μ Kᶜ ≤ 0}
  have hS_compact : IsCompact S :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ : ℕ => (0 : ℝ≥0)) (K := fun _ : ℕ => K)
      tendsto_const_nhds (fun _ => hK_compact) (Or.inr monotone_const)
  have hmem_S : ∀ k : ℕ, μ_of k ∈ S := fun k _ => by
    change ((μ_of k : Measure (TorusPhase n)) Kᶜ).toNNReal ≤ 0
    rw [hμ_of_supp k, ENNReal.toNNReal_zero]
  have hf_le : Filter.map μ_of atTop ≤ 𝓟 S :=
    Filter.tendsto_principal.2 (Eventually.of_forall hmem_S)
  obtain ⟨μ, hμ_S, hμ_cl⟩ := hS_compact.exists_clusterPt hf_le
  have hμ_supp : (μ : Measure (TorusPhase n)) Kᶜ = 0 := by
    have h0 : μ Kᶜ ≤ 0 := hμ_S 0
    have h1 : (μ Kᶜ : ℝ≥0) = 0 := le_antisymm h0 bot_le
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, h1, ENNReal.coe_zero]
  let F : Filter (ProbabilityMeasure (TorusPhase n)) := 𝓝 μ ⊓ Filter.map μ_of atTop
  have hF_neBot : F.NeBot := hμ_cl
  have hF_tendsto : Tendsto (fun ν : ProbabilityMeasure (TorusPhase n) => ν) F (𝓝 μ) :=
    tendsto_inf_left tendsto_id
  -- 1. Flow invariance
  have hflow_inv : IsFlowInvariant L (μ : Measure (TorusPhase n)) := by
    refine isFlowInvariant_of_forall_integral_nonneg hL fun t ht ψ => ?_
    let φ_cmap : C(TorusPhase n, ℝ) :=
      ⟨fun q => ψ (torusEulerLagrangeFlow L t q),
        ψ.continuous.comp ((continuous_torusEulerLagrangeFlow hL).comp
          (continuous_const.prodMk continuous_id))⟩
    let φ : TorusPhase n →ᵇ ℝ := BoundedContinuousFunction.mkOfBound φ_cmap (2 * ‖ψ‖)
      fun x y => by
        calc dist (φ_cmap x) (φ_cmap y) ≤ ‖φ_cmap x‖ + ‖φ_cmap y‖ := dist_le_norm_add_norm _ _
          _ ≤ ‖ψ‖ + ‖ψ‖ := add_le_add (ψ.norm_coe_le_norm _) (ψ.norm_coe_le_norm _)
          _ = 2 * ‖ψ‖ := by ring
    have hlim1 : Tendsto (fun ν : ProbabilityMeasure (TorusPhase n) =>
        ∫ q, φ q ∂(ν : Measure (TorusPhase n))) F (𝓝 (∫ q, φ q ∂(μ : Measure (TorusPhase n)))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hF_tendsto) φ
    have hlim2 : Tendsto (fun ν : ProbabilityMeasure (TorusPhase n) =>
        ∫ q, ψ q ∂(ν : Measure (TorusPhase n))) F (𝓝 (∫ q, ψ q ∂(μ : Measure (TorusPhase n)))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hF_tendsto) ψ
    have hdiff_k : Tendsto (fun k : ℕ =>
        (∫ q, φ q ∂(μ_of k : Measure (TorusPhase n))) -
        (∫ q, ψ q ∂(μ_of k : Measure (TorusPhase n)))) atTop (𝓝 0) := by
      have hbound : ∀ k : ℕ, ‖(∫ q, φ q ∂(μ_of k : Measure (TorusPhase n))) -
          (∫ q, ψ q ∂(μ_of k : Measure (TorusPhase n)))‖ ≤
          (2 * t * ‖ψ‖) / ((k : ℝ) + 1) := by
        intro k
        let T : ℝ := (k : ℝ) + 1
        have hT : 0 < T := by positivity
        have hI1 := integral_timeAverage φ.continuous horb_cont hT (μT := μ_of k) rfl
        have hI2 := integral_timeAverage ψ.continuous horb_cont hT (μT := μ_of k) rfl
        rw [hI1, hI2]
        have horb_shift : ∀ s : ℝ, φ (orbit s) = ψ (orbit (s + t)) := fun s => by
          change ψ (torusEulerLagrangeFlow L t (torusPhaseProj n (eulerLagrangeFlow L s z₀))) = _
          rw [torusEulerLagrangeFlow_proj hL t, ← eulerLagrangeFlow_add hL t s z₀, add_comm t s]
        simp_rw [horb_shift]
        have hint_a : IntervalIntegrable (fun s => ψ (orbit (s + t))) volume (-T) 0 :=
          (ψ.continuous.comp
            (horb_cont.comp (continuous_id.add continuous_const))).intervalIntegrable _ _
        have hint_b : IntervalIntegrable (fun s => ψ (orbit s)) volume (-T) 0 :=
          (ψ.continuous.comp horb_cont).intervalIntegrable _ _
        have hshift : (∫ s in (-T)..0, ψ (orbit (s + t))) =
            ∫ s in (-T + t)..t, ψ (orbit s) := by
          simpa using intervalIntegral.integral_comp_add_right (fun s => ψ (orbit s)) t
            (a := -T) (b := 0)
        have hint_tot : IntervalIntegrable (fun s => ψ (orbit s)) volume
            (min (-T) (-T + t)) (max t 0) :=
          (ψ.continuous.comp horb_cont).intervalIntegrable _ _
        have hsplit1 : (∫ s in (-T + t)..t, ψ (orbit s)) =
            (∫ s in (-T + t)..(-T), ψ (orbit s)) +
            (∫ s in (-T)..0, ψ (orbit s)) + (∫ s in (0 : ℝ)..t, ψ (orbit s)) := by
          have ha : IntervalIntegrable (fun s => ψ (orbit s)) volume (-T + t) (-T) :=
            (ψ.continuous.comp horb_cont).intervalIntegrable _ _
          have hb : IntervalIntegrable (fun s => ψ (orbit s)) volume (-T) 0 := hint_b
          have hc : IntervalIntegrable (fun s => ψ (orbit s)) volume 0 t :=
            (ψ.continuous.comp horb_cont).intervalIntegrable _ _
          have h1 := intervalIntegral.integral_add_adjacent_intervals ha hb
          have h2 := intervalIntegral.integral_add_adjacent_intervals (ha.trans hb) hc
          linarith
        have hsub : T⁻¹ * (∫ s in (-T)..0, ψ (orbit (s + t))) -
            T⁻¹ * (∫ s in (-T)..0, ψ (orbit s)) =
            T⁻¹ * ((∫ s in (0 : ℝ)..t, ψ (orbit s)) -
              (∫ s in (-T)..(-T + t), ψ (orbit s))) := by
          rw [hshift, hsplit1, intervalIntegral.integral_symm (-T) (-T + t)]
          ring
        rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hT), inv_mul_eq_div]
        gcongr
        have hb1 : |∫ s in (0 : ℝ)..t, ψ (orbit s)| ≤ ‖ψ‖ * |t - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ψ.norm_coe_le_norm _
        have hb2 : |∫ s in (-T)..(-T + t), ψ (orbit s)| ≤ ‖ψ‖ * |(-T + t) - (-T)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ψ.norm_coe_le_norm _
        simp only [sub_zero, abs_of_nonneg ht] at hb1
        rw [show (-T + t) - (-T) = t by ring, abs_of_nonneg ht] at hb2
        calc |((∫ s in (0 : ℝ)..t, ψ (orbit s)) - ∫ s in (-T)..(-T + t), ψ (orbit s))|
            ≤ |∫ s in (0 : ℝ)..t, ψ (orbit s)| +
                |∫ s in (-T)..(-T + t), ψ (orbit s)| := abs_sub _ _
          _ ≤ ‖ψ‖ * t + ‖ψ‖ * t := add_le_add hb1 hb2
          _ = 2 * t * ‖ψ‖ := by ring
      have htend0 : Tendsto (fun k : ℕ => (2 * t * ‖ψ‖) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      exact squeeze_zero (fun k => norm_nonneg _) hbound htend0
    have hdiff_map : Tendsto (fun ν : ProbabilityMeasure (TorusPhase n) =>
        (∫ q, φ q ∂(ν : Measure (TorusPhase n))) -
        (∫ q, ψ q ∂(ν : Measure (TorusPhase n)))) (Filter.map μ_of atTop) (𝓝 0) :=
      Filter.tendsto_map'_iff.2 hdiff_k
    have hdiff_F : Tendsto (fun ν : ProbabilityMeasure (TorusPhase n) =>
        (∫ q, φ q ∂(ν : Measure (TorusPhase n))) -
        (∫ q, ψ q ∂(ν : Measure (TorusPhase n)))) F (𝓝 0) :=
      hdiff_map.mono_left inf_le_right
    have hlim_sub := hlim1.sub hlim2
    have heq0 : (∫ q, φ q ∂(μ : Measure (TorusPhase n))) -
        (∫ q, ψ q ∂(μ : Measure (TorusPhase n))) = 0 :=
      tendsto_nhds_unique hlim_sub hdiff_F
    exact sub_eq_zero.1 heq0
  -- 2. Integrability of `‖q.2‖` and `torusLagrangian L`
  have hv_int : Integrable (fun q : TorusPhase n => ‖q.2‖) (μ : Measure (TorusPhase n)) := by
    have hae : ∀ᵐ q ∂(μ : Measure (TorusPhase n)), ‖‖q.2‖‖ ≤ C := by
      filter_upwards [ae_iff.2 hμ_supp] with q hq
      simpa using hq.2
    exact Integrable.mono' (integrable_const C) continuous_snd.norm.aestronglyMeasurable hae
  have hL_cont : Continuous (torusLagrangian L) := continuous_torusLagrangian hL
  obtain ⟨M, hM⟩ := exists_bound_periodic_prod (hL.contDiff.continuous)
    (fun k y v => hL.periodic v k y) C
  have hL_bound_K : ∀ q ∈ K, |torusLagrangian L q| ≤ max M 0 := by
    rintro q ⟨_, hq2⟩
    change |L (torusSection n q.1) q.2| ≤ max M 0
    have hq2' : ‖q.2‖ ≤ C := by simpa using hq2
    exact (hM (torusSection n q.1) q.2 hq2').trans (le_max_left _ _)
  have hL_int : Integrable (torusLagrangian L) (μ : Measure (TorusPhase n)) := by
    have hae : ∀ᵐ q ∂(μ : Measure (TorusPhase n)), ‖torusLagrangian L q‖ ≤ max M 0 := by
      filter_upwards [ae_iff.2 hμ_supp] with q hq
      exact hL_bound_K q hq
    exact Integrable.mono' (integrable_const (max M 0)) hL_cont.aestronglyMeasurable hae
  -- 3. `∫ L dμ = -c` using bounded truncation of `torusLagrangian L`
  let M₀ : ℝ := max M 0
  let L_trunc_cmap : C(TorusPhase n, ℝ) :=
    ⟨fun q => max (-M₀) (min M₀ (torusLagrangian L q)),
      continuous_const.max (continuous_const.min hL_cont)⟩
  let L_trunc : TorusPhase n →ᵇ ℝ := BoundedContinuousFunction.mkOfBound L_trunc_cmap (2 * M₀)
    fun x y => by
      have hxb : |L_trunc_cmap x| ≤ M₀ := abs_le.2
        ⟨le_max_left _ _, max_le (by linarith [le_max_right M 0]) (min_le_left _ _)⟩
      have hyb : |L_trunc_cmap y| ≤ M₀ := abs_le.2
        ⟨le_max_left _ _, max_le (by linarith [le_max_right M 0]) (min_le_left _ _)⟩
      calc dist (L_trunc_cmap x) (L_trunc_cmap y)
          ≤ ‖L_trunc_cmap x‖ + ‖L_trunc_cmap y‖ := dist_le_norm_add_norm _ _
        _ ≤ M₀ + M₀ := add_le_add hxb hyb
        _ = 2 * M₀ := by ring
  have hL_trunc_eq : ∀ q ∈ K, L_trunc q = torusLagrangian L q := by
    intro q hq
    have hq' := abs_le.1 (hL_bound_K q hq)
    change max (-M₀) (min M₀ (torusLagrangian L q)) = torusLagrangian L q
    rw [min_eq_right hq'.2, max_eq_right hq'.1]
  have hL_trunc_int : ∀ ν : ProbabilityMeasure (TorusPhase n),
      (ν : Measure (TorusPhase n)) Kᶜ = 0 →
      ∫ q, L_trunc q ∂(ν : Measure (TorusPhase n)) =
        ∫ q, torusLagrangian L q ∂(ν : Measure (TorusPhase n)) := by
    intro ν hνK
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.2 hνK] with q hq
    exact hL_trunc_eq q hq
  have hlim_L : Tendsto (fun ν : ProbabilityMeasure (TorusPhase n) =>
      ∫ q, L_trunc q ∂(ν : Measure (TorusPhase n))) F
      (𝓝 (∫ q, L_trunc q ∂(μ : Measure (TorusPhase n)))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hF_tendsto) L_trunc
  obtain ⟨Mv_raw, hMv⟩ := exists_bound_periodic_prod (f := fun z : Euc n × Euc n => v z.1)
    (hv_cont.comp continuous_fst) (fun k y _ => hv_per k y) 0
  let Mv : ℝ := max Mv_raw 0
  have hMv' : ∀ y, |v y| ≤ Mv := fun y =>
    (by simpa using hMv y 0 (by simp : ‖(0 : Euc n)‖ ≤ 0) : |v y| ≤ Mv_raw).trans (le_max_left _ _)
  have hL_k : Tendsto (fun k : ℕ => ∫ q, L_trunc q ∂(μ_of k : Measure (TorusPhase n)))
      atTop (𝓝 (-c)) := by
    have heq_k : ∀ k : ℕ, ∫ q, L_trunc q ∂(μ_of k : Measure (TorusPhase n)) =
        ((k : ℝ) + 1)⁻¹ * (v x - v (ξ (-((k : ℝ) + 1)))) - c := by
      intro k
      let T : ℝ := (k : ℝ) + 1
      have hT : 0 < T := by positivity
      have htrunc : ∫ q, L_trunc q ∂(μ_of k : Measure (TorusPhase n)) =
          T⁻¹ * ∫ s in (-T)..0, L_trunc (orbit s) :=
        integral_timeAverage L_trunc.continuous horb_cont hT (μT := μ_of k) rfl
      rw [htrunc]
      have hcongr : ∫ s in (-T)..0, L_trunc (orbit s) =
          ∫ s in (-T)..0, L (ξ s) (derivWithin ξ (Iic 0) s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by linarith : -T ≤ 0)] at hs
        rw [hL_trunc_eq (orbit s) (horb_mem s hs.2)]
        change L (torusSection n (torusQuotient n (eulerLagrangeFlow L s z₀).1))
          (eulerLagrangeFlow L s z₀).2 = L (ξ s) (derivWithin ξ (Iic 0) s)
        rw [periodic_section_quotient' (hL.periodic _), ← (horb_flow s hs.2).1,
          ← (horb_flow s hs.2).2]
      rw [hcongr]
      have hcal_T := hcal (-T) 0 (by linarith) le_rfl
      rw [hξ0] at hcal_T
      have hsplit : (∫ s in (-T)..0, (L (ξ s) (derivWithin ξ (Iic 0) s) + c)) =
          (∫ s in (-T)..0, L (ξ s) (derivWithin ξ (Iic 0) s)) + c * T := by
        rw [intervalIntegral.integral_add]
        · simp [intervalIntegral.integral_const, T]; ring
        · have hderiv_cont : ContinuousOn (derivWithin ξ (Iic 0)) (Iic 0) :=
            hξ_cd.continuousOn_derivWithin (uniqueDiffOn_Iic 0) le_rfl
          have hL_Icc : ContinuousOn (fun s => L (ξ s) (derivWithin ξ (Iic 0) s)) (Icc (-T) 0) :=
            hL.contDiff.continuous.comp_continuousOn
              ((hξ_cd.continuousOn.mono Icc_subset_Iic_self).prodMk
                (hderiv_cont.mono Icc_subset_Iic_self))
          exact (hL_Icc.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
        · exact intervalIntegrable_const
      have hinv_T : T⁻¹ * (c * T) = c := by field_simp
      rw [show ∫ s in (-T)..0, L (ξ s) (derivWithin ξ (Iic 0) s) = (v x - v (ξ (-T))) - c * T by
        linarith]
      rw [mul_sub, hinv_T]
    simp_rw [heq_k]
    have htend_diff : Tendsto (fun k : ℕ =>
        ((k : ℝ) + 1)⁻¹ * (v x - v (ξ (-((k : ℝ) + 1))))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
          Tendsto (fun k : ℕ => (2 * Mv) / ((k : ℝ) + 1)) atTop (𝓝 0))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by positivity)), inv_mul_eq_div]
      gcongr
      calc |v x - v (ξ (-((k : ℝ) + 1)))| ≤ |v x| + |v (ξ (-((k : ℝ) + 1)))| := abs_sub _ _
        _ ≤ Mv + Mv := add_le_add (hMv' _) (hMv' _)
        _ = 2 * Mv := by ring
    simpa using htend_diff.sub_const c
  have hL_eq : ∫ q, torusLagrangian L q ∂(μ : Measure (TorusPhase n)) = -c := by
    rw [← hL_trunc_int μ hμ_supp]
    have hL_map : Tendsto (fun ν : ProbabilityMeasure (TorusPhase n) =>
        ∫ q, L_trunc q ∂(ν : Measure (TorusPhase n))) (Filter.map μ_of atTop) (𝓝 (-c)) :=
      Filter.tendsto_map'_iff.2 hL_k
    have hL_F : Tendsto (fun ν : ProbabilityMeasure (TorusPhase n) =>
        ∫ q, L_trunc q ∂(ν : Measure (TorusPhase n))) F (𝓝 (-c)) :=
      hL_map.mono_left inf_le_right
    exact tendsto_nhds_unique hlim_L hL_F
  -- 4. Theorem 7.14 inequality for any continuous periodic cell solution `w` at `c`
  refine ⟨μ, hflow_inv, hv_int, hL_int, hL_eq, fun {w} hw_cont hw_per hw => ?_⟩
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  obtain ⟨Kw, hKw⟩ := hH.exists_lipschitz_of_subsolution 0 c hw_cont
    (by simpa only [zero_add] using hw.1)
  have hw_sub : w ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c :=
    ⟨⟨Kw, hKw⟩, hw_per, by simpa only [zero_add] using hw.1⟩
  have hdiff_le : ∀ s ≤ (0 : ℝ), w x - v x ≤ w (ξ s) - v (ξ s) := by
    intro s hs0
    rcases eq_or_lt_of_le hs0 with rfl | hs_lt
    · simp [hξ0]
    · have hact := action_inequality_Icc hL hw_sub hs_lt.le (hξ_cd.mono (Icc_subset_Iic_self))
      have hcal_s := hcal s 0 hs_lt le_rfl
      have hderiv_eq : (∫ t in s..0, (L (ξ t) (derivWithin ξ (Icc s 0) t) + c)) =
          ∫ t in s..0, (L (ξ t) (derivWithin ξ (Iic 0) t) + c) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hs_lt.le] at ht
        have hhd : HasDerivWithinAt ξ (derivWithin ξ (Iic 0) t) (Icc s 0) t :=
          ((hξ_cd.differentiableOn one_ne_zero _ (mem_Iic.mpr ht.2)).hasDerivWithinAt).mono
            Icc_subset_Iic_self
        rw [hhd.derivWithin (uniqueDiffOn_Icc hs_lt _ ht)]
      rw [hderiv_eq, ← hcal_s, hξ0] at hact
      linarith
  let d_fn : Euc n → ℝ := fun y => w y - v y
  have hd_cont : Continuous d_fn := hw_cont.sub hv_cont
  have hd_per : IsPeriodic d_fn := fun k y => by simp [d_fn, hw_per k y, hv_per k y]
  obtain ⟨Md, hMd⟩ := exists_bound_periodic_prod (f := fun z : Euc n × Euc n => d_fn z.1)
    (hd_cont.comp continuous_fst) (fun k y _ => hd_per k y) 0
  let Md₀ : ℝ := max Md 0
  have hd_bdd : ∀ y, |d_fn y| ≤ Md₀ := fun y =>
    (by simpa using hMd y 0 (by simp : ‖(0 : Euc n)‖ ≤ 0) : |d_fn y| ≤ Md).trans (le_max_left _ _)
  let g_cmap : C(TorusPhase n, ℝ) :=
    ⟨fun q => d_fn (torusSection n q.1),
      (continuous_torusLiftFn hd_cont hd_per).comp continuous_fst⟩
  let g : TorusPhase n →ᵇ ℝ := BoundedContinuousFunction.mkOfBound g_cmap (2 * Md₀)
    fun a b => by
      calc dist (g_cmap a) (g_cmap b) ≤ ‖g_cmap a‖ + ‖g_cmap b‖ := dist_le_norm_add_norm _ _
        _ ≤ Md₀ + Md₀ := add_le_add (hd_bdd _) (hd_bdd _)
        _ = 2 * Md₀ := by ring
  have hg_ge : ∀ k : ℕ, w x - v x ≤ ∫ q, g q ∂(μ_of k : Measure (TorusPhase n)) := by
    intro k
    let T : ℝ := (k : ℝ) + 1
    have hT : 0 < T := by positivity
    rw [integral_timeAverage g.continuous horb_cont hT (μT := μ_of k) rfl]
    have hcongr : ∫ s in (-T)..0, g (orbit s) = ∫ s in (-T)..0, d_fn (ξ s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (by linarith : -T ≤ 0)] at hs
      change d_fn (torusSection n (torusQuotient n (eulerLagrangeFlow L s z₀).1)) = d_fn (ξ s)
      rw [periodic_section_quotient' hd_per, ← (horb_flow s hs.2).1]
    rw [hcongr]
    have hmono : (∫ s in (-T)..0, (w x - v x)) ≤ ∫ s in (-T)..0, d_fn (ξ s) := by
      refine intervalIntegral.integral_mono_on (by linarith : -T ≤ 0) intervalIntegrable_const ?_
        fun s hs => hdiff_le s hs.2
      have h_Icc : ContinuousOn (fun s => d_fn (ξ s)) (Icc (-T) 0) :=
        hd_cont.comp_continuousOn (hξ_cd.continuousOn.mono Icc_subset_Iic_self)
      exact (h_Icc.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
    have hconst : ∫ s in (-T)..0, (w x - v x) = T * (w x - v x) := by
      simp [intervalIntegral.integral_const, T]
      ring
    rw [hconst] at hmono
    calc w x - v x = T⁻¹ * (T * (w x - v x)) := by field_simp
      _ ≤ T⁻¹ * ∫ s in (-T)..0, d_fn (ξ s) := by gcongr
  have hlim_g : Tendsto (fun ν : ProbabilityMeasure (TorusPhase n) =>
      ∫ q, g q ∂(ν : Measure (TorusPhase n))) F
      (𝓝 (∫ q, g q ∂(μ : Measure (TorusPhase n)))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hF_tendsto) g
  have hEv : ∀ᶠ ν : ProbabilityMeasure (TorusPhase n) in F,
      w x - v x ≤ ∫ q, g q ∂(ν : Measure (TorusPhase n)) := by
    refine Filter.mem_inf_of_right ?_
    rw [Filter.mem_map]
    exact Eventually.of_forall hg_ge
  simpa [g, g_cmap, d_fn] using le_of_tendsto_of_tendsto tendsto_const_nhds hlim_g hEv

end PDEBase.Control

end
