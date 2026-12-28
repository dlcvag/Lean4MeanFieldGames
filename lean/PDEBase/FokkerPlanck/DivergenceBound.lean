/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import PDEBase.FokkerPlanck.ClassicalBasics
import PDEBase.FokkerPlanck.EntropyDissipation
import AnalysisBase.Domains.TorusCellCalculus

/-!
# Integrability Bounds from Drift Divergence for the Fokker–Planck Equation

This file formalizes Chapter 4, §4.4.1, Theorem 4.11 (case `d > 2`, printed pp. 39–40) of
Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016):

- Power entropy identity in divergence form (`fokker_planck_divergence_power_identity`,
  equation (4.15), p. 40)
- Hölder interpolation step (`fokker_planck_divergence_holder_step`, equation (4.14), pp. 39–40)
- Single induction step (`fokker_planck_divergence_bound_step`, pp. 39–40)
- Full `L^∞(0, T; L^r(𝕋ᵈ))` bound for `d > 2` and `1 ≤ r < d / (d - 2)`
  (`fokker_planck_divergence_bound`, Theorem 4.11, part 1, pp. 39–40)

The sub-quadratic torus Sobolev inequality (GPV Proposition 4.10) is not yet in
`AnalysisBase.Sobolev`, so it is taken as an explicit hypothesis with its constant `C_S > 0`.
The case `d ≤ 2` is not included here.
-/

namespace PDEBase.FokkerPlanck

open MeasureTheory Set Topology
open AnalysisBase.Domains.CellCalculus
  (isCompact_closedCell measurableSet_euclideanCell integral_one_euclideanCell)

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Private helpers -/

private lemma memLp_euclideanCell_of_continuous {d : ℕ} {f : E d → ℝ}
    (hf : Continuous f) (p : ℝ) :
    MemLp f (ENNReal.ofReal p) (volume.restrict (AnalysisBase.Domains.euclideanCell d)) := by
  let K : Set (E d) := {x : E d | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}
  have hK : IsCompact K := isCompact_closedCell d
  have hsub : AnalysisBase.Domains.euclideanCell d ⊆ K :=
    fun x hx i => Ioc_subset_Icc_self (hx i)
  have hfin : Fact (volume (AnalysisBase.Domains.euclideanCell d) < ⊤) :=
    ⟨lt_of_le_of_lt (measure_mono hsub) hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' (measurableSet_euclideanCell d)]
  exact Filter.Eventually.of_forall fun x hx => hC x (hsub hx)

private lemma gradient_rpow_half_norm_sq' {d : ℕ} {g : E d → ℝ} {α : ℝ}
    (hg : Differentiable ℝ g) (hg_pos : ∀ y, 0 < g y) (x : E d) :
    ‖gradient (fun y => g y ^ (α / 2)) x‖ ^ 2 =
      (α ^ 2 / 4) * g x ^ (α - 2) * ‖gradient g x‖ ^ 2 := by
  have hd : HasDerivAt (fun z : ℝ => z ^ (α / 2)) ((α / 2) * g x ^ (α / 2 - 1)) (g x) :=
    Real.hasDerivAt_rpow_const (Or.inl (hg_pos x).ne')
  have hfd : HasFDerivAt (fun y => g y ^ (α / 2))
      (((α / 2) * g x ^ (α / 2 - 1)) • fderiv ℝ g x) x :=
    hd.comp_hasFDerivAt x (hg x).hasFDerivAt
  have hgrad : gradient (fun y => g y ^ (α / 2)) x =
      ((α / 2) * g x ^ (α / 2 - 1)) • gradient g x := by
    unfold gradient
    rw [hfd.fderiv, map_smul]
  rw [hgrad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hpow : (g x ^ (α / 2 - 1)) ^ 2 = g x ^ (α - 2) := by
    rw [sq, ← Real.rpow_add (hg_pos x)]
    congr 1; ring
  calc ((α / 2) * g x ^ (α / 2 - 1)) ^ 2 * ‖gradient g x‖ ^ 2
      = (α ^ 2 / 4) * (g x ^ (α / 2 - 1)) ^ 2 * ‖gradient g x‖ ^ 2 := by ring
    _ = (α ^ 2 / 4) * g x ^ (α - 2) * ‖gradient g x‖ ^ 2 := by rw [hpow]

private lemma partialDeriv_b_eq_fderivWithin {d : ℕ} {T : ℝ} (hT : 0 < T)
    {b : E d × ℝ → E d} (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (i : Fin d) {x : E d} {s : ℝ} (hs : s ∈ Icc 0 T) :
    AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x =
      (fderivWithin ℝ b (Set.univ ×ˢ Set.Icc 0 T) (x, s) (EuclideanSpace.single i 1, 0)) i := by
  have hud : UniqueDiffOn ℝ (Set.univ ×ˢ Icc 0 T : Set (E d × ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hb_fd : HasFDerivWithinAt b
      (fderivWithin ℝ b (Set.univ ×ˢ Icc 0 T) (x, s)) (Set.univ ×ˢ Icc 0 T) (x, s) :=
    (hb.differentiableOn one_ne_zero (x, s) ⟨trivial, hs⟩).hasFDerivWithinAt
  have hinl : HasFDerivAt (fun y : E d => (y, s)) (ContinuousLinearMap.inl ℝ (E d) ℝ) x :=
    hasFDerivAt_id x |>.prodMk (hasFDerivAt_const s x)
  have hmaps : MapsTo (fun y : E d => (y, s)) univ (Set.univ ×ˢ Icc 0 T) :=
    fun _ _ => ⟨trivial, hs⟩
  have hcomp_b : HasFDerivAt (fun y : E d => b (y, s))
      ((fderivWithin ℝ b (Set.univ ×ˢ Icc 0 T) (x, s)).comp
        (ContinuousLinearMap.inl ℝ (E d) ℝ)) x := by
    rw [← hasFDerivWithinAt_univ]
    exact hb_fd.comp x hinl.hasFDerivWithinAt hmaps
  have hproj : HasFDerivAt (fun v : E d => v i) (EuclideanSpace.proj (𝕜 := ℝ) i) (b (x, s)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hcomp := hproj.comp x hcomp_b
  have hf' : fderiv ℝ (fun y : E d => b (y, s) i) x =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp
        ((fderivWithin ℝ b (Set.univ ×ˢ Icc 0 T) (x, s)).comp
          (ContinuousLinearMap.inl ℝ (E d) ℝ)) := hcomp.fderiv
  unfold AnalysisBase.Domains.partialDeriv
  rw [hf']
  rfl

private lemma continuousOn_div_b_sq_mul_m {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : E d × ℝ → ℝ} {b : E d × ℝ → E d}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn
      (fun z : E d × ℝ =>
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, z.2) i) z.1) ^ 2 * m z)
      (Set.univ ×ˢ Set.Icc 0 T) := by
  have hud : UniqueDiffOn ℝ (Set.univ ×ˢ Icc 0 T : Set (E d × ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hfd_cont : ContinuousOn (fderivWithin ℝ b (Set.univ ×ˢ Icc 0 T)) (Set.univ ×ˢ Icc 0 T) :=
    hb.continuousOn_fderivWithin hud le_rfl
  have hsum_cont : ContinuousOn
      (fun z : E d × ℝ =>
        ∑ i : Fin d,
          (fderivWithin ℝ b (Set.univ ×ˢ Icc 0 T) z (EuclideanSpace.single i 1, 0)) i)
      (Set.univ ×ˢ Icc 0 T) := by
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (hfd_cont.clm_apply continuousOn_const)
  have hcont : ContinuousOn
      (fun z : E d × ℝ =>
        (∑ i : Fin d,
          (fderivWithin ℝ b (Set.univ ×ˢ Icc 0 T) z (EuclideanSpace.single i 1, 0)) i) ^ 2 * m z)
      (Set.univ ×ˢ Icc 0 T) :=
    (hsum_cont.pow 2).mul hm.continuousOn
  refine hcont.congr fun z hz => ?_
  dsimp only
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  exact partialDeriv_b_eq_fderivWithin hT hb i hz.2

private lemma continuousOn_slice_integral {d : ℕ} {T : ℝ}
    {f : E d × ℝ → ℝ} (hf : ContinuousOn f (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, f (x, s)) (Icc 0 T) := by
  let K : Set (E d) := {x : E d | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}
  have hK : IsCompact K := isCompact_closedCell d
  have hsub : AnalysisBase.Domains.euclideanCell d ⊆ K :=
    fun x hx i => Ioc_subset_Icc_self (hx i)
  have hKT : IsCompact (K ×ˢ Icc 0 T) := hK.prod isCompact_Icc
  have hKT_sub : K ×ˢ Icc 0 T ⊆ Set.univ ×ˢ Icc 0 T := fun _ hz => ⟨trivial, hz.2⟩
  obtain ⟨M, hM⟩ := hKT.exists_bound_of_continuousOn (hf.mono hKT_sub)
  have hmeas_cell : MeasurableSet (AnalysisBase.Domains.euclideanCell d) :=
    measurableSet_euclideanCell d
  have hbound_int : Integrable (fun _ : E d => M)
      (volume.restrict (AnalysisBase.Domains.euclideanCell d)) :=
    AnalysisBase.Domains.integrableOn_euclideanCell continuous_const
  intro s₀ hs₀
  refine continuousWithinAt_of_dominated (bound := fun _ : E d => M) ?_ ?_ hbound_int ?_
  · refine eventually_nhdsWithin_of_forall fun s hs => ?_
    exact (hf.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => ⟨trivial, hs⟩).aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun s hs => ?_
    rw [ae_restrict_iff' hmeas_cell]
    exact Filter.Eventually.of_forall fun x hx => hM (x, s) ⟨hsub hx, hs⟩
  · rw [ae_restrict_iff' hmeas_cell]
    exact Filter.Eventually.of_forall fun x _ =>
      (hf (x, s₀) ⟨trivial, hs₀⟩).comp
        (continuousWithinAt_const.prodMk continuousWithinAt_id)
        (fun s hs => ⟨trivial, hs⟩)

private lemma integral_rpow_le_of_le_exp {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    {f : E d → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, f x ^ r) ≤
      (∫ x in AnalysisBase.Domains.euclideanCell d, f x ^ R) ^ (r / R) := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  rcases eq_or_lt_of_le hrR with rfl | hlt
  · rw [div_self hr.ne', Real.rpow_one]
  · let s₁ : ℝ := R / r
    let s₂ : ℝ := R / (R - r)
    have hs₁ : 1 < s₁ := (one_lt_div hr).mpr hlt
    have hconj : s₁.HolderConjugate s₂ := by
      refine Real.holderConjugate_iff.mpr ⟨hs₁, ?_⟩
      dsimp only [s₁, s₂]
      have hRr : R - r ≠ 0 := (sub_pos.mpr hlt).ne'
      field_simp [hR.ne', hr.ne', hRr]
      ring
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hf_nonneg x) r)
      (Filter.Eventually.of_forall fun _ => zero_le_one)
      (memLp_euclideanCell_of_continuous (hf_cont.rpow_const fun _ => Or.inr hr.le) s₁)
      (memLp_euclideanCell_of_continuous continuous_const s₂)
    have hlhs : (∫ x in AnalysisBase.Domains.euclideanCell d, f x ^ r * 1) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, f x ^ r := by simp
    have hf_pow : (∫ x in AnalysisBase.Domains.euclideanCell d, (f x ^ r) ^ s₁) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, f x ^ R := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← Real.rpow_mul (hf_nonneg x)]
      congr 1
      dsimp only [s₁]
      exact mul_div_cancel₀ R hr.ne'
    have h1_pow : (∫ _x in AnalysisBase.Domains.euclideanCell d, (1 : ℝ) ^ s₂) = 1 := by
      simp only [Real.one_rpow]
      exact integral_one_euclideanCell d
    rw [hlhs, hf_pow, h1_pow, Real.one_rpow, mul_one] at hholder
    have hexp : 1 / s₁ = r / R := by dsimp only [s₁]; exact one_div_div R r
    rw [hexp] at hholder
    exact hholder

private noncomputable def expSeq (d : ℕ) (n : ℕ) : ℝ :=
  (2 / ((d : ℝ) - 2)) * (1 - (2 / (d : ℝ)) ^ n)

private lemma expSeq_zero (d : ℕ) : expSeq d 0 = 0 := by
  simp [expSeq]

private lemma expSeq_succ {d : ℕ} (hd : 2 < (d : ℝ)) (n : ℕ) :
    expSeq d (n + 1) = (2 / (d : ℝ)) * (expSeq d n + 1) := by
  unfold expSeq
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
  rw [pow_succ]
  field_simp [hd0, hd2]
  ring

private lemma expSeq_bounds {d : ℕ} (hd : 2 < (d : ℝ)) (n : ℕ) :
    0 ≤ expSeq d n ∧ expSeq d n < 2 / ((d : ℝ) - 2) := by
  unfold expSeq
  have hd0 : 0 < (d : ℝ) := by linarith
  have hd2 : 0 < (d : ℝ) - 2 := by linarith
  have h2d_pos : 0 < 2 / (d : ℝ) := div_pos two_pos hd0
  have h2d_lt1 : 2 / (d : ℝ) < 1 := (div_lt_one hd0).mpr hd
  have hpow_pos : 0 < (2 / (d : ℝ)) ^ n := pow_pos h2d_pos n
  have hpow_le1 : (2 / (d : ℝ)) ^ n ≤ 1 := pow_le_one₀ h2d_pos.le h2d_lt1.le
  constructor
  · exact mul_nonneg (div_nonneg two_pos.le hd2.le) (by linarith)
  · have h1 : 1 - (2 / (d : ℝ)) ^ n < 1 := by linarith
    calc (2 / ((d : ℝ) - 2)) * (1 - (2 / (d : ℝ)) ^ n)
        < (2 / ((d : ℝ) - 2)) * 1 := mul_lt_mul_of_pos_left h1 (div_pos two_pos hd2)
      _ = 2 / ((d : ℝ) - 2) := mul_one _

private lemma expSeq_pos_succ {d : ℕ} (hd : 2 < (d : ℝ)) (n : ℕ) :
    0 < expSeq d (n + 1) := by
  rw [expSeq_succ hd n]
  have h0 := (expSeq_bounds hd n).1
  exact mul_pos (div_pos two_pos (by linarith)) (by linarith)

private lemma exists_expSeq_ge {d : ℕ} (hd : 2 < (d : ℝ)) {r : ℝ}
    (hr : r < (d : ℝ) / ((d : ℝ) - 2)) :
    ∃ n : ℕ, r ≤ 1 + expSeq d n := by
  have hd0 : 0 < (d : ℝ) := by linarith
  have hd2 : 0 < (d : ℝ) - 2 := by linarith
  have h2d_pos : 0 < 2 / (d : ℝ) := div_pos two_pos hd0
  have h2d_lt1 : 2 / (d : ℝ) < 1 := (div_lt_one hd0).mpr hd
  have hlim : Filter.Tendsto (fun n : ℕ => 1 + expSeq d n) Filter.atTop
      (𝓝 ((d : ℝ) / ((d : ℝ) - 2))) := by
    have hpow : Filter.Tendsto (fun n : ℕ => (2 / (d : ℝ)) ^ n) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h2d_pos.le h2d_lt1
    have h1 : Filter.Tendsto (fun n : ℕ => 1 + (2 / ((d : ℝ) - 2)) * (1 - (2 / (d : ℝ)) ^ n))
        Filter.atTop (𝓝 (1 + (2 / ((d : ℝ) - 2)) * (1 - 0))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow))
    have heq : 1 + (2 / ((d : ℝ) - 2)) * (1 - (0 : ℝ)) = (d : ℝ) / ((d : ℝ) - 2) := by
      field_simp [hd2.ne']; ring
    rw [heq] at h1
    exact h1
  have hev : ∀ᶠ n in Filter.atTop, r < 1 + expSeq d n :=
    hlim.eventually (Ioi_mem_nhds hr)
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨n, hn.le⟩

/-! ### Public theorems -/

/-- **GPV §4.4.1, equation (4.15)** (printed p. 40; from Proposition 4.4 with `φ(z) = z ^ (β + 1)`):
For a `C^{2,1}` spatially periodic positive solution `m` of `m_t + div(b m) = Δ m` on `ℝ^d × [0, T]`
and `β > 0`, `t ↦ ∫ m(x, t)^(β + 1) dx` is `C¹` on `[0, T]` and satisfies
`d/dt ∫ m^(β + 1) + (4 β / (β + 1)) ∫ ‖∇(m^((β + 1)/2))‖² = -β ∫ (div b) m^(β + 1)`. -/
theorem fokker_planck_divergence_power_identity {d : ℕ} {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) :
    ContDiffOn ℝ 1
        (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ (β + 1))
        (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ (β + 1))
            (Set.Icc 0 T) t +
          (4 * β / (β + 1)) *
            (∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, t) ^ ((β + 1) / 2)) x‖ ^ 2) =
        -β * (∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x) *
            m (x, t) ^ (β + 1)) := by
  have hβ1 : β + 1 ≠ 0 := by linarith
  let φ : ℝ → ℝ := fun z => z ^ (β + 1)
  have hφ : ContDiffOn ℝ 2 φ (Ioi 0) := fun z hz =>
    (Real.contDiffAt_rpow_const_of_ne (mem_Ioi.mp hz).ne').contDiffWithinAt
  have hφ' : ∀ z ∈ Ioi (0 : ℝ), deriv (fun w : ℝ => w ^ (β + 1)) z = (β + 1) * z ^ β := by
    intro z hz
    have h := (Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl (mem_Ioi.mp hz).ne')).deriv
    simpa [add_sub_cancel_right] using h
  have hφ'' : ∀ z ∈ Ioi (0 : ℝ),
      deriv (deriv (fun w : ℝ => w ^ (β + 1))) z = (β + 1) * β * z ^ (β - 1) := by
    intro z hz
    have h1 : deriv (fun w : ℝ => w ^ (β + 1)) =ᶠ[𝓝 z] fun w : ℝ => (β + 1) * w ^ β := by
      filter_upwards [Ioi_mem_nhds hz] with w hw
      exact hφ' w hw
    rw [h1.deriv_eq]
    have h2 : HasDerivAt (fun w : ℝ => (β + 1) * w ^ β) ((β + 1) * (β * z ^ (β - 1))) z :=
      (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hz).ne')).const_mul (β + 1)
    rw [h2.deriv]; ring
  obtain ⟨hcd, hids⟩ :=
    fokker_planck_entropy_dissipation hT hm hmx hm_per hm_pos hb hb_per hφ hpde
  refine ⟨hcd, fun t ht => ?_⟩
  have hid := (hids t ht).1
  have hterm1 :
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x) *
          (m (x, t) * deriv φ (m (x, t)) - φ (m (x, t)))) =
      β * (∫ x in AnalysisBase.Domains.euclideanCell d,
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x) *
          m (x, t) ^ (β + 1)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hpos : 0 < m (x, t) := hm_pos x t ht
    dsimp only [φ]
    rw [hφ' (m (x, t)) hpos]
    have hpow : m (x, t) * m (x, t) ^ β = m (x, t) ^ (β + 1) := by
      calc m (x, t) * m (x, t) ^ β
          = m (x, t) ^ (1 : ℝ) * m (x, t) ^ β := by rw [Real.rpow_one]
        _ = m (x, t) ^ (1 + β) := (Real.rpow_add hpos _ _).symm
        _ = m (x, t) ^ (β + 1) := by congr 1; ring
    calc (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x) *
            (m (x, t) * ((β + 1) * m (x, t) ^ β) - m (x, t) ^ (β + 1))
        = (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x) *
            ((β + 1) * (m (x, t) * m (x, t) ^ β) - m (x, t) ^ (β + 1)) := by ring
      _ = β * ((∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x) *
            m (x, t) ^ (β + 1)) := by rw [hpow]; ring
  have hterm2 :
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        deriv (deriv φ) (m (x, t)) * ‖gradient (fun y => m (y, t)) x‖ ^ 2) =
      (4 * β / (β + 1)) *
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m (y, t) ^ ((β + 1) / 2)) x‖ ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hpos : 0 < m (x, t) := hm_pos x t ht
    dsimp only [φ]
    rw [hφ'' (m (x, t)) hpos,
      gradient_rpow_half_norm_sq' (α := β + 1)
        ((hmx t ht).differentiable (by norm_num)) (fun y => hm_pos y t ht) x]
    have hexp : β + 1 - 2 = β - 1 := by ring
    rw [hexp]
    field_simp [hβ1]
  rw [hterm1, hterm2] at hid
  linarith

/-- **GPV §4.4.1, equation (4.14)** (printed pp. 39–40):
For `d > 2`, `0 ≤ β_n`, `β_{n+1} = (2 / d) (β_n + 1)`, and continuous `m ≥ 0` on `ℝ^d`,
Hölder's inequality with conjugate exponents `d / 2` and `d / (d - 2)` yields
`∫ m^(2 β_{n+1} + 1) ≤ (∫ m^(β_n + 1))^(2 / d) * (∫ (m^((β_{n+1} + 1)/2))^(2*))^(2 / 2*)`. -/
theorem fokker_planck_divergence_holder_step {d : ℕ} {βn βnext : ℝ}
    (hd : 2 < (d : ℝ)) (hβn : 0 ≤ βn) (hβnext : βnext = (2 / (d : ℝ)) * (βn + 1))
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm_cont : Continuous m) (hm_nonneg : ∀ x, 0 ≤ m x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ (2 * βnext + 1)) ≤
      (∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ (βn + 1)) ^ (2 / (d : ℝ)) *
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          (m x ^ ((βnext + 1) / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
          (2 / (2 * (d : ℝ) / ((d : ℝ) - 2))) := by
  have hd0 : 0 < (d : ℝ) := by linarith
  have hd2 : 0 < (d : ℝ) - 2 := by linarith
  have hβnext_pos : 0 < βnext := by
    rw [hβnext]
    exact mul_pos (div_pos two_pos hd0) (by linarith)
  let s₁ : ℝ := (d : ℝ) / 2
  let s₂ : ℝ := (d : ℝ) / ((d : ℝ) - 2)
  have hs₁ : 1 < s₁ := (one_lt_div two_pos).mpr hd
  have hconj : s₁.HolderConjugate s₂ := by
    refine Real.holderConjugate_iff.mpr ⟨hs₁, ?_⟩
    dsimp only [s₁, s₂]
    field_simp [hd0.ne', hd2.ne']
    ring
  let f : E d → ℝ := fun x => m x ^ βnext
  let g : E d → ℝ := fun x => m x ^ (βnext + 1)
  have hfg : ∀ x : E d, m x ^ (2 * βnext + 1) = f x * g x := fun x => by
    dsimp only [f, g]
    rcases eq_or_lt_of_le (hm_nonneg x) with hm0 | hm_pos
    · rw [← hm0, Real.zero_rpow (by linarith), Real.zero_rpow hβnext_pos.ne', zero_mul]
    · rw [← Real.rpow_add hm_pos]; congr 1; ring
  have hfp : ∀ x : E d, f x ^ s₁ = m x ^ (βn + 1) := fun x => by
    dsimp only [f, s₁]
    rw [← Real.rpow_mul (hm_nonneg x)]
    congr 1
    rw [hβnext]
    field_simp [hd0.ne']
  have hgp : ∀ x : E d, g x ^ s₂ =
      (m x ^ ((βnext + 1) / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2)) := fun x => by
    dsimp only [g, s₂]
    rw [← Real.rpow_mul (hm_nonneg x), ← Real.rpow_mul (hm_nonneg x)]
    congr 1
    field_simp [hd2.ne']
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hm_nonneg x) βnext)
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hm_nonneg x) (βnext + 1))
    (memLp_euclideanCell_of_continuous (hm_cont.rpow_const fun _ => Or.inr hβnext_pos.le) s₁)
    (memLp_euclideanCell_of_continuous
      (hm_cont.rpow_const (p := βnext + 1) fun _ => Or.inr (by linarith)) s₂)
  have h1 : (∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ (2 * βnext + 1)) =
      ∫ x in AnalysisBase.Domains.euclideanCell d, f x * g x :=
    integral_congr_ae (Filter.Eventually.of_forall hfg)
  have h2 : (∫ x in AnalysisBase.Domains.euclideanCell d, f x ^ s₁) =
      ∫ x in AnalysisBase.Domains.euclideanCell d, m x ^ (βn + 1) :=
    integral_congr_ae (Filter.Eventually.of_forall hfp)
  have h3 : (∫ x in AnalysisBase.Domains.euclideanCell d, g x ^ s₂) =
      ∫ x in AnalysisBase.Domains.euclideanCell d,
        (m x ^ ((βnext + 1) / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2)) :=
    integral_congr_ae (Filter.Eventually.of_forall hgp)
  have he1 : 1 / s₁ = 2 / (d : ℝ) := by dsimp only [s₁]; exact one_div_div (d : ℝ) 2
  have he2 : 1 / s₂ = 2 / (2 * (d : ℝ) / ((d : ℝ) - 2)) := by
    dsimp only [s₂]
    field_simp [hd0.ne', hd2.ne']
  rw [h1, ← h2, ← h3, ← he1, ← he2]
  exact hholder

/-- **Single induction step of GPV Theorem 4.11** (printed pp. 39–40):
Given `d > 2`, `0 < T`, `0 ≤ β_n`, `β_{n+1} = (2 / d) (β_n + 1)`, and positive bounds `M_n`,
`C_div`, `M₀`, `C_S`, there exists `M_next > 0` (independent of `m` and `b`) such that any
`C^{2,1}` spatially periodic positive Fokker–Planck solution `m` with `∫ m(x, t)^{β_n + 1} ≤ M_n`,
`∫ m(x, 0)^{β_{n+1} + 1} ≤ M₀`, `∫_0^T ∫ |div b|² m ≤ C_div`, and the torus Sobolev inequality
(GPV Proposition 4.10) with constant `C_S` satisfies `∫ m(x, t)^{β_{n+1} + 1} ≤ M_next` for all
`t ∈ [0, T]`. -/
theorem fokker_planck_divergence_bound_step {d : ℕ} {T βn βnext M_n C_div M₀ C_S : ℝ}
    (hd : 2 < (d : ℝ)) (hT : 0 < T) (hβn : 0 ≤ βn)
    (hβnext : βnext = (2 / (d : ℝ)) * (βn + 1))
    (hMn : 0 < M_n) (hCdiv : 0 < C_div) (hM₀ : 0 < M₀) (hCS : 0 < C_S) :
    ∃ M_next : ℝ, 0 < M_next ∧
      ∀ {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
        {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)},
        ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t))) →
        (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t))) →
        (∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)) →
        ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t))) →
        (∀ x, ∀ t ∈ Set.Icc 0 T,
          derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
            ∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
            ∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i
                (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) →
        (∀ t ∈ Set.Icc 0 T,
          (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t) ^ (βn + 1)) ≤ M_n) →
        (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0) ^ (βnext + 1)) ≤ M₀ →
        (∫ s in Set.Ioc 0 T,
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) ^ 2 *
              m (x, s)) ≤ C_div →
        (∀ t ∈ Set.Icc 0 T,
          (∫ x in AnalysisBase.Domains.euclideanCell d,
              (m (x, t) ^ ((βnext + 1) / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
              (2 / (2 * (d : ℝ) / ((d : ℝ) - 2))) ≤
            C_S * ((∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, t) ^ ((βnext + 1) / 2)) x‖ ^ 2) + 1)) →
        ∀ t ∈ Set.Icc 0 T,
          (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t) ^ (βnext + 1)) ≤ M_next := by
  have hd0 : 0 < (d : ℝ) := by linarith
  have hβnext_pos : 0 < βnext := by
    rw [hβnext]
    exact mul_pos (div_pos two_pos hd0) (by linarith)
  have hβnext1 : 0 < βnext + 1 := by linarith
  let K : ℝ := M_n ^ (2 / (d : ℝ)) * C_S
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos hMn _) hCS
  let δ : ℝ := (4 * βnext / (βnext + 1)) / K
  have hδ : 0 < δ := div_pos (div_pos (by linarith) hβnext1) hK
  let C_δ : ℝ := βnext ^ 2 / (4 * δ)
  have hCδ : 0 < C_δ := div_pos (sq_pos_of_pos hβnext_pos) (by linarith)
  let c₀ : ℝ := 4 * βnext / (βnext + 1)
  have hc₀ : 0 < c₀ := div_pos (by linarith) hβnext1
  let M_next : ℝ := M₀ + C_δ * C_div + c₀ * T
  have hMnext : 0 < M_next := by dsimp only [M_next]; positivity
  refine ⟨M_next, hMnext, fun {m} {b} hm hmx hm_per hm_pos hb hb_per hpde
    hMn_bound hm0_bound hdiv_bound hsob => ?_⟩
  obtain ⟨hF_cd, hF_id⟩ :=
    fokker_planck_divergence_power_identity hT hβnext_pos hm hmx hm_per hm_pos hb hb_per hpde
  let F : ℝ → ℝ := fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ (βnext + 1)
  let D : ℝ → ℝ := fun s =>
    ∫ x in AnalysisBase.Domains.euclideanCell d,
      (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) ^ 2 * m (x, s)
  -- Pointwise differential inequality F'(s) ≤ C_δ * D(s) + c₀ for every s ∈ [0, T]
  have hF_deriv_le : ∀ s ∈ Icc 0 T, derivWithin F (Icc 0 T) s ≤ C_δ * D s + c₀ := by
    intro s hs
    have hid := hF_id s hs
    have hm_cont : Continuous (fun x => m (x, s)) := (hmx s hs).continuous
    have hdiv_cont : Continuous
        (fun x => ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) := by
      have hud : UniqueDiffOn ℝ (Set.univ ×ˢ Icc 0 T : Set (E d × ℝ)) :=
        uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
      have hfd_cont : ContinuousOn (fderivWithin ℝ b (Set.univ ×ˢ Icc 0 T))
          (Set.univ ×ˢ Icc 0 T) := hb.continuousOn_fderivWithin hud le_rfl
      have hsum : Continuous (fun x => ∑ i : Fin d,
          (fderivWithin ℝ b (Set.univ ×ˢ Icc 0 T) (x, s) (EuclideanSpace.single i 1, 0)) i) := by
        refine continuous_finsetSum Finset.univ fun i _ => ?_
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          ((hfd_cont.clm_apply continuousOn_const).comp_continuous
            (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hs⟩)
      refine hsum.congr fun x => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (partialDeriv_b_eq_fderivWithin hT hb i hs).symm
    -- Pointwise Young: -βnext * div b * m^(βnext + 1) ≤ C_δ * (div b)^2 * m + δ * m^(2 βnext + 1)
    have hpt : ∀ x : E d,
        -βnext * ((∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) *
          m (x, s) ^ (βnext + 1)) ≤
        C_δ * ((∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) ^ 2 *
          m (x, s)) + δ * m (x, s) ^ (2 * βnext + 1) := by
      intro x
      set divb : ℝ := ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x
      have hpos : 0 < m (x, s) := hm_pos x s hs
      have hsq : 0 ≤ (βnext / (2 * Real.sqrt δ) * divb * Real.sqrt (m (x, s)) +
          Real.sqrt δ * m (x, s) ^ (βnext + 1 / 2)) ^ 2 := sq_nonneg _
      have hsqrt_δ : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ.le
      have hsqrt_m : Real.sqrt (m (x, s)) ^ 2 = m (x, s) := Real.sq_sqrt hpos.le
      have hm_pow1 :
          Real.sqrt (m (x, s)) * m (x, s) ^ (βnext + 1 / 2) = m (x, s) ^ (βnext + 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos]; congr 1; ring
      have hm_pow2 : (m (x, s) ^ (βnext + 1 / 2)) ^ 2 = m (x, s) ^ (2 * βnext + 1) := by
        rw [sq, ← Real.rpow_add hpos]; congr 1; ring
      have hexp :
          (βnext / (2 * Real.sqrt δ) * divb * Real.sqrt (m (x, s)) +
            Real.sqrt δ * m (x, s) ^ (βnext + 1 / 2)) ^ 2 =
          C_δ * (divb ^ 2 * m (x, s)) + δ * m (x, s) ^ (2 * βnext + 1) +
            βnext * (divb * m (x, s) ^ (βnext + 1)) := by
        have hsd_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
        calc (βnext / (2 * Real.sqrt δ) * divb * Real.sqrt (m (x, s)) +
                Real.sqrt δ * m (x, s) ^ (βnext + 1 / 2)) ^ 2
            = (βnext ^ 2 / (4 * Real.sqrt δ ^ 2)) * (divb ^ 2 * Real.sqrt (m (x, s)) ^ 2) +
                Real.sqrt δ ^ 2 * (m (x, s) ^ (βnext + 1 / 2)) ^ 2 +
                βnext * (divb * (Real.sqrt (m (x, s)) * m (x, s) ^ (βnext + 1 / 2))) := by
              field_simp [hsd_ne]; ring
          _ = C_δ * (divb ^ 2 * m (x, s)) + δ * m (x, s) ^ (2 * βnext + 1) +
                βnext * (divb * m (x, s) ^ (βnext + 1)) := by
              rw [hsqrt_δ, hsqrt_m, hm_pow1, hm_pow2]
      linarith
    have hint_lhs : IntegrableOn
        (fun x => -βnext *
          ((∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) *
            m (x, s) ^ (βnext + 1)))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell
        (continuous_const.mul (hdiv_cont.mul
          (hm_cont.rpow_const fun y => Or.inl (hm_pos y s hs).ne')))
    have hint_D : IntegrableOn
        (fun x => (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) ^ 2 *
          m (x, s))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell ((hdiv_cont.pow 2).mul hm_cont)
    have hint_m : IntegrableOn
        (fun x => m (x, s) ^ (2 * βnext + 1))
        (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell
        (hm_cont.rpow_const fun y => Or.inl (hm_pos y s hs).ne')
    have hint_bound :
        -βnext * (∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) *
            m (x, s) ^ (βnext + 1)) ≤
        C_δ * D s + δ * (∫ x in AnalysisBase.Domains.euclideanCell d,
          m (x, s) ^ (2 * βnext + 1)) := by
      calc -βnext * (∫ x in AnalysisBase.Domains.euclideanCell d,
              (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) *
                m (x, s) ^ (βnext + 1))
          = ∫ x in AnalysisBase.Domains.euclideanCell d,
              -βnext * ((∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) *
                m (x, s) ^ (βnext + 1)) := (integral_const_mul _ _).symm
        _ ≤ ∫ x in AnalysisBase.Domains.euclideanCell d,
              (C_δ * ((∑ i : Fin d,
                AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) ^ 2 *
                m (x, s)) + δ * m (x, s) ^ (2 * βnext + 1)) :=
            integral_mono hint_lhs ((hint_D.const_mul _).add (hint_m.const_mul _)) hpt
        _ = C_δ * D s + δ * (∫ x in AnalysisBase.Domains.euclideanCell d,
              m (x, s) ^ (2 * βnext + 1)) := by
            rw [integral_add (hint_D.const_mul _) (hint_m.const_mul _),
              integral_const_mul, integral_const_mul]
    -- Combine Hölder (4.14) and Sobolev hypothesis
    have hhold := fokker_planck_divergence_holder_step hd hβn hβnext hm_cont
      (fun x => (hm_pos x s hs).le)
    have hMn_rpow :
        (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ (βn + 1)) ^ (2 / (d : ℝ)) ≤
        M_n ^ (2 / (d : ℝ)) :=
      Real.rpow_le_rpow
        (integral_nonneg fun x => (Real.rpow_pos_of_pos (hm_pos x s hs) _).le)
        (hMn_bound s hs) (div_nonneg two_pos.le hd0.le)
    have hsob_nonneg :
        0 ≤ (∫ x in AnalysisBase.Domains.euclideanCell d,
          (m (x, s) ^ ((βnext + 1) / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
          (2 / (2 * (d : ℝ) / ((d : ℝ) - 2))) :=
      Real.rpow_nonneg
        (integral_nonneg fun x => Real.rpow_nonneg
          (Real.rpow_nonneg (hm_pos x s hs).le _) _) _
    have hm_bound :
        (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ (2 * βnext + 1)) ≤
        K * ((∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m (y, s) ^ ((βnext + 1) / 2)) x‖ ^ 2) + 1) := by
      calc (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ (2 * βnext + 1))
          ≤ (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ (βn + 1)) ^ (2 / (d : ℝ)) *
              (∫ x in AnalysisBase.Domains.euclideanCell d,
                (m (x, s) ^ ((βnext + 1) / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
                (2 / (2 * (d : ℝ) / ((d : ℝ) - 2))) := hhold
        _ ≤ M_n ^ (2 / (d : ℝ)) *
              (∫ x in AnalysisBase.Domains.euclideanCell d,
                (m (x, s) ^ ((βnext + 1) / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
                (2 / (2 * (d : ℝ) / ((d : ℝ) - 2))) :=
            mul_le_mul_of_nonneg_right hMn_rpow hsob_nonneg
        _ ≤ M_n ^ (2 / (d : ℝ)) *
              (C_S * ((∫ x in AnalysisBase.Domains.euclideanCell d,
                ‖gradient (fun y => m (y, s) ^ ((βnext + 1) / 2)) x‖ ^ 2) + 1)) :=
            mul_le_mul_of_nonneg_left (hsob s hs) (Real.rpow_pos_of_pos hMn _).le
        _ = K * ((∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, s) ^ ((βnext + 1) / 2)) x‖ ^ 2) + 1) := by
            dsimp only [K]; ring
    have hδK : δ * K = c₀ := div_mul_cancel₀ c₀ hK.ne'
    have hδm : δ * (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s) ^ (2 * βnext + 1)) ≤
        c₀ * (∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m (y, s) ^ ((βnext + 1) / 2)) x‖ ^ 2) + c₀ := by
      have := mul_le_mul_of_nonneg_left hm_bound hδ.le
      rw [← mul_assoc, hδK] at this
      linarith
    have hid' : derivWithin F (Icc 0 T) s +
        c₀ * (∫ x in AnalysisBase.Domains.euclideanCell d,
          ‖gradient (fun y => m (y, s) ^ ((βnext + 1) / 2)) x‖ ^ 2) =
        -βnext * (∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) *
            m (x, s) ^ (βnext + 1)) := hid
    linarith
  -- Integrate F'(s) ≤ C_δ * D(s) + c₀ on [0, t]
  have hD_cont : ContinuousOn D (Icc 0 T) :=
    continuousOn_slice_integral (continuousOn_div_b_sq_mul_m hT hm hb)
  have hF'_cont : ContinuousOn (derivWithin F (Icc 0 T)) (Icc 0 T) :=
    hF_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have : F 0 ≤ M₀ := hm0_bound
    have h1 : 0 ≤ C_δ * C_div + c₀ * T := by positivity
    dsimp only [F, M_next] at this ⊢
    linarith
  have hsub : Icc 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hF_derivAt : ∀ s ∈ Ioo 0 t, HasDerivAt F (derivWithin F (Icc 0 T) s) s := by
    intro s hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hd_within : DifferentiableWithinAt ℝ F (Icc 0 T) s :=
      hF_cd.differentiableOn one_ne_zero s hsT
    exact hd_within.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  have hftc : F t - F 0 = ∫ s in Ioc 0 t, derivWithin F (Icc 0 T) s := by
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
      (hF_cd.continuousOn.mono hsub) hF_derivAt
      ((hF'_cont.mono hsub).intervalIntegrable_of_Icc ht_pos.le)
    rw [intervalIntegral.integral_of_le ht_pos.le] at hI
    exact hI.symm
  have hint_F' : IntegrableOn (derivWithin F (Icc 0 T)) (Ioc 0 t) :=
    ((hF'_cont.mono hsub).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint_D_t : IntegrableOn D (Ioc 0 t) :=
    ((hD_cont.mono hsub).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint_D_T : IntegrableOn D (Ioc 0 T) :=
    (hD_cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint_c : IntegrableOn (fun _ : ℝ => c₀) (Ioc 0 t) :=
    integrableOn_const (by simp)
  have hmono_int : (∫ s in Ioc 0 t, derivWithin F (Icc 0 T) s) ≤
      C_δ * (∫ s in Ioc 0 t, D s) + c₀ * t := by
    calc (∫ s in Ioc 0 t, derivWithin F (Icc 0 T) s)
        ≤ ∫ s in Ioc 0 t, (C_δ * D s + c₀) :=
          setIntegral_mono_on hint_F' ((hint_D_t.const_mul _).add hint_c) measurableSet_Ioc
            fun s hs => hF_deriv_le s ⟨hs.1.le, hs.2.trans ht.2⟩
      _ = C_δ * (∫ s in Ioc 0 t, D s) + c₀ * t := by
          rw [integral_add (hint_D_t.const_mul _) hint_c, integral_const_mul,
            setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht_pos.le, sub_zero]
          ring
  have hD_nonneg : ∀ s ∈ Ioc 0 T, 0 ≤ D s := fun s hs =>
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hm_pos x s ⟨hs.1.le, hs.2⟩).le
  have hD_le_T : (∫ s in Ioc 0 t, D s) ≤ ∫ s in Ioc 0 T, D s :=
    setIntegral_mono_set hint_D_T
      (ae_restrict_of_forall_mem measurableSet_Ioc hD_nonneg)
      (Filter.Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
  have hD_le : (∫ s in Ioc 0 t, D s) ≤ C_div := hD_le_T.trans hdiv_bound
  have hct : c₀ * t ≤ c₀ * T := mul_le_mul_of_nonneg_left ht.2 hc₀.le
  have hCd : C_δ * (∫ s in Ioc 0 t, D s) ≤ C_δ * C_div := mul_le_mul_of_nonneg_left hD_le hCδ.le
  dsimp only [F, M_next] at hftc hm0_bound ⊢
  linarith

/-- **GPV §4.4.1, Theorem 4.11 (part 1, `d > 2`)** (printed pp. 39–40):
For `d > 2`, `0 < T`, `1 ≤ r < d / (d - 2)`, and positive bounds `C_div`, `M₀`, `C_S`, there exists
`C_r > 0` (independent of `m` and `b`) such that any `C^{2,1}` spatially periodic positive
Fokker–Planck solution `m` on `ℝ^d × [0, T]` with unit initial mass `∫ m(x, 0) dx = 1`, initial
upper bound `∀ x, m(x, 0) ≤ M₀`, divergence bound `∫_0^T ∫ |div b|² m ≤ C_div`, and the torus
Sobolev inequality (GPV Proposition 4.10) with constant `C_S` satisfies `∫ m(x, t)^r dx ≤ C_r` for
every `t ∈ [0, T]`. -/
theorem fokker_planck_divergence_bound {d : ℕ} {T r C_div M₀ C_S : ℝ}
    (hd : 2 < (d : ℝ)) (hT : 0 < T) (hr1 : 1 ≤ r) (hr2 : r < (d : ℝ) / ((d : ℝ) - 2))
    (hCdiv : 0 < C_div) (hM₀ : 0 < M₀) (hCS : 0 < C_S) :
    ∃ C_r : ℝ, 0 < C_r ∧
      ∀ {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
        {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)},
        ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t))) →
        (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t))) →
        (∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)) →
        ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t))) →
        (∀ x, ∀ t ∈ Set.Icc 0 T,
          derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
            ∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
            ∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i
                (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) →
        (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0)) = 1 →
        (∀ x, m (x, 0) ≤ M₀) →
        (∫ s in Set.Ioc 0 T,
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) ^ 2 *
              m (x, s)) ≤ C_div →
        (∀ β : ℝ, 0 < β → β < 2 / ((d : ℝ) - 2) → ∀ t ∈ Set.Icc 0 T,
          (∫ x in AnalysisBase.Domains.euclideanCell d,
              (m (x, t) ^ ((β + 1) / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
              (2 / (2 * (d : ℝ) / ((d : ℝ) - 2))) ≤
            C_S * ((∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, t) ^ ((β + 1) / 2)) x‖ ^ 2) + 1)) →
        ∀ t ∈ Set.Icc 0 T,
          (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t) ^ r) ≤ C_r := by
  -- Prove by induction on n that ∃ M_n > 0 bounding ∫ m(x, t)^(expSeq d n + 1) dx
  have hind : ∀ n : ℕ, ∃ M_n : ℝ, 0 < M_n ∧
      ∀ {m : E d × ℝ → ℝ} {b : E d × ℝ → E d},
        ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t))) →
        (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t))) →
        (∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t)) →
        ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t))) →
        (∀ x, ∀ t ∈ Set.Icc 0 T,
          derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
            ∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
            ∑ i : Fin d,
              AnalysisBase.Domains.partialDeriv i
                (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) →
        (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0)) = 1 →
        (∀ x, m (x, 0) ≤ M₀) →
        (∫ s in Set.Ioc 0 T,
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i) x) ^ 2 *
              m (x, s)) ≤ C_div →
        (∀ β : ℝ, 0 < β → β < 2 / ((d : ℝ) - 2) → ∀ t ∈ Set.Icc 0 T,
          (∫ x in AnalysisBase.Domains.euclideanCell d,
              (m (x, t) ^ ((β + 1) / 2)) ^ (2 * (d : ℝ) / ((d : ℝ) - 2))) ^
              (2 / (2 * (d : ℝ) / ((d : ℝ) - 2))) ≤
            C_S * ((∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => m (y, t) ^ ((β + 1) / 2)) x‖ ^ 2) + 1)) →
        ∀ t ∈ Set.Icc 0 T,
          (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t) ^ (expSeq d n + 1)) ≤ M_n := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, one_pos, fun {m} {b} hm hmx hm_per _ hb hb_per hpde hm0_mass _ _ _ t ht => ?_⟩
      rw [expSeq_zero, zero_add]
      simp only [Real.rpow_one]
      have hcons := fokker_planck_mass_conservation hT hm hmx hm_per hb hb_per hpde
        (m₀ := fun x => m (x, 0)) (fun _ => rfl) t ht
      rw [hcons, hm0_mass]
    | succ n ih =>
      obtain ⟨M_n, hMn_pos, hMn_bound⟩ := ih
      have hβn0 : 0 ≤ expSeq d n := (expSeq_bounds hd n).1
      have hβnext_eq : expSeq d (n + 1) = (2 / (d : ℝ)) * (expSeq d n + 1) := expSeq_succ hd n
      have hβnext_pos : 0 < expSeq d (n + 1) := expSeq_pos_succ hd n
      have hβnext_lt : expSeq d (n + 1) < 2 / ((d : ℝ) - 2) := (expSeq_bounds hd (n + 1)).2
      have hM0_pow_pos : 0 < M₀ ^ (expSeq d (n + 1) + 1) := Real.rpow_pos_of_pos hM₀ _
      obtain ⟨M_next, hMnext_pos, hstep⟩ :=
        fokker_planck_divergence_bound_step hd hT hβn0 hβnext_eq hMn_pos hCdiv hM0_pow_pos hCS
      refine ⟨M_next, hMnext_pos, fun {m} {b} hm hmx hm_per hm_pos hb hb_per hpde
        hm0_mass hm0_le hdiv_bound hsob => ?_⟩
      have hm0_int :
          (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0) ^ (expSeq d (n + 1) + 1)) ≤
          M₀ ^ (expSeq d (n + 1) + 1) := by
        have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
        have hint_m0 : IntegrableOn (fun x => m (x, 0) ^ (expSeq d (n + 1) + 1))
            (AnalysisBase.Domains.euclideanCell d) :=
          AnalysisBase.Domains.integrableOn_euclideanCell
            ((hmx 0 h0mem).continuous.rpow_const fun y => Or.inl (hm_pos y 0 h0mem).ne')
        have hint_c : IntegrableOn (fun _ : E d => M₀ ^ (expSeq d (n + 1) + 1))
            (AnalysisBase.Domains.euclideanCell d) :=
          AnalysisBase.Domains.integrableOn_euclideanCell continuous_const
        calc (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, 0) ^ (expSeq d (n + 1) + 1))
            ≤ ∫ _x in AnalysisBase.Domains.euclideanCell d, M₀ ^ (expSeq d (n + 1) + 1) :=
              integral_mono hint_m0 hint_c fun x =>
                Real.rpow_le_rpow (hm_pos x 0 h0mem).le (hm0_le x) (by linarith)
          _ = M₀ ^ (expSeq d (n + 1) + 1) := by
              rw [show (fun _ : E d => M₀ ^ (expSeq d (n + 1) + 1)) =
                fun _ => M₀ ^ (expSeq d (n + 1) + 1) * 1 by ext; ring,
                integral_const_mul, integral_one_euclideanCell, mul_one]
      exact hstep hm hmx hm_per hm_pos hb hb_per hpde
        (hMn_bound hm hmx hm_per hm_pos hb hb_per hpde hm0_mass hm0_le hdiv_bound hsob)
        hm0_int hdiv_bound (hsob (expSeq d (n + 1)) hβnext_pos hβnext_lt)
  -- Choose N with r ≤ 1 + expSeq d N and apply Hölder on the unit-measure torus cell
  obtain ⟨N, hN⟩ := exists_expSeq_ge hd hr2
  obtain ⟨M_N, hMN_pos, hMN_bound⟩ := hind N
  have hR_eq : 1 + expSeq d N = expSeq d N + 1 := add_comm _ _
  have hrR : r ≤ expSeq d N + 1 := hR_eq ▸ hN
  have hr_pos : 0 < r := by linarith
  have hR_pos : 0 < expSeq d N + 1 := lt_of_lt_of_le hr_pos hrR
  refine ⟨M_N ^ (r / (expSeq d N + 1)), Real.rpow_pos_of_pos hMN_pos _,
    fun {m} {b} hm hmx hm_per hm_pos hb hb_per hpde hm0_mass hm0_le hdiv_bound hsob t ht => ?_⟩
  have h1 := integral_rpow_le_of_le_exp hr_pos hrR (hmx t ht).continuous
    (fun x => (hm_pos x t ht).le)
  have h2 := hMN_bound hm hmx hm_per hm_pos hb hb_per hpde hm0_mass hm0_le hdiv_bound hsob t ht
  have h3 : (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t) ^ (expSeq d N + 1)) ^
      (r / (expSeq d N + 1)) ≤ M_N ^ (r / (expSeq d N + 1)) :=
    Real.rpow_le_rpow
      (integral_nonneg fun x => (Real.rpow_pos_of_pos (hm_pos x t ht) _).le)
      h2 (div_nonneg hr_pos.le hR_pos.le)
  exact h1.trans h3

end PDEBase.FokkerPlanck
