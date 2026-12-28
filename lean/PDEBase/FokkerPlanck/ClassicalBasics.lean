/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Domains.BoxIntegrationByParts
import PDEBase.FokkerPlanck.PeriodicFlux
import AnalysisBase.Domains.EuclideanCell

/-!
# Classical Conservation of Mass and Positivity Preservation for Transport and Fokker–Planck

This module proves conservation of mass (Proposition 4.1) and positivity preservation
(Proposition 4.3) from Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game
Systems* (Springer, 2016, Chapter 4, §4.1, printed pp. 35–36), for classical spatially periodic
solutions on the torus model `AnalysisBase.Domains` over `[0, T]` (`0 < T`):

* `transport_mass_conservation`: conservation of mass over `euclideanCell d` for classical `C¹`
  periodic solutions of the transport equation `m_t + div_x (b m) = 0`.
* `fokker_planck_mass_conservation`: conservation of mass over `euclideanCell d` for classical
  `C^{2,1}` periodic solutions of the Fokker–Planck equation `m_t + div_x (b m) = Δ_x m`.
* `transport_nonneg`: nonnegativity preservation (`0 ≤ m₀ → 0 ≤ m`) for classical `C¹` periodic
  solutions of the transport equation `m_t + div_x (b m) = 0`.
* `fokker_planck_nonneg`: nonnegativity preservation (`0 ≤ m₀ → 0 ≤ m`) for classical `C^{2,1}`
  periodic solutions of the Fokker–Planck equation `m_t + div_x (b m) = Δ_x m`.

Following the packet specification, no `structure` for classical solutions and no new public
definitions are introduced; all PDEs and regularity assumptions are stated explicitly in terms of
`AnalysisBase.Domains.IsPeriodic`, `AnalysisBase.Domains.partialDeriv`,
`AnalysisBase.Domains.euclideanCell`, and `derivWithin`.
-/

open MeasureTheory Set Filter Finset
open scoped ContDiff Topology

namespace PDEBase.FokkerPlanck

open AnalysisBase.Domains (exists_periodic_shift_mem_closedCell partialDeriv_eq_zero_of_forall_le)

/-! ### Private regularity and cell-calculus helpers -/

private theorem contDiff_slice_x {d : ℕ} {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin d) × ℝ → E}
    (hf : ContDiffOn ℝ 1 f (univ ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ 1 (fun x => f (x, t)) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, ht⟩

private theorem contDiffOn_slice_t {d : ℕ} {T : ℝ} {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (univ ×ˢ Icc 0 T)) (x : EuclideanSpace ℝ (Fin d)) :
    ContDiffOn ℝ 1 (fun s => f (x, s)) (Icc 0 T) :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hs => ⟨trivial, hs⟩

private theorem hasDerivWithinAt_slice_t_eq {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (univ ×ˢ Icc 0 T))
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => f (x, s))
      (fderivWithin ℝ f (univ ×ˢ Icc 0 T) (x, t) (0, 1)) (Icc 0 T) t := by
  have hdiff : HasFDerivWithinAt f (fderivWithin ℝ f (univ ×ˢ Icc 0 T) (x, t))
      (univ ×ˢ Icc 0 T) (x, t) :=
    (hf.differentiableOn (by decide) (x, t) ⟨trivial, ht⟩).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun s : ℝ => (x, s)) (0, 1) (Icc 0 T) t :=
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have _ := hT
  exact hdiff.comp_hasDerivWithinAt t hpath fun _ hs => ⟨trivial, hs⟩

private theorem continuousOn_derivWithin_slice_t {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (univ ×ˢ Icc 0 T)) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      derivWithin (fun s => f (p.1, s)) (Icc 0 T) p.2) (univ ×ˢ Icc 0 T) := by
  have hQ : UniqueDiffOn ℝ (univ ×ˢ Icc 0 T) :=
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).prod (uniqueDiffOn_Icc hT)
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      fderivWithin ℝ f (univ ×ˢ Icc 0 T) p (0, 1)) (univ ×ˢ Icc 0 T) :=
    (hf.continuousOn_fderivWithin hQ le_rfl).clm_apply continuousOn_const
  refine hcont.congr fun p hp => ?_
  exact (hasDerivWithinAt_slice_t_eq hT hf p.1 hp.2).derivWithin (uniqueDiffOn_Icc hT p.2 hp.2)

private theorem continuousOn_partialDeriv_slice_x {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (univ ×ˢ Icc 0 T))
    (i : Fin d) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      AnalysisBase.Domains.partialDeriv i (fun y => f (y, p.2)) p.1) (univ ×ˢ Icc 0 T) := by
  have hQ : UniqueDiffOn ℝ (univ ×ˢ Icc 0 T) :=
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).prod (uniqueDiffOn_Icc hT)
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      fderivWithin ℝ f (univ ×ˢ Icc 0 T) p (EuclideanSpace.single i 1, 0)) (univ ×ˢ Icc 0 T) :=
    (hf.continuousOn_fderivWithin hQ le_rfl).clm_apply continuousOn_const
  refine hcont.congr fun p hp => ?_
  have hdiff : HasFDerivWithinAt f (fderivWithin ℝ f (Set.univ ×ˢ Icc 0 T) p)
      (Set.univ ×ˢ Icc 0 T) p :=
    (hf.differentiableOn (by decide) p hp).hasFDerivWithinAt
  have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => (y, p.2))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hmaps : Set.MapsTo (fun y : EuclideanSpace ℝ (Fin d) => (y, p.2))
      Set.univ (Set.univ ×ˢ Icc 0 T) := fun _ _ => ⟨trivial, hp.2⟩
  have hcomp : HasFDerivWithinAt (fun y => f (y, p.2))
      ((fderivWithin ℝ f (Set.univ ×ˢ Icc 0 T) p).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) Set.univ p.1 :=
    hdiff.comp p.1 hinl.hasFDerivWithinAt hmaps
  have hfderiv : fderiv ℝ (fun y => f (y, p.2)) p.1 =
      (fderivWithin ℝ f (Set.univ ×ˢ Icc 0 T) p).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) :=
    (hasFDerivWithinAt_univ.mp hcomp).fderiv
  simp [AnalysisBase.Domains.partialDeriv, hfderiv]

/-! ### Private Fubini mass-conservation core -/

private theorem isCompact_closedCell (d : ℕ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} =
      e '' Set.pi univ (fun _ : Fin d => Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i trivial
  rw [heq]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image e.continuous

private theorem mass_conservation_of_zero_slice_integral {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ContDiffOn ℝ 1 m (univ ×ˢ Icc 0 T))
    (hm₀ : ∀ x, m (x, 0) = m₀ x)
    (hzero : ∀ s ∈ Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        derivWithin (fun τ => m (x, τ)) (Icc 0 T) s) = 0) :
    ∀ t ∈ Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t)) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, m₀ x := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp_rw [hm₀]
  · let mt_fn : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
      fun p => derivWithin (fun τ => m (p.1, τ)) (Icc 0 T) p.2
    have hmt_cont : ContinuousOn mt_fn (univ ×ˢ Icc 0 T) :=
      continuousOn_derivWithin_slice_t hT hm
    have hftc : ∀ x : EuclideanSpace ℝ (Fin d),
        m (x, t) - m₀ x = ∫ s in Ioc 0 t, mt_fn (x, s) := by
      intro x
      have hsub : Icc 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
      have hm_slice : ContinuousOn (fun τ => m (x, τ)) (Icc 0 t) :=
        ((contDiffOn_slice_t hm x).continuousOn).mono hsub
      have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun τ => m (x, τ)) (mt_fn (x, s)) s := by
        intro s hs
        have hmem : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
        have hd : HasDerivWithinAt (fun τ => m (x, τ)) (mt_fn (x, s)) (Icc 0 T) s := by
          have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
          have hw := hasDerivWithinAt_slice_t_eq hT hm x hsT
          have heq := hw.derivWithin (uniqueDiffOn_Icc hT s hsT)
          dsimp only [mt_fn]
          rw [heq]
          exact hw
        exact hd.hasDerivAt hmem
      have hmt_slice : ContinuousOn (fun s => mt_fn (x, s)) (Icc 0 t) :=
        hmt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs => ⟨trivial, hsub hs⟩
      have hint : IntervalIntegrable (fun s => mt_fn (x, s)) volume 0 t :=
        hmt_slice.intervalIntegrable_of_Icc ht_pos.le
      have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hm_slice
        hderiv hint
      rw [intervalIntegral.integral_of_le ht_pos.le, hm₀ x] at hI
      exact hI.symm
    have hint_t : IntegrableOn (fun x => m (x, t)) (AnalysisBase.Domains.euclideanCell d) :=
      AnalysisBase.Domains.integrableOn_euclideanCell (contDiff_slice_x hm ht).continuous
    have hm₀_eq : m₀ = fun x => m (x, 0) := funext fun x => (hm₀ x).symm
    have hint_0 : IntegrableOn m₀ (AnalysisBase.Domains.euclideanCell d) := by
      rw [hm₀_eq]
      exact AnalysisBase.Domains.integrableOn_euclideanCell
        (contDiff_slice_x hm ⟨le_rfl, hT.le⟩).continuous
    have hdiff_int :
        (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t)) -
          (∫ x in AnalysisBase.Domains.euclideanCell d, m₀ x) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, ∫ s in Ioc 0 t, mt_fn (x, s) := by
      rw [← integral_sub hint_t hint_0]
      refine integral_congr_ae (Filter.Eventually.of_forall hftc)
    let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ×ˢ Icc 0 t
    have hK_comp : IsCompact K := (isCompact_closedCell d).prod isCompact_Icc
    have hK_sub : K ⊆ univ ×ˢ Icc 0 T := fun p hp => ⟨trivial, hp.2.1, hp.2.2.trans ht.2⟩
    have hprod_sub : AnalysisBase.Domains.euclideanCell d ×ˢ Ioc 0 t ⊆ K :=
      fun p hp => ⟨fun i => Ioc_subset_Icc_self (hp.1 i), Ioc_subset_Icc_self hp.2⟩
    have hint_prod : Integrable mt_fn
        ((volume.restrict (AnalysisBase.Domains.euclideanCell d)).prod
          (volume.restrict (Ioc 0 t))) := by
      rw [Measure.prod_restrict]
      exact ((hmt_cont.mono hK_sub).integrableOn_compact hK_comp).mono_set hprod_sub
    have hfub :
        (∫ x in AnalysisBase.Domains.euclideanCell d, ∫ s in Ioc 0 t, mt_fn (x, s)) =
          ∫ s in Ioc 0 t, ∫ x in AnalysisBase.Domains.euclideanCell d, mt_fn (x, s) :=
      (integral_prod mt_fn hint_prod).symm.trans (integral_prod_symm mt_fn hint_prod)
    rw [hfub] at hdiff_int
    have hrhs :
        (∫ s in Ioc 0 t, ∫ x in AnalysisBase.Domains.euclideanCell d, mt_fn (x, s)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs =>
        hzero s ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [hrhs] at hdiff_int
    exact sub_eq_zero.mp hdiff_int

/-! ### Private minimum-principle helpers for positivity preservation -/

private theorem partialDeriv_mul_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    AnalysisBase.Domains.partialDeriv i (fun y => f y * g y) x =
      AnalysisBase.Domains.partialDeriv i f x * g x +
        f x * AnalysisBase.Domains.partialDeriv i g x := by
  unfold AnalysisBase.Domains.partialDeriv
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem nonpos_of_hasDerivWithinAt_Icc_of_isMinOn {ψ : ℝ → ℝ} {T t₀ d' : ℝ}
    (ht₀ : t₀ ∈ Ioc (0 : ℝ) T) (hmin : ∀ s ∈ Icc (0 : ℝ) T, ψ t₀ ≤ ψ s)
    (hd : HasDerivWithinAt ψ d' (Icc 0 T) t₀) : d' ≤ 0 := by
  have hsub : Ioo (0 : ℝ) t₀ ⊆ Icc 0 T \ {t₀} := fun s hs =>
    ⟨⟨hs.1.le, hs.2.le.trans ht₀.2⟩, ne_of_lt hs.2⟩
  have hIoo_mem : Ioo (0 : ℝ) t₀ ∈ 𝓝[<] t₀ :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Iio t₀) (Ioi_mem_nhds ht₀.1)) fun _ hs =>
      ⟨hs.2, hs.1⟩
  have hle_nhds : 𝓝[<] t₀ ≤ 𝓝[Icc 0 T \ {t₀}] t₀ := by
    rw [nhdsWithin_le_iff]
    exact Filter.mem_of_superset hIoo_mem hsub
  have hslope : Tendsto (slope ψ t₀) (𝓝[<] t₀) (𝓝 d') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left hle_nhds
  refine le_of_tendsto hslope ?_
  filter_upwards [hIoo_mem] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hmin s ⟨hs.1.le, hs.2.le.trans ht₀.2⟩))
    (sub_nonpos.mpr hs.2.le)

private theorem partialDeriv_partialDeriv_nonneg_of_forall_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hg : ContDiff ℝ 2 g) (hmin : ∀ y, g x₀ ≤ g y) (i : Fin d) :
    0 ≤ AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i g) x₀ := by
  let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let φ : ℝ → ℝ := fun r => g (x₀ + r • e_i)
  let φ' : ℝ → ℝ := fun r => AnalysisBase.Domains.partialDeriv i g (x₀ + r • e_i)
  let φ'' : ℝ → ℝ := fun r =>
    AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i g) (x₀ + r • e_i)
  have hline : ∀ r : ℝ, HasDerivAt (fun s : ℝ => x₀ + s • e_i) e_i r := fun r => by
    have h0 : HasDerivAt (fun s : ℝ => x₀ + s • e_i) ((1 : ℝ) • e_i) r :=
      ((hasDerivAt_id r).smul_const e_i).const_add x₀
    rw [one_smul] at h0
    exact h0
  have hφ_deriv : ∀ r : ℝ, HasDerivAt φ (φ' r) r := fun r => by
    have hd0 : DifferentiableAt ℝ g (x₀ + r • e_i) :=
      hg.differentiable (by decide) (x₀ + r • e_i)
    exact hd0.hasFDerivAt.comp_hasDerivAt r (hline r)
  have hdg_cd : ContDiff ℝ 1 (AnalysisBase.Domains.partialDeriv i g) :=
    (hg.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hφ'_deriv : ∀ r : ℝ, HasDerivAt φ' (φ'' r) r := fun r => by
    have hd1 : DifferentiableAt ℝ (AnalysisBase.Domains.partialDeriv i g) (x₀ + r • e_i) :=
      hdg_cd.differentiable (by decide) (x₀ + r • e_i)
    exact hd1.hasFDerivAt.comp_hasDerivAt r (hline r)
  have hφ''_cont : Continuous φ'' := by
    have hcont2 : Continuous
        (AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i g)) :=
      (hdg_cd.continuous_fderiv (by decide)).clm_apply continuous_const
    exact hcont2.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hφ'0 : φ' 0 = 0 := by
    simp only [φ', zero_smul, add_zero]
    exact partialDeriv_eq_zero_of_forall_le hmin i
  by_contra hneg
  push Not at hneg
  have hφ''0 : φ'' 0 < 0 := by
    simpa [φ'', zero_smul, add_zero] using hneg
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), φ'' r < 0 :=
    hφ''_cont.continuousAt.eventually (Iio_mem_nhds hφ''0)
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.mp hev
  have hmem : ∀ r ∈ Ioo (-ε) ε, dist r 0 < ε := fun r hr => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact hr
  have hanti' : StrictAntiOn φ' (Ioo (-ε) ε) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun r _ => (hφ'_deriv r).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [interior_Ioo] at hr
    rw [(hφ'_deriv r).deriv]
    exact hall (hmem r hr)
  have hneg' : ∀ r ∈ Ioo 0 ε, φ' r < 0 := fun r hr => by
    have hlt := hanti' ⟨by linarith, hε⟩ ⟨by linarith [hr.1], hr.2⟩ hr.1
    rwa [hφ'0] at hlt
  have hanti : StrictAntiOn φ (Ico 0 ε) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
      (fun r _ => (hφ_deriv r).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [interior_Ico] at hr
    rw [(hφ_deriv r).deriv]
    exact hneg' r hr
  have hlt : φ (ε / 2) < φ 0 :=
    hanti ⟨le_rfl, hε⟩ ⟨by positivity, by linarith⟩ (by positivity)
  have hge : φ 0 ≤ φ (ε / 2) := by
    simpa [φ] using hmin (x₀ + (ε / 2) • e_i)
  linarith

private theorem nonneg_of_evolution_ineq {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ContDiffOn ℝ 1 m (univ ×ˢ Icc 0 T))
    (hm_per : ∀ t ∈ Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hb : ContDiffOn ℝ 1 b (univ ×ˢ Icc 0 T))
    (hm₀ : ∀ x, m (x, 0) = m₀ x)
    (hm₀_nonneg : ∀ x, 0 ≤ m₀ x)
    (hineq : ∀ x₀, ∀ t₀ ∈ Ioc 0 T,
      (∀ y, m (x₀, t₀) ≤ m (y, t₀)) →
        0 ≤ derivWithin (fun s => m (x₀, s)) (Icc 0 T) t₀ +
          (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t₀) i) x₀) *
            m (x₀, t₀)) :
    ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ m (x, t) := by
  let c : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p =>
    ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, p.2) i) p.1
  have hc_cont : ContinuousOn c (univ ×ˢ Icc 0 T) := by
    refine continuousOn_finsetSum univ fun i _ => ?_
    have hbi : ContDiffOn ℝ 1 (fun p => b p i) (univ ×ˢ Icc 0 T) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hb
    exact continuousOn_partialDeriv_slice_x hT hbi i
  let Ccell : Set (EuclideanSpace ℝ (Fin d)) :=
    {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Icc (0 : ℝ) 1}
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) := Ccell ×ˢ Icc 0 T
  have hK_comp : IsCompact K := (isCompact_closedCell d).prod isCompact_Icc
  have hK_ne : K.Nonempty :=
    ⟨(0, 0), fun _ => ⟨by simp, by simp⟩, le_rfl, hT.le⟩
  have hK_sub : K ⊆ univ ×ˢ Icc 0 T := fun _ hp => ⟨trivial, hp.2⟩
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hc_cont.mono hK_sub)
  let lam : ℝ := max M 0 + 1
  have hlam_c : ∀ p ∈ K, 1 ≤ lam + c p := by
    intro p hp
    have habs : |c p| ≤ M := by
      simpa [Real.norm_eq_abs] using hM p hp
    have hnegM : -M ≤ c p := neg_le_of_abs_le habs
    have hle_max : M ≤ max M 0 := le_max_left M 0
    dsimp only [lam]
    linarith
  let w : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p => Real.exp (-lam * p.2) * m p
  have hw_cont : ContinuousOn w K := by
    have hexp : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => Real.exp (-lam * p.2)) K :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn
    exact hexp.mul (hm.continuousOn.mono hK_sub)
  obtain ⟨⟨x₀, t₀⟩, hxt₀_K, hxt₀_min_K⟩ := hK_comp.exists_isMinOn hK_ne hw_cont
  have hxt₀_min : ∀ y, ∀ s ∈ Icc 0 T, w (x₀, t₀) ≤ w (y, s) := by
    intro y s hs
    obtain ⟨k, hyk⟩ := exists_periodic_shift_mem_closedCell y
    have hmem : (y + WithLp.toLp 2 (fun i => (k i : ℝ)), s) ∈ K := ⟨hyk, hs⟩
    have hle : w (x₀, t₀) ≤ w (y + WithLp.toLp 2 (fun i => (k i : ℝ)), s) := hxt₀_min_K hmem
    have hm_eq : m (y + WithLp.toLp 2 (fun i => (k i : ℝ)), s) = m (y, s) := hm_per s hs k y
    dsimp only [w] at hle ⊢
    rwa [hm_eq] at hle
  intro x t ht
  by_contra hlt_m
  push Not at hlt_m
  have hw_neg : w (x₀, t₀) < 0 := by
    have hwx : w (x, t) < 0 :=
      mul_neg_of_pos_of_neg (Real.exp_pos _) hlt_m
    exact (hxt₀_min x t ht).trans_lt hwx
  have hw0 : 0 ≤ w (x₀, 0) := by
    simp only [w, mul_zero, Real.exp_zero, one_mul, hm₀ x₀]
    exact hm₀_nonneg x₀
  have ht₀_ne : t₀ ≠ 0 := by
    intro h0
    rw [h0] at hw_neg
    linarith
  have ht₀_Ioc : t₀ ∈ Ioc 0 T := ⟨lt_of_le_of_ne hxt₀_K.2.1 ht₀_ne.symm, hxt₀_K.2.2⟩
  have hm_neg : m (x₀, t₀) < 0 := by
    by_contra hm_nonneg
    push Not at hm_nonneg
    have : 0 ≤ w (x₀, t₀) := mul_nonneg (Real.exp_pos _).le hm_nonneg
    linarith
  have hm_min_x : ∀ y, m (x₀, t₀) ≤ m (y, t₀) := by
    intro y
    have hle := hxt₀_min y t₀ hxt₀_K.2
    exact le_of_mul_le_mul_left hle (Real.exp_pos (-lam * t₀))
  have hexp_deriv : HasDerivWithinAt (fun s : ℝ => Real.exp (-lam * s))
      (Real.exp (-lam * t₀) * (-lam)) (Icc 0 T) t₀ := by
    have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t₀ := by
      have h0 : HasDerivAt (fun s : ℝ => -lam * s) (-lam * 1) t₀ :=
        (hasDerivAt_id t₀).const_mul (-lam)
      rw [mul_one] at h0
      exact h0
    exact (hlin.exp).hasDerivWithinAt
  have hm_deriv : HasDerivWithinAt (fun s : ℝ => m (x₀, s))
      (derivWithin (fun s => m (x₀, s)) (Icc 0 T) t₀) (Icc 0 T) t₀ := by
    have hw0' := hasDerivWithinAt_slice_t_eq hT hm x₀ hxt₀_K.2
    have heq := hw0'.derivWithin (uniqueDiffOn_Icc hT t₀ hxt₀_K.2)
    rw [heq]
    exact hw0'
  have hw_deriv : HasDerivWithinAt (fun s : ℝ => w (x₀, s))
      (Real.exp (-lam * t₀) * (-lam) * m (x₀, t₀) +
        Real.exp (-lam * t₀) * derivWithin (fun s => m (x₀, s)) (Icc 0 T) t₀)
      (Icc 0 T) t₀ :=
    hexp_deriv.mul hm_deriv
  have hw_dt_nonpos :
      Real.exp (-lam * t₀) * (-lam) * m (x₀, t₀) +
        Real.exp (-lam * t₀) * derivWithin (fun s => m (x₀, s)) (Icc 0 T) t₀ ≤ 0 :=
    nonpos_of_hasDerivWithinAt_Icc_of_isMinOn ht₀_Ioc (fun s hs => hxt₀_min x₀ s hs) hw_deriv
  have hdt_le : derivWithin (fun s => m (x₀, s)) (Icc 0 T) t₀ ≤ lam * m (x₀, t₀) := by
    have hfac : Real.exp (-lam * t₀) *
        (derivWithin (fun s => m (x₀, s)) (Icc 0 T) t₀ - lam * m (x₀, t₀)) ≤ 0 := by
      linarith
    have hsub_le : derivWithin (fun s => m (x₀, s)) (Icc 0 T) t₀ - lam * m (x₀, t₀) ≤ 0 :=
      nonpos_of_mul_nonpos_right hfac (Real.exp_pos (-lam * t₀))
    linarith
  have hpde_ge := hineq x₀ t₀ ht₀_Ioc hm_min_x
  have hsum_le : derivWithin (fun s => m (x₀, s)) (Icc 0 T) t₀ + c (x₀, t₀) * m (x₀, t₀) ≤
      (lam + c (x₀, t₀)) * m (x₀, t₀) := by
    linarith
  have hlam_pos : 0 < lam + c (x₀, t₀) := by
    linarith [hlam_c (x₀, t₀) hxt₀_K]
  have hrhs_neg : (lam + c (x₀, t₀)) * m (x₀, t₀) < 0 :=
    mul_neg_of_pos_of_neg hlam_pos hm_neg
  dsimp only [c] at hsum_le
  linarith

/-! ### Public theorems -/

/-- **Conservation of mass for the transport equation on the torus** (GPV, Chapter 4, §4.1,
Proposition 4.1 for (4.1), printed p. 35): if `m` is a `C¹` spatially periodic solution on
`ℝ^d × [0, T]` (`0 < T`) of the transport equation `m_t + div_x (b m) = 0` with `C¹` spatially
periodic drift `b` and initial value `m(x, 0) = m₀(x)`, then for every `t ∈ [0, T]` the integral
of `m(·, t)` over `euclideanCell d` equals the integral of `m₀` over `euclideanCell d` (and in
particular equals `1` when `m₀` has unit mass). -/
theorem transport_mass_conservation {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x = 0)
    (hm₀ : ∀ x, m (x, 0) = m₀ x) :
    ∀ t ∈ Set.Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t)) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, m₀ x := by
  refine mass_conservation_of_zero_slice_integral hT hm hm₀ fun s hs => ?_
  have hpt : ∀ x, derivWithin (fun τ => m (x, τ)) (Icc 0 T) s =
      -∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * m (y, s)) x :=
    fun x => eq_neg_of_add_eq_zero_left (hpde x s hs)
  simp_rw [hpt, integral_neg, neg_eq_zero]
  have hflux_cd : ∀ i : Fin d, ContDiff ℝ 1 (fun y => b (y, s) i * m (y, s)) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_slice_x hb hs)).mul
      (contDiff_slice_x hm hs)
  have hflux_per : ∀ i : Fin d,
      AnalysisBase.Domains.IsPeriodic (fun y => b (y, s) i * m (y, s)) := by
    intro i k y
    have hb_eq : b (y + WithLp.toLp 2 (fun j => (k j : ℝ)), s) = b (y, s) := hb_per s hs k y
    have hm_eq : m (y + WithLp.toLp 2 (fun j => (k j : ℝ)), s) = m (y, s) := hm_per s hs k y
    dsimp only
    rw [hb_eq, hm_eq]
  exact PeriodicFlux.integral_sum_partialDeriv_eq_zero
    (F := fun i y => b (y, s) i * m (y, s)) hflux_cd hflux_per

/-- **Conservation of mass for the Fokker–Planck equation on the torus** (GPV, Chapter 4, §4.1,
Proposition 4.1 for (4.2), printed p. 35): if `m` is a `C^{2,1}` spatially periodic solution on
`ℝ^d × [0, T]` (`0 < T`) of the Fokker–Planck equation `m_t + div_x (b m) = Δ_x m` with `C¹`
spatially periodic drift `b` and initial value `m(x, 0) = m₀(x)`, then for every `t ∈ [0, T]` the
integral of `m(·, t)` over `euclideanCell d` equals the integral of `m₀` over `euclideanCell d`
(and in particular equals `1` when `m₀` has unit mass). -/
theorem fokker_planck_mass_conservation {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x)
    (hm₀ : ∀ x, m (x, 0) = m₀ x) :
    ∀ t ∈ Set.Icc 0 T,
      (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, t)) =
        ∫ x in AnalysisBase.Domains.euclideanCell d, m₀ x := by
  refine mass_conservation_of_zero_slice_integral hT hm hm₀ fun s hs => ?_
  have hpt : ∀ x, derivWithin (fun τ => m (x, τ)) (Icc 0 T) s =
      (∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) x) -
      (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * m (y, s)) x) :=
    fun x => eq_sub_of_add_eq (hpde x s hs)
  have hflux_cd : ∀ i : Fin d, ContDiff ℝ 1 (fun y => b (y, s) i * m (y, s)) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_slice_x hb hs)).mul
      (contDiff_slice_x hm hs)
  have hflux_per : ∀ i : Fin d,
      AnalysisBase.Domains.IsPeriodic (fun y => b (y, s) i * m (y, s)) := by
    intro i k y
    have hb_eq : b (y + WithLp.toLp 2 (fun j => (k j : ℝ)), s) = b (y, s) := hb_per s hs k y
    have hm_eq : m (y + WithLp.toLp 2 (fun j => (k j : ℝ)), s) = m (y, s) := hm_per s hs k y
    dsimp only
    rw [hb_eq, hm_eq]
  have hdm_cd : ∀ i : Fin d,
      ContDiff ℝ 1 (AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) := fun i =>
    ((hmx s hs).fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hdm_per : ∀ i : Fin d,
      AnalysisBase.Domains.IsPeriodic
        (AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) := fun i =>
    (hm_per s hs).partialDeriv i
  have hint_lap_i : ∀ i ∈ (univ : Finset (Fin d)),
      IntegrableOn
        (fun x => AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) x)
        (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      (((hdm_cd i).continuous_fderiv (by decide)).clm_apply continuous_const)
  have hint_flux_i : ∀ i ∈ (univ : Finset (Fin d)),
      IntegrableOn
        (fun x => AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * m (y, s)) x)
        (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      (((hflux_cd i).continuous_fderiv (by decide)).clm_apply continuous_const)
  have hint_lap : IntegrableOn
      (fun x => ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
        (AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) x)
      (AnalysisBase.Domains.euclideanCell d) :=
    integrable_finsetSum univ hint_lap_i
  have hint_flux : IntegrableOn
      (fun x => ∑ i : Fin d,
        AnalysisBase.Domains.partialDeriv i (fun y => b (y, s) i * m (y, s)) x)
      (AnalysisBase.Domains.euclideanCell d) :=
    integrable_finsetSum univ hint_flux_i
  simp_rw [hpt]
  rw [integral_sub hint_lap hint_flux,
    PeriodicFlux.integral_sum_partialDeriv_eq_zero
      (F := fun i => AnalysisBase.Domains.partialDeriv i (fun y => m (y, s))) hdm_cd hdm_per,
    PeriodicFlux.integral_sum_partialDeriv_eq_zero
      (F := fun i y => b (y, s) i * m (y, s)) hflux_cd hflux_per, sub_self]

/-- **Positivity preservation for the transport equation on the torus** (GPV, Chapter 4, §4.1,
Proposition 4.3 for (4.1), printed p. 36): if `m` is a `C¹` spatially periodic solution on
`ℝ^d × [0, T]` (`0 < T`) of the transport equation `m_t + div_x (b m) = 0` with `C¹` spatially
periodic drift `b` and nonnegative initial value `m(x, 0) = m₀(x) ≥ 0`, then `m(x, t) ≥ 0` for
every `x` and `t ∈ [0, T]`. -/
theorem transport_nonneg {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x = 0)
    (hm₀ : ∀ x, m (x, 0) = m₀ x)
    (hm₀_nonneg : ∀ x, 0 ≤ m₀ x) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ m (x, t) := by
  have _ := hb_per
  refine nonneg_of_evolution_ineq hT hm hm_per hb hm₀ hm₀_nonneg fun x₀ t₀ ht₀ hmin => ?_
  have ht₀_Icc : t₀ ∈ Icc 0 T := ⟨ht₀.1.le, ht₀.2⟩
  have hmx_diff : Differentiable ℝ (fun y => m (y, t₀)) :=
    (contDiff_slice_x hm ht₀_Icc).differentiable (by decide)
  have hdiv : (∑ i : Fin d,
      AnalysisBase.Domains.partialDeriv i (fun y => b (y, t₀) i * m (y, t₀)) x₀) =
      (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t₀) i) x₀) *
        m (x₀, t₀) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi_diff : Differentiable ℝ (fun y => b (y, t₀) i) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
        (contDiff_slice_x hb ht₀_Icc)).differentiable (by decide)
    rw [partialDeriv_mul_eq hbi_diff hmx_diff i x₀,
      partialDeriv_eq_zero_of_forall_le (g := fun y => m (y, t₀)) hmin i, mul_zero, add_zero]
  have hpde0 := hpde x₀ t₀ ht₀_Icc
  rw [hdiv] at hpde0
  linarith

/-- **Positivity preservation for the Fokker–Planck equation on the torus** (GPV, Chapter 4, §4.1,
Proposition 4.3 for (4.2), printed p. 36): if `m` is a `C^{2,1}` spatially periodic solution on
`ℝ^d × [0, T]` (`0 < T`) of the Fokker–Planck equation `m_t + div_x (b m) = Δ_x m` with `C¹`
spatially periodic drift `b` and nonnegative initial value `m(x, 0) = m₀(x) ≥ 0`, then
`m(x, t) ≥ 0` for every `x` and `t ∈ [0, T]`. -/
theorem fokker_planck_nonneg {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {m₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x)
    (hm₀ : ∀ x, m (x, 0) = m₀ x)
    (hm₀_nonneg : ∀ x, 0 ≤ m₀ x) :
    ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ m (x, t) := by
  have _ := hb_per
  refine nonneg_of_evolution_ineq hT hm hm_per hb hm₀ hm₀_nonneg fun x₀ t₀ ht₀ hmin => ?_
  have ht₀_Icc : t₀ ∈ Icc 0 T := ⟨ht₀.1.le, ht₀.2⟩
  have hmx_diff : Differentiable ℝ (fun y => m (y, t₀)) :=
    (contDiff_slice_x hm ht₀_Icc).differentiable (by decide)
  have hdiv : (∑ i : Fin d,
      AnalysisBase.Domains.partialDeriv i (fun y => b (y, t₀) i * m (y, t₀)) x₀) =
      (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t₀) i) x₀) *
        m (x₀, t₀) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi_diff : Differentiable ℝ (fun y => b (y, t₀) i) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
        (contDiff_slice_x hb ht₀_Icc)).differentiable (by decide)
    rw [partialDeriv_mul_eq hbi_diff hmx_diff i x₀,
      partialDeriv_eq_zero_of_forall_le (g := fun y => m (y, t₀)) hmin i, mul_zero, add_zero]
  have hlap : 0 ≤ ∑ i : Fin d,
      AnalysisBase.Domains.partialDeriv i
        (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t₀))) x₀ :=
    Finset.sum_nonneg fun i _ =>
      partialDeriv_partialDeriv_nonneg_of_forall_le (hmx t₀ ht₀_Icc) hmin i
  have hpde0 := hpde x₀ t₀ ht₀_Icc
  rw [hdiv] at hpde0
  linarith

end PDEBase.FokkerPlanck
