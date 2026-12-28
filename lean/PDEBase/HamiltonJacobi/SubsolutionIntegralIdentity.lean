/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Domains.BoxIntegrationByParts
import AnalysisBase.Domains.EuclideanCell

/-!
# Integral identity for Hamilton–Jacobi subsolutions on the torus

Following D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game
Systems* (2016), Section 3.4, Lemma 3.17 (printed p. 30; PDF p. 30), we prove the integral
inequality obtained by multiplying the parabolic Hamilton–Jacobi subsolution inequality (3.27)
`-u_t + (1 / γ) |Du|^γ + V(t, x) ≤ Δu` by `φ'(u)` and integrating over the unit torus `𝕋^d`.

**Mathematical finding (typo in GPV Lemma 3.17, p. 30):**
The printed display in Lemma 3.17 on p. 30 omits the factor `1 / γ` in front of `φ'(u) |Du|^γ`
from equation (3.27). For `γ > 1`, the printed inequality without `1 / γ` is false: we prove an
explicit counterexample (`gpv_lemma_3_17_printed_false`) with `d = 1`, `γ = 2`, `φ = id`, a
time-independent `u` and a continuous `V`, satisfying every hypothesis of the lemma. Restoring the
factor `1 / γ` from (3.27) yields the true inequality
(`subsolution_integral_identity`).

## Main declarations

* `PDEBase.HamiltonJacobi.periodic_cell_ibp_c1`: integration by parts on `euclideanCell d` for
  `C¹` periodic functions (extending `AnalysisBase.Domains.periodic_cell_integration_by_parts`
  from `C^∞` to `C¹`).
* `PDEBase.HamiltonJacobi.subsolution_integral_identity`: corrected GPV §3.4, Lemma 3.17 (p. 30),
  including `HasDerivAt` for `t ↦ ∫ x in euclideanCell d, φ (u (t, x))`.
* `PDEBase.HamiltonJacobi.gpv_lemma_3_17_printed_false`: counterexample showing that the printed
  form of Lemma 3.17 without `1 / γ` is false for `γ = 2`.
-/

open MeasureTheory Real Set Filter Topology Metric ContinuousLinearMap AnalysisBase.Domains
open scoped BigOperators ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Helper lemmas: periodic `C¹` integration by parts and gradient norm -/

private theorem piCell_ae_eq_Icc (n : ℕ) :
    (Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Ioc (0 : ℝ) 1)) =ᵐ[volume]
      Set.Icc (0 : Fin (n + 1) → ℝ) (fun _ => 1) := by
  have h1 : Set.Icc (0 : Fin (n + 1) → ℝ) (fun _ => 1) =
      Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [Set.mem_Icc, Pi.le_def]
  rw [h1]
  exact Measure.ae_eq_set_pi fun _ _ => Ioc_ae_eq_Icc

/-- Full-cell integration by parts for `C¹` integer-periodic functions on `ℝ^d`, proved from
`AnalysisBase.Domains.box_integration_by_parts`. -/
theorem periodic_cell_ibp_c1 {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfp : IsPeriodic f) (hgp : IsPeriodic g) (i : Fin d) :
    (∫ x in euclideanCell d, f x * partialDeriv i g x) =
      -(∫ x in euclideanCell d, partialDeriv i f x * g x) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm
    let F : (Fin (n + 1) → ℝ) → ℝ := f ∘ e
    let G : (Fin (n + 1) → ℝ) → ℝ := g ∘ e
    have hF : ContDiff ℝ 1 F := hf.comp e.contDiff
    have hG : ContDiff ℝ 1 G := hg.comp e.contDiff
    have hle : (0 : Fin (n + 1) → ℝ) ≤ (fun _ => 1) := fun _ => zero_le_one
    have hibp := box_integration_by_parts hle
      (fun x _ => hF.contDiffAt) (fun x _ => hG.contDiffAt) i
    have hper_bdry : ∀ x : Fin n → ℝ,
        F (i.insertNth 1 x) * G (i.insertNth 1 x) =
          F (i.insertNth 0 x) * G (i.insertNth 0 x) := by
      intro x
      let k : Fin (n + 1) → ℤ := Pi.single i 1
      have hshift : e (i.insertNth 1 x) =
          e (i.insertNth 0 x) + WithLp.toLp 2 (fun j => (k j : ℝ)) := by
        ext j
        rcases i.eq_self_or_eq_succAbove j with rfl | ⟨m, rfl⟩
        · simp [e, k]
        · simp [e, k, Fin.succAbove_ne]
      dsimp only [F, G, Function.comp_apply]
      rw [hshift, hfp k _, hgp k _]
    simp_rw [hper_bdry] at hibp
    simp only [Pi.zero_apply, sub_self, add_zero] at hibp
    have hdiffF : ∀ x : Fin (n + 1) → ℝ,
        fderiv ℝ F x (Pi.single i 1) = partialDeriv i f (e x) := fun x => by
      have h1 := ((hf.differentiable one_ne_zero (e x)).hasFDerivAt.comp x e.hasFDerivAt).fderiv
      have h2 := congrArg (fun A : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => A (Pi.single i 1)) h1
      simpa [F, partialDeriv, e, EuclideanSpace.single] using h2
    have hdiffG : ∀ x : Fin (n + 1) → ℝ,
        fderiv ℝ G x (Pi.single i 1) = partialDeriv i g (e x) := fun x => by
      have h1 := ((hg.differentiable one_ne_zero (e x)).hasFDerivAt.comp x e.hasFDerivAt).fderiv
      have h2 := congrArg (fun A : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => A (Pi.single i 1)) h1
      simpa [G, partialDeriv, e, EuclideanSpace.single] using h2
    have hpi_eq : piCell (n + 1) =
        Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Ioc (0 : ℝ) 1) := by
      ext x; simp [piCell]
    have hL : (∫ x in euclideanCell (n + 1), f x * partialDeriv i g x) =
        ∫ x in Icc (0 : Fin (n + 1) → ℝ) (fun _ => 1), F x * fderiv ℝ G x (Pi.single i 1) := by
      rw [← (toLp_cell_measurePreserving (n + 1)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
        (fun x => f x * partialDeriv i g x)]
      rw [hpi_eq, setIntegral_congr_set (piCell_ae_eq_Icc n)]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      simp only [F, Function.comp_apply, hdiffG x, e]
      rfl
    have hR : (∫ x in euclideanCell (n + 1), partialDeriv i f x * g x) =
        ∫ x in Icc (0 : Fin (n + 1) → ℝ) (fun _ => 1), G x * fderiv ℝ F x (Pi.single i 1) := by
      rw [← (toLp_cell_measurePreserving (n + 1)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
        (fun x => partialDeriv i f x * g x)]
      rw [hpi_eq, setIntegral_congr_set (piCell_ae_eq_Icc n)]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
      simp only [G, Function.comp_apply, hdiffF x, e]
      rw [mul_comm]
      rfl
    rw [hL, hR]
    exact hibp

private theorem norm_sq_clm_eq_sum_single {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i : Fin d, (L (EuclideanSpace.single i 1)) ^ 2 := by
  let w : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm L
  have hLw : ∀ v, L v = ⟪w, v⟫ := fun v => by
    have h := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).apply_symm_apply L
    have hv := congrArg (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ => A v) h
    rw [← hv]
    simp [w]
  have hnorm : ‖L‖ = ‖w‖ := by
    have h := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.norm_map L
    exact h.symm
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hLw (EuclideanSpace.single i 1), EuclideanSpace.inner_single_right]
  simp

private theorem hasDerivAt_integral_phi_u {d : ℕ} {T : ℝ}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s => ∫ x in euclideanCell d, φ (u (s, x)))
      (∫ x in euclideanCell d, deriv φ (u (t, x)) * deriv (fun s => u (s, x)) t) t := by
  let ε : ℝ := min t (T - t) / 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have h1 : 0 < t := ht.1
    have h2 : 0 < T - t := sub_pos.mpr ht.2
    positivity
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s x => φ (u (s, x))
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s x => deriv φ (u (s, x)) * deriv (fun r => u (r, x)) s
  have hF_diff : ∀ s x, HasDerivAt (fun r => F r x) (F' s x) s := by
    intro s x
    have hu_s : HasDerivAt (fun r => u (r, x)) (deriv (fun r => u (r, x)) s) s := by
      have hline : DifferentiableAt ℝ (fun r : ℝ => (r, x)) s :=
        differentiableAt_id.prodMk (differentiableAt_const x)
      exact ((hu.differentiable (by norm_num) (s, x)).comp s hline).hasDerivAt
    have hφ_s : HasDerivAt φ (deriv φ (u (s, x))) (u (s, x)) :=
      (hφ.differentiable (by norm_num) (u (s, x))).hasDerivAt
    exact hφ_s.comp s hu_s
  have hF'_cont : Continuous (Function.uncurry F') := by
    have hφ'_cont : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
    have hu_t_eq : ∀ p : ℝ × EuclideanSpace ℝ (Fin d),
        deriv (fun r => u (r, p.2)) p.1 = fderiv ℝ u p (1, 0) := fun p => by
      have hline : HasDerivAt (fun r : ℝ => (r, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((hu.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
    have hu_t_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        deriv (fun r => u (r, p.2)) p.1) := by
      simp_rw [hu_t_eq]
      exact (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hφ'_cont.comp hu.continuous).mul hu_t_cont
  let Kx : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
  have hKx_comp : IsCompact Kx :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous
  have hK_comp : IsCompact (closedBall t ε ×ˢ Kx) := (isCompact_closedBall t ε).prod hKx_comp
  obtain ⟨M, hM⟩ := hK_comp.bddAbove_image hF'_cont.norm.continuousOn
  have hcell_sub_Kx : euclideanCell d ⊆ Kx := fun x hx =>
    ⟨WithLp.ofLp x, fun i _ => ⟨(hx i).1.le, (hx i).2⟩, rfl⟩
  have hmeas_F : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (volume.restrict (euclideanCell d)) :=
    Eventually.of_forall fun s =>
      (hφ.continuous.comp
        (hu.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hint_F : Integrable (F t) (volume.restrict (euclideanCell d)) :=
    integrableOn_euclideanCell
      (hφ.continuous.comp (hu.continuous.comp (continuous_const.prodMk continuous_id)))
  have hmeas_F' : AEStronglyMeasurable (F' t) (volume.restrict (euclideanCell d)) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict (euclideanCell d)), ∀ s ∈ ball t ε, ‖F' s x‖ ≤ M := by
    have hcell_meas : MeasurableSet (euclideanCell d) :=
      (MeasurableSet.univ_pi' fun _ : Fin d =>
        (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).preimage
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    filter_upwards [ae_restrict_mem hcell_meas] with x hx s hs
    exact hM ⟨(s, x), ⟨ball_subset_closedBall hs, hcell_sub_Kx hx⟩, rfl⟩
  have hbound_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) => M)
      (volume.restrict (euclideanCell d)) :=
    integrableOn_euclideanCell continuous_const
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t hε_pos)
    hmeas_F hint_F hmeas_F' hbound hbound_int
    (Eventually.of_forall fun x s _ => hF_diff s x)).2

/-! ### Main theorem: GPV §3.4, Lemma 3.17 (p. 30), corrected with `1 / γ` -/

/-- **Integral identity for Hamilton–Jacobi subsolutions on the torus** (Gomes, Pimentel, and
Voskanyan, *Regularity Theory for Mean-Field Game Systems*, §3.4, Lemma 3.17, printed p. 30,
with the missing factor `1 / γ` from equation (3.27) restored).

Let `φ ∈ C²(ℝ)` be increasing (`Monotone φ`), `γ > 0`, and let `u ∈ C²(ℝ × ℝ^d)` be spatially
integer-periodic and nonnegative on `[0, T] × ℝ^d`, satisfying the subsolution inequality (3.27)
`-u_t + (1 / γ) |Du|^γ + V(t, x) ≤ Δu` on `(0, T) × ℝ^d`, where `V` is continuous on
`[0, T] × ℝ^d`. Then for every `t ∈ (0, T)`, the function `s ↦ ∫_{𝕋^d} φ(u(s, x)) dx` is
differentiable at `t` with derivative `∫_{𝕋^d} φ'(u(t, x)) u_t(t, x) dx`, and
`-d/dt ∫_{𝕋^d} φ(u) dx + ∫_{𝕋^d} [(1 / γ) φ'(u) |Du|^γ + φ''(u) |Du|^2] dx
  ≤ ∫_{𝕋^d} |V| φ'(u) dx`. -/
theorem subsolution_integral_identity
    {d : ℕ} {T γ : ℝ} (hT : 0 < T) (hγ : 0 < γ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_mono : Monotone φ)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_per : ∀ t ∈ Set.Icc 0 T, IsPeriodic (fun x => u (t, x)))
    (hu_nonneg : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u (t, x))
    {V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_cont : ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ))
    (hsub : ∀ t ∈ Set.Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => u (s, x)) t +
          (1 / γ) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ + V (t, x) ≤
        ∑ i : Fin d, partialDeriv i (partialDeriv i (fun y => u (t, y))) x)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s => ∫ x in euclideanCell d, φ (u (s, x)))
      (∫ x in euclideanCell d, deriv φ (u (t, x)) * deriv (fun s => u (s, x)) t) t ∧
    -deriv (fun s => ∫ x in euclideanCell d, φ (u (s, x))) t +
        ∫ x in euclideanCell d,
          ((1 / γ) * deriv φ (u (t, x)) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ +
            deriv (deriv φ) (u (t, x)) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ 2) ≤
      ∫ x in euclideanCell d, |V (t, x)| * deriv φ (u (t, x)) := by
  have _ := hT
  have _ := hu_nonneg
  have hderiv := hasDerivAt_integral_phi_u hφ hu ht
  refine ⟨hderiv, ?_⟩
  rw [hderiv.deriv]
  have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  let ut : EuclideanSpace ℝ (Fin d) → ℝ := fun x => u (t, x)
  have hut_c2 : ContDiff ℝ 2 ut := hu.comp (contDiff_const.prodMk contDiff_id)
  have hut_c1 : ContDiff ℝ 1 ut := hut_c2.of_le (by norm_num)
  have hut_per : IsPeriodic ut := hu_per t ht_Icc
  have hφ'_c1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hφ |>.2.2
  have hφ'_nonneg : ∀ r : ℝ, 0 ≤ deriv φ r := fun r => hφ_mono.deriv_nonneg
  have hφ'u_c1 : ContDiff ℝ 1 (fun x => deriv φ (ut x)) := hφ'_c1.comp hut_c1
  have hφ'u_per : IsPeriodic (fun x => deriv φ (ut x)) := fun k x => by
    dsimp only
    rw [hut_per k x]
  have h_ibp_i : ∀ i : Fin d,
      (∫ x in euclideanCell d, deriv φ (ut x) * partialDeriv i (partialDeriv i ut) x) =
        -(∫ x in euclideanCell d,
          deriv (deriv φ) (ut x) * (partialDeriv i ut x) ^ 2) := by
    intro i
    have hdu_c1 : ContDiff ℝ 1 (partialDeriv i ut) := by
      unfold partialDeriv
      exact (hut_c2.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hdu_per : IsPeriodic (partialDeriv i ut) := hut_per.partialDeriv i
    rw [periodic_cell_ibp_c1 hφ'u_c1 hdu_c1 hφ'u_per hdu_per i]
    congr 1
    refine setIntegral_congr_fun
      ((MeasurableSet.univ_pi' fun _ : Fin d =>
        (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).preimage
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)
      fun x _ => ?_
    have hchain : partialDeriv i (fun y => deriv φ (ut y)) x =
        deriv (deriv φ) (ut x) * partialDeriv i ut x := by
      unfold partialDeriv
      have hd1 : HasDerivAt (deriv φ) (deriv (deriv φ) (ut x)) (ut x) :=
        (hφ'_c1.differentiable one_ne_zero (ut x)).hasDerivAt
      have hd2 : HasFDerivAt ut (fderiv ℝ ut x) x :=
        (hut_c1.differentiable one_ne_zero x).hasFDerivAt
      change fderiv ℝ (deriv φ ∘ ut) x (EuclideanSpace.single i 1) = _
      rw [(hd1.comp_hasFDerivAt x hd2).fderiv]
      simp [smul_eq_mul]
    rw [hchain]
    ring
  have h_lap_ibp :
      (∫ x in euclideanCell d,
        deriv φ (ut x) * ∑ i : Fin d, partialDeriv i (partialDeriv i ut) x) =
      -(∫ x in euclideanCell d, deriv (deriv φ) (ut x) * ‖fderiv ℝ ut x‖ ^ 2) := by
    have hmul_sum : ∀ x,
        deriv φ (ut x) * ∑ i : Fin d, partialDeriv i (partialDeriv i ut) x =
          ∑ i : Fin d, deriv φ (ut x) * partialDeriv i (partialDeriv i ut) x :=
      fun x => Finset.mul_sum _ _ _
    simp_rw [hmul_sum]
    have hint_i : ∀ i : Fin d,
        IntegrableOn (fun x => deriv φ (ut x) * partialDeriv i (partialDeriv i ut) x)
          (euclideanCell d) := fun i => by
      have hdu_c1 : ContDiff ℝ 1 (partialDeriv i ut) :=
        (hut_c2.fderiv_right (by norm_num)).clm_apply contDiff_const
      exact integrableOn_euclideanCell
        (hφ'u_c1.continuous.mul ((hdu_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const))
    rw [integral_finsetSum _ fun i _ => hint_i i]
    simp_rw [h_ibp_i]
    rw [Finset.sum_neg_distrib]
    congr 1
    have hint_sq_i : ∀ i : Fin d,
        IntegrableOn (fun x => deriv (deriv φ) (ut x) * (partialDeriv i ut x) ^ 2)
          (euclideanCell d) := fun i => by
      have hφ''_cont : Continuous (deriv (deriv φ)) := hφ'_c1.continuous_deriv le_rfl
      have hdu_cont : Continuous (partialDeriv i ut) :=
        (hut_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact integrableOn_euclideanCell ((hφ''_cont.comp hut_c1.continuous).mul (hdu_cont.pow 2))
    rw [← integral_finsetSum _ fun i _ => hint_sq_i i]
    refine setIntegral_congr_fun
      ((MeasurableSet.univ_pi' fun _ : Fin d =>
        (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))).preimage
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable)
      fun x _ => ?_
    unfold partialDeriv
    rw [← Finset.mul_sum, ← norm_sq_clm_eq_sum_single (fderiv ℝ ut x)]
  -- Pointwise inequality multiplied by φ'(u) ≥ 0
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      -(deriv φ (ut x) * deriv (fun s => u (s, x)) t) +
          (1 / γ) * deriv φ (ut x) * ‖fderiv ℝ ut x‖ ^ γ +
          V (t, x) * deriv φ (ut x) ≤
        deriv φ (ut x) * ∑ i : Fin d, partialDeriv i (partialDeriv i ut) x := by
    intro x
    have h1 := mul_le_mul_of_nonneg_left (hsub t ht x) (hφ'_nonneg (ut x))
    dsimp only [ut]
    linarith
  have hpt_abs : ∀ x : EuclideanSpace ℝ (Fin d),
      -(deriv φ (ut x) * deriv (fun s => u (s, x)) t) +
          (1 / γ) * deriv φ (ut x) * ‖fderiv ℝ ut x‖ ^ γ ≤
        deriv φ (ut x) * ∑ i : Fin d, partialDeriv i (partialDeriv i ut) x +
          |V (t, x)| * deriv φ (ut x) := by
    intro x
    have hneg : -V (t, x) ≤ |V (t, x)| := neg_le_abs (V (t, x))
    have hmul := mul_le_mul_of_nonneg_right hneg (hφ'_nonneg (ut x))
    linarith [hpt x]
  -- Integrability of each term on euclideanCell d
  have hu_t_cont :
      Continuous (fun x : EuclideanSpace ℝ (Fin d) => deriv (fun s => u (s, x)) t) := by
    have heq : ∀ x : EuclideanSpace ℝ (Fin d),
        deriv (fun s => u (s, x)) t = fderiv ℝ u (t, x) (1, 0) := fun x => by
      have hline : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact ((hu.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt t hline).deriv
    simp_rw [heq]
    exact ((hu.continuous_fderiv (by norm_num)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hint_ut : IntegrableOn (fun x => deriv φ (ut x) * deriv (fun s => u (s, x)) t)
      (euclideanCell d) :=
    integrableOn_euclideanCell (hφ'u_c1.continuous.mul hu_t_cont)
  have hint_grad_γ : IntegrableOn (fun x => (1 / γ) * deriv φ (ut x) * ‖fderiv ℝ ut x‖ ^ γ)
      (euclideanCell d) := by
    have hcont : Continuous (fun x => (1 / γ) * deriv φ (ut x) * ‖fderiv ℝ ut x‖ ^ γ) :=
      (continuous_const.mul hφ'u_c1.continuous).mul
        ((hut_c1.continuous_fderiv one_ne_zero).norm.rpow_const fun _ => Or.inr hγ.le)
    exact integrableOn_euclideanCell hcont
  have hint_grad_sq : IntegrableOn (fun x => deriv (deriv φ) (ut x) * ‖fderiv ℝ ut x‖ ^ 2)
      (euclideanCell d) := by
    have hφ''_cont : Continuous (deriv (deriv φ)) := hφ'_c1.continuous_deriv le_rfl
    exact integrableOn_euclideanCell
      ((hφ''_cont.comp hut_c1.continuous).mul ((hut_c1.continuous_fderiv one_ne_zero).norm.pow 2))
  have hint_lap : IntegrableOn
      (fun x => deriv φ (ut x) * ∑ i : Fin d, partialDeriv i (partialDeriv i ut) x)
      (euclideanCell d) := by
    have hmul_sum : (fun x => deriv φ (ut x) * ∑ i : Fin d, partialDeriv i (partialDeriv i ut) x) =
        fun x => ∑ i : Fin d, deriv φ (ut x) * partialDeriv i (partialDeriv i ut) x :=
      funext fun x => Finset.mul_sum _ _ _
    rw [hmul_sum]
    refine integrable_finsetSum _ fun i _ => ?_
    have hdu_c1 : ContDiff ℝ 1 (partialDeriv i ut) :=
      (hut_c2.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact integrableOn_euclideanCell
      (hφ'u_c1.continuous.mul ((hdu_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hVt_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => V (t, x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hmem : Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∈ 𝓝 (t, x) :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
        (Set.prod_mono Set.Ioo_subset_Icc_self Subset.rfl)
    exact ((hV_cont (t, x) ⟨ht_Icc, trivial⟩).continuousAt hmem).comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hint_V : IntegrableOn (fun x => |V (t, x)| * deriv φ (ut x)) (euclideanCell d) :=
    integrableOn_euclideanCell (hVt_cont.abs.mul hφ'u_c1.continuous)
  have hint_ut_neg : IntegrableOn (fun x => -(deriv φ (ut x) * deriv (fun s => u (s, x)) t))
      (euclideanCell d) := hint_ut.neg
  have hint_ineq := integral_mono (hint_ut_neg.add hint_grad_γ) (hint_lap.add hint_V) hpt_abs
  dsimp only [Pi.add_apply] at hint_ineq
  rw [integral_add hint_ut_neg hint_grad_γ, integral_neg,
    integral_add hint_lap hint_V, h_lap_ibp] at hint_ineq
  rw [integral_add hint_grad_γ hint_grad_sq]
  linarith

/-! ### Counterexample to the printed form of GPV Lemma 3.17 without `1 / γ` -/

/-- On the unit cell of `ℝ¹`, `∫ cos² (2π x) dx = 1 / 2`. -/
private theorem integral_cos_sq_two_pi_cell :
    (∫ x in euclideanCell 1, Real.cos (2 * π * x 0) ^ 2) = 1 / 2 := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x 0) := proj0.continuous
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => Real.sin (4 * π * x 0)
  have hg_smooth : ContDiff ℝ ∞ g :=
    Real.contDiff_sin.comp (contDiff_const.mul proj0.contDiff)
  have hg_per : IsPeriodic g := by
    intro k x
    have harg : 4 * π * (x + WithLp.toLp 2 (fun i => (k i : ℝ))) 0 =
        4 * π * x 0 + ((2 * k 0 : ℤ) : ℝ) * (2 * π) := by
      simp only [PiLp.add_apply]
      push_cast
      ring
    dsimp only [g]
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hpd : ∀ x, partialDeriv 0 g x = 4 * π * Real.cos (4 * π * x 0) := by
    intro x
    unfold partialDeriv
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => y 0) proj0 x :=
      proj0.hasFDerivAt
    have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => 4 * π * y 0)
        ((4 * π) • proj0) x := hproj.const_mul (4 * π)
    rw [harg.sin.fderiv]
    simp [proj0]
    ring
  have hzero : (∫ x in euclideanCell 1, Real.cos (4 * π * x 0)) = 0 := by
    have h := integral_partialDeriv_eq_zero hg_smooth hg_per 0
    simp_rw [hpd] at h
    rw [integral_const_mul] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (by positivity)
    · exact h'
  have hsq : (fun x : EuclideanSpace ℝ (Fin 1) => Real.cos (2 * π * x 0) ^ 2) =
      fun x => 1 / 2 + Real.cos (4 * π * x 0) / 2 := by
    ext x
    rw [Real.cos_sq]
    congr 3
    ring
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) => Real.cos (4 * π * x 0) / 2)
      (euclideanCell 1) := integrableOn_euclideanCell (by fun_prop)
  rw [hsq, integral_add (integrableOn_const (by
      rw [volume_euclideanCell]; exact ENNReal.one_ne_top)) hint,
    setIntegral_const, integral_div, hzero, measureReal_def, volume_euclideanCell]
  simp

/-- **Counterexample to the printed display of GPV §3.4, Lemma 3.17 (p. 30):**
the display without the factor `1 / γ` is false, already in dimension `d = 1`. The negated
statement has every hypothesis of the lemma (and of `subsolution_integral_identity`, with the
book's `γ > 1`): `φ ∈ C²` nondecreasing, `u ∈ C²` periodic and nonnegative on `[0, T] × ℝ`,
`V` continuous, and the subsolution inequality (3.27) on `(0, T) × ℝ`. The witness is `T = 1`,
`γ = 2`, `φ = id`, `u(t, x) = 6 + 5 sin(2πx)` and
`V(t, x) = -20π² sin(2πx) - 50π² cos²(2πx)`, for which (3.27) holds with equality at every time;
at `t = 1 / 2` the printed left side is `∫ |Du|² = 50π²` and the right side is
`∫ |V| ≤ 45π²`. -/
theorem gpv_lemma_3_17_printed_false :
    ¬ ∀ (T γ : ℝ) (φ : ℝ → ℝ) (u V : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ),
      0 < T → 1 < γ → ContDiff ℝ 2 φ → Monotone φ → ContDiff ℝ 2 u →
      (∀ t ∈ Set.Icc 0 T, IsPeriodic (fun x => u (t, x))) →
      (∀ t ∈ Set.Icc 0 T, ∀ x, 0 ≤ u (t, x)) →
      ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ t ∈ Set.Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin 1),
        -deriv (fun s => u (s, x)) t +
            (1 / γ) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ + V (t, x) ≤
          ∑ i : Fin 1, partialDeriv i (partialDeriv i (fun y => u (t, y))) x) →
      ∀ t ∈ Set.Ioo 0 T,
        -deriv (fun s => ∫ x in euclideanCell 1, φ (u (s, x))) t +
            ∫ x in euclideanCell 1,
              (deriv φ (u (t, x)) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ γ +
                deriv (deriv φ) (u (t, x)) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ 2) ≤
          ∫ x in euclideanCell 1, |V (t, x)| * deriv φ (u (t, x)) := by
  intro hprinted
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x 0) := proj0.continuous
  let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => 6 + 5 * Real.sin (2 * π * x 0)
  let V₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x =>
    -(20 * π ^ 2 * Real.sin (2 * π * x 0)) - 50 * π ^ 2 * Real.cos (2 * π * x 0) ^ 2
  let u : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p => u₀ p.2
  let V : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p => V₀ p.2
  have hu₀_c2 : ContDiff ℝ 2 u₀ :=
    contDiff_const.add (contDiff_const.mul
      ((Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul proj0.contDiff)))
  have hu_c2 : ContDiff ℝ 2 u := hu₀_c2.comp contDiff_snd
  have hu₀_per : IsPeriodic u₀ := by
    intro k x
    have harg : 2 * π * (x + WithLp.toLp 2 (fun i => (k i : ℝ))) 0 =
        2 * π * x 0 + (k 0 : ℤ) * (2 * π) := by
      simp only [PiLp.add_apply]
      ring
    dsimp only [u₀]
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hu₀_nonneg : ∀ x, 0 ≤ u₀ x := fun x => by
    have := Real.neg_one_le_sin (2 * π * x 0)
    dsimp only [u₀]
    linarith
  have hV₀_cont : Continuous V₀ := by fun_prop
  have hdu0 : ∀ x : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ u₀ x = (10 * π * Real.cos (2 * π * x 0)) • proj0 := by
    intro x
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => y 0) proj0 x :=
      proj0.hasFDerivAt
    have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => 2 * π * y 0)
        ((2 * π) • proj0) x := hproj.const_mul (2 * π)
    have hadd : HasFDerivAt u₀
        ((5 : ℝ) • (Real.cos (2 * π * x 0) • ((2 * π) • proj0))) x :=
      ((hasFDerivAt_const (6 : ℝ) x).add (harg.sin.const_mul 5)).congr_fderiv (by simp)
    rw [hadd.fderiv, smul_smul, smul_smul]
    congr 1
    ring
  have hpd1 : ∀ x : EuclideanSpace ℝ (Fin 1),
      partialDeriv 0 u₀ x = 10 * π * Real.cos (2 * π * x 0) := by
    intro x
    unfold partialDeriv
    rw [hdu0 x]
    simp [proj0]
  have hpd2 : ∀ x : EuclideanSpace ℝ (Fin 1),
      partialDeriv 0 (partialDeriv 0 u₀) x = -20 * π ^ 2 * Real.sin (2 * π * x 0) := by
    intro x
    have heq : partialDeriv 0 u₀ = fun y => 10 * π * Real.cos (2 * π * y 0) := funext hpd1
    rw [heq]
    unfold partialDeriv
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => y 0) proj0 x :=
      proj0.hasFDerivAt
    have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => 2 * π * y 0)
        ((2 * π) • proj0) x := hproj.const_mul (2 * π)
    rw [(harg.cos.const_mul (10 * π)).fderiv]
    simp [proj0]
    ring
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖fderiv ℝ u₀ x‖ ^ (2 : ℝ) = 100 * π ^ 2 * Real.cos (2 * π * x 0) ^ 2 := by
    intro x
    rw [Real.rpow_two, norm_sq_clm_eq_sum_single (fderiv ℝ u₀ x), Fin.sum_univ_one]
    change (partialDeriv 0 u₀ x) ^ 2 = _
    rw [hpd1 x]
    ring
  have hsub : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 1),
      -deriv (fun s => u (s, x)) t +
          (1 / (2 : ℝ)) * ‖fderiv ℝ (fun y => u (t, y)) x‖ ^ (2 : ℝ) + V (t, x) ≤
        ∑ i : Fin 1, partialDeriv i (partialDeriv i (fun y => u (t, y))) x := by
    intro t _ x
    have h0 : deriv (fun s => u (s, x)) t = 0 := deriv_const t (u₀ x)
    change -deriv (fun s => u (s, x)) t + (1 / (2 : ℝ)) * ‖fderiv ℝ u₀ x‖ ^ (2 : ℝ) + V₀ x ≤
      ∑ i : Fin 1, partialDeriv i (partialDeriv i u₀) x
    rw [h0, hnorm x, Fin.sum_univ_one, hpd2 x]
    dsimp only [V₀]
    apply le_of_eq
    ring
  have hineq := hprinted 1 2 id u V one_pos one_lt_two contDiff_id monotone_id hu_c2
    (fun _ _ => hu₀_per) (fun _ _ x => hu₀_nonneg x)
    (hV₀_cont.comp continuous_snd).continuousOn hsub (1 / 2) ⟨by norm_num, by norm_num⟩
  change -deriv (fun _ : ℝ => ∫ x in euclideanCell 1, id (u₀ x)) (1 / 2) +
      ∫ x in euclideanCell 1,
        (deriv id (u₀ x) * ‖fderiv ℝ u₀ x‖ ^ (2 : ℝ) +
          deriv (deriv id) (u₀ x) * ‖fderiv ℝ u₀ x‖ ^ 2) ≤
      ∫ x in euclideanCell 1, |V₀ x| * deriv id (u₀ x) at hineq
  simp only [deriv_const, deriv_id', neg_zero, zero_add, zero_mul, add_zero,
    one_mul, mul_one] at hineq
  simp_rw [hnorm] at hineq
  rw [integral_const_mul, integral_cos_sq_two_pi_cell] at hineq
  have hV_bd : ∀ x : EuclideanSpace ℝ (Fin 1),
      |V₀ x| ≤ 20 * π ^ 2 + 50 * π ^ 2 * Real.cos (2 * π * x 0) ^ 2 := by
    intro x
    have hs1 := Real.neg_one_le_sin (2 * π * x 0)
    have hs2 := Real.sin_le_one (2 * π * x 0)
    have hA : 0 ≤ 20 * π ^ 2 := by positivity
    have hB : 0 ≤ 50 * π ^ 2 * Real.cos (2 * π * x 0) ^ 2 := by positivity
    dsimp only [V₀]
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hA (by linarith : (0 : ℝ) ≤ 1 - Real.sin (2 * π * x 0))]
    · nlinarith [mul_nonneg hA (by linarith : (0 : ℝ) ≤ 1 + Real.sin (2 * π * x 0))]
  have hcos_int : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin 1) => 50 * π ^ 2 * Real.cos (2 * π * x 0) ^ 2)
      (euclideanCell 1) := integrableOn_euclideanCell (by fun_prop)
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 1) => 20 * π ^ 2)
      (euclideanCell 1) :=
    integrableOn_const (by rw [volume_euclideanCell]; exact ENNReal.one_ne_top)
  have hupper : (∫ x in euclideanCell 1, |V₀ x|) ≤ 20 * π ^ 2 + 50 * π ^ 2 * (1 / 2) := by
    calc (∫ x in euclideanCell 1, |V₀ x|)
        ≤ ∫ x in euclideanCell 1, (20 * π ^ 2 + 50 * π ^ 2 * Real.cos (2 * π * x 0) ^ 2) :=
          integral_mono (integrableOn_euclideanCell hV₀_cont.abs)
            (integrableOn_euclideanCell (by fun_prop)) hV_bd
      _ = 20 * π ^ 2 + 50 * π ^ 2 * (1 / 2) := by
          rw [integral_add hconst_int hcos_int, setIntegral_const, integral_const_mul,
            integral_cos_sq_two_pi_cell, measureReal_def, volume_euclideanCell]
          simp
  have hpi : 0 < π ^ 2 := by positivity
  linarith

end PDEBase.HamiltonJacobi
