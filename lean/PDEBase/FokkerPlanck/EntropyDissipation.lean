/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusModel
import AnalysisBase.Domains.BoxIntegrationByParts

/-!
# Classical Entropy Dissipation and Logarithmic Gradient Estimates for Fokker–Planck

This module proves the classical entropy dissipation identities and logarithmic gradient estimates
(Propositions 4.4 and 4.5 and Corollary 4.6) from Gomes, Pimentel, and Voskanyan, *Regularity
Theory for Mean-Field Game Systems* (Springer, 2016, Chapter 4, §4.2, printed pp. 36–37), for
positive classical spatially periodic solutions of the Fokker–Planck equation
`m_t + div_x (b m) = Δ_x m` on the torus model `AnalysisBase.Domains` over `[0, T]` (`0 < T`):

* `fokker_planck_entropy_dissipation`: general entropy dissipation identities (4.5) and (4.6) for
  `φ ∈ C²((0, ∞))` along positive `C^{2,1}` periodic solutions of the Fokker–Planck equation,
  together with `C¹` regularity on `[0, T]` of `t ↦ ∫_{euclideanCell d} φ(m(x, t)) dx`.
* `fokker_planck_log_entropy_dissipation`: specializations of Proposition 4.4 to `φ(z) = 1 / z`,
  `φ(z) = log z`, and `φ(z) = z log z`, yielding the differential inequalities (4.7), (4.8), and
  (4.9) with universal positive constants `C, c > 0`.
* `fokker_planck_grad_log_l2_bound`: integrated `L²` estimate (4.10) on `D log m` in terms of the
  `L²` norm of `b` and a lower bound `m₀ > γ > 0` for unit-mass initial data.

Following the packet specification, no `structure` for classical solutions and no new public
definitions are introduced; all PDEs and regularity assumptions are stated explicitly in terms of
`AnalysisBase.Domains.IsPeriodic`, `AnalysisBase.Domains.partialDeriv`,
`AnalysisBase.Domains.euclideanCell`, `gradient`, `deriv`, and `derivWithin`.
-/

open MeasureTheory Set Filter Finset
open scoped ContDiff Topology

namespace PDEBase.FokkerPlanck

/-! ### Private slice regularity and cell-calculus helpers -/

private theorem integral_const_euclideanCell (d : ℕ) (c : ℝ) :
    (∫ _ in AnalysisBase.Domains.euclideanCell d, c) = c := by
  have h := AnalysisBase.Domains.integral_lift d (fun _ : UnitAddTorus (Fin d) => c)
  simpa [AnalysisBase.Domains.torusMeasure] using h.symm

private theorem volume_real_euclideanCell (d : ℕ) :
    volume.real (AnalysisBase.Domains.euclideanCell d) = 1 := by
  have h := integral_const_euclideanCell d 1
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  exact h

private theorem integral_cell_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, (f x + g x)) =
      (∫ x in AnalysisBase.Domains.euclideanCell d, f x) +
        ∫ x in AnalysisBase.Domains.euclideanCell d, g x :=
  integral_add (AnalysisBase.Domains.integrableOn_euclideanCell hf)
    (AnalysisBase.Domains.integrableOn_euclideanCell hg)

private theorem integral_cell_sub {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, (f x - g x)) =
      (∫ x in AnalysisBase.Domains.euclideanCell d, f x) -
        ∫ x in AnalysisBase.Domains.euclideanCell d, g x :=
  integral_sub (AnalysisBase.Domains.integrableOn_euclideanCell hf)
    (AnalysisBase.Domains.integrableOn_euclideanCell hg)

private theorem integral_cell_mono {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x ≤ g x) :
    (∫ x in AnalysisBase.Domains.euclideanCell d, f x) ≤
      ∫ x in AnalysisBase.Domains.euclideanCell d, g x :=
  integral_mono (AnalysisBase.Domains.integrableOn_euclideanCell hf)
    (AnalysisBase.Domains.integrableOn_euclideanCell hg) h

private theorem isCompact_closedCell (d : ℕ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} =
      e '' Set.pi Set.univ (fun _ : Fin d => Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i trivial
  rw [heq]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image e.continuous

private theorem contDiff_slice_x {d : ℕ} {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin d) × ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Set.univ ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ 1 (fun x => f (x, t)) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ => ⟨trivial, ht⟩

private theorem hasDerivWithinAt_slice_t_eq {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.univ ×ˢ Icc 0 T))
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => f (x, s))
      (fderivWithin ℝ f (Set.univ ×ˢ Icc 0 T) (x, t) (0, 1)) (Icc 0 T) t := by
  have hdiff : HasFDerivWithinAt f (fderivWithin ℝ f (Set.univ ×ˢ Icc 0 T) (x, t))
      (Set.univ ×ˢ Icc 0 T) (x, t) :=
    (hf.differentiableOn (by decide) (x, t) ⟨trivial, ht⟩).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun s : ℝ => (x, s)) (0, 1) (Icc 0 T) t :=
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have _ := hT
  exact hdiff.comp_hasDerivWithinAt t hpath fun _ hs => ⟨trivial, hs⟩

private theorem hasDerivWithinAt_slice_t {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.univ ×ˢ Icc 0 T))
    (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => f (x, s))
      (derivWithin (fun s => f (x, s)) (Icc 0 T) t) (Icc 0 T) t := by
  have hw := hasDerivWithinAt_slice_t_eq hT hf x ht
  rw [hw.derivWithin (uniqueDiffOn_Icc hT t ht)]
  exact hw

private theorem continuousOn_derivWithin_slice_t {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.univ ×ˢ Icc 0 T)) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      derivWithin (fun s => f (p.1, s)) (Icc 0 T) p.2) (Set.univ ×ˢ Icc 0 T) := by
  have hQ : UniqueDiffOn ℝ (Set.univ ×ˢ Icc 0 T) :=
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).prod (uniqueDiffOn_Icc hT)
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      fderivWithin ℝ f (Set.univ ×ˢ Icc 0 T) p (0, 1)) (Set.univ ×ˢ Icc 0 T) :=
    (hf.continuousOn_fderivWithin hQ le_rfl).clm_apply continuousOn_const
  refine hcont.congr fun p hp => ?_
  exact (hasDerivWithinAt_slice_t_eq hT hf p.1 hp.2).derivWithin (uniqueDiffOn_Icc hT p.2 hp.2)

private theorem continuousOn_partialDeriv_slice_x {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.univ ×ˢ Icc 0 T))
    (i : Fin d) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      AnalysisBase.Domains.partialDeriv i (fun y => f (y, p.2)) p.1) (Set.univ ×ˢ Icc 0 T) := by
  have hQ : UniqueDiffOn ℝ (Set.univ ×ˢ Icc 0 T) :=
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).prod (uniqueDiffOn_Icc hT)
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      fderivWithin ℝ f (Set.univ ×ˢ Icc 0 T) p (EuclideanSpace.single i 1, 0))
      (Set.univ ×ˢ Icc 0 T) :=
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

/-- A `C¹` periodic function on `EuclideanSpace ℝ (Fin d)` has zero integral of each spatial
partial derivative over `euclideanCell d`. -/
private theorem integral_partialDeriv_eq_zero_of_contDiff_one {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hfp : AnalysisBase.Domains.IsPeriodic f) (i : Fin d) :
    (∫ x in AnalysisBase.Domains.euclideanCell d,
      AnalysisBase.Domains.partialDeriv i f x) = 0 := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm
    have hdiff (x : Fin (n + 1) → ℝ) :
        fderiv ℝ (f ∘ e) x (Pi.single i 1) =
          AnalysisBase.Domains.partialDeriv i f (e x) :=
      congrArg (fun A : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => A (Pi.single i 1))
        (((hf.differentiable (by decide) (e x)).hasFDerivAt.comp x e.hasFDerivAt).fderiv)
    rw [← (AnalysisBase.Domains.toLp_cell_measurePreserving (n + 1)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
      (AnalysisBase.Domains.partialDeriv i f)]
    change (∫ x in AnalysisBase.Domains.piCell (n + 1),
      AnalysisBase.Domains.partialDeriv i f (e x)) = 0
    simp_rw [← hdiff]
    have hae : AnalysisBase.Domains.piCell (n + 1) =ᵐ[volume]
        Icc (0 : Fin (n + 1) → ℝ) 1 := by
      have hpi : AnalysisBase.Domains.piCell (n + 1) =
          Set.pi Set.univ (fun j : Fin (n + 1) =>
            Ioc ((0 : Fin (n + 1) → ℝ) j) ((1 : Fin (n + 1) → ℝ) j)) := by
        ext x; simp [AnalysisBase.Domains.piCell]
      rw [hpi, MeasureTheory.volume_pi]
      exact MeasureTheory.Measure.univ_pi_Ioc_ae_eq_Icc
    rw [MeasureTheory.setIntegral_congr_set hae]
    let L : ℝ →L[ℝ] (Fin (n + 1) → ℝ) := ContinuousLinearMap.single ℝ (fun _ => ℝ) i
    let F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => L (f (e x))
    have hF_cd : ContDiff ℝ 1 F := L.contDiff.comp (hf.comp e.contDiff)
    have hle : (0 : Fin (n + 1) → ℝ) ≤ 1 := fun _ => zero_le_one
    have hgg := AnalysisBase.Domains.box_gauss_green hle (F := F) fun x _ => hF_cd.contDiffAt
    have hlhs : ∀ x : Fin (n + 1) → ℝ,
        (∑ j : Fin (n + 1), fderiv ℝ F x (Pi.single j 1) j) =
          fderiv ℝ (f ∘ e) x (Pi.single i 1) := by
      intro x
      have hdw : DifferentiableAt ℝ (f ∘ e) x := (hf.comp e.contDiff).differentiable (by decide) x
      have hfF : fderiv ℝ F x = L.comp (fderiv ℝ (f ∘ e) x) :=
        (L.hasFDerivAt.comp x hdw.hasFDerivAt).fderiv
      rw [hfF, Finset.sum_eq_single i]
      · simp [L]
      · intro j _ hj; simp [L, Pi.single_eq_of_ne hj]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hlhs] at hgg
    rw [hgg, Finset.sum_eq_single i]
    · simp only [F, L, ContinuousLinearMap.single_apply, Pi.single_eq_same, Pi.one_apply,
        Pi.zero_apply]
      have hface : ∀ y : Fin n → ℝ, f (e (i.insertNth 1 y)) = f (e (i.insertNth 0 y)) := by
        intro y
        have hper := hfp (Pi.single i 1) (e (i.insertNth 0 y))
        have harg : e (i.insertNth 1 y) =
            e (i.insertNth 0 y) +
              WithLp.toLp 2 (fun j =>
                (((Pi.single (M := fun _ => ℤ) i (1 : ℤ)) j : ℤ) : ℝ)) := by
          ext j
          rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
          · simp [e]
          · simp [e, Fin.succAbove_ne]
        rw [harg, hper]
      simp_rw [hface]
      exact sub_self _
    · intro j _ hj; simp [F, L, Pi.single_eq_of_ne hj]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-! ### Private gradient, chain-rule, and product-rule helpers -/

private theorem gradient_apply_eq_partialDeriv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient g x i = AnalysisBase.Domains.partialDeriv i g x := by
  have hdual : inner ℝ (gradient g x) (EuclideanSpace.single i 1) =
      fderiv ℝ g x (EuclideanSpace.single i 1) := by
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient g x))
      (EuclideanSpace.single i 1) = _
    rw [toDual_gradient]
  have hinner : inner ℝ (gradient g x) (EuclideanSpace.single i 1) = gradient g x i := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro j _ hj
      simp [EuclideanSpace.single, hj]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [← hinner, hdual]
  rfl

private theorem norm_sq_gradient_eq_sum_partialDeriv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient g x‖ ^ 2 = ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i g x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, gradient_apply_eq_partialDeriv]

private theorem inner_gradient_eq_sum_partialDeriv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradient g x) v = ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i g x * v i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, conj_trivial, gradient_apply_eq_partialDeriv, mul_comm]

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

private theorem partialDeriv_sub_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    AnalysisBase.Domains.partialDeriv i (fun y => f y - g y) x =
      AnalysisBase.Domains.partialDeriv i f x -
        AnalysisBase.Domains.partialDeriv i g x := by
  unfold AnalysisBase.Domains.partialDeriv
  rw [fderiv_fun_sub (hf x) (hg x)]
  simp only [sub_apply]

private theorem partialDeriv_comp_eq {d : ℕ} {ψ : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hψ : DifferentiableAt ℝ ψ (g x))
    (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    AnalysisBase.Domains.partialDeriv i (fun y => ψ (g y)) x =
      deriv ψ (g x) * AnalysisBase.Domains.partialDeriv i g x := by
  unfold AnalysisBase.Domains.partialDeriv
  have hcomp : HasFDerivAt (ψ ∘ g) (deriv ψ (g x) • fderiv ℝ g x) x :=
    hψ.hasDerivAt.comp_hasFDerivAt x hg.hasFDerivAt
  change fderiv ℝ (ψ ∘ g) x (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv]
  simp [smul_eq_mul]

private theorem norm_sq_gradient_log_eq {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Differentiable ℝ g) {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < g x) :
    ‖gradient (fun y => Real.log (g y)) x‖ ^ 2 = ‖gradient g x‖ ^ 2 / g x ^ 2 := by
  rw [norm_sq_gradient_eq_sum_partialDeriv, norm_sq_gradient_eq_sum_partialDeriv, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialDeriv_comp_eq (Real.differentiableAt_log (ne_of_gt hx)) (hg x) i, Real.deriv_log]
  field_simp [ne_of_gt hx]

/-! ### Private Fubini + FTC differentiation of spatial cell integrals -/

private theorem continuousOn_cell_integral {d : ℕ} {T : ℝ}
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hg : ContinuousOn g (Set.univ ×ˢ Icc 0 T)) :
    ContinuousOn (fun t => ∫ x in AnalysisBase.Domains.euclideanCell d, g (x, t)) (Icc 0 T) := by
  let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ×ˢ Icc 0 T
  have hK_comp : IsCompact K := (isCompact_closedCell d).prod isCompact_Icc
  have huc : UniformContinuousOn g K :=
    hK_comp.uniformContinuousOn_of_continuous (hg.mono fun _ hp => ⟨trivial, hp.2⟩)
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  have hcs : Continuous (fun x => g (x, s)) :=
    hg.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hs⟩
  have hct : Continuous (fun x => g (x, t)) :=
    hg.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, ht⟩
  rw [Real.dist_eq, ← integral_cell_sub hcs hct, ← Real.norm_eq_abs]
  have hpt : ∀ x ∈ AnalysisBase.Domains.euclideanCell d, ‖g (x, s) - g (x, t)‖ ≤ ε / 2 := by
    intro x hx
    have hx_closed : ∀ i, x i ∈ Icc (0 : ℝ) 1 := fun i => Ioc_subset_Icc_self (hx i)
    have hd : dist (x, s) (x, t) < δ := by simpa [Prod.dist_eq] using hst
    exact (hdist (x, s) ⟨hx_closed, hs⟩ (x, t) ⟨hx_closed, ht⟩ hd).le
  have hbound : ‖∫ x in AnalysisBase.Domains.euclideanCell d, (g (x, s) - g (x, t))‖ ≤
      (ε / 2) * volume.real (AnalysisBase.Domains.euclideanCell d) := by
    refine norm_setIntegral_le_of_norm_le_const ?_ hpt
    have hcell_sub : AnalysisBase.Domains.euclideanCell d ⊆
        {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} :=
      fun _ hx i => Ioc_subset_Icc_self (hx i)
    exact (isCompact_closedCell d).isBounded.subset hcell_sub |>.measure_lt_top
  rw [volume_real_euclideanCell d, mul_one] at hbound
  linarith

/-- Fubini + 1D FTC differentiation under the integral sign over `euclideanCell d`, producing both
`ContDiffOn ℝ 1` on `[0, T]` and `HasDerivWithinAt` at every `t ∈ [0, T]`. -/
private theorem contDiffOn_and_hasDerivWithinAt_cell_integral {d : ℕ} {T : ℝ} (hT : 0 < T)
    {H g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hH : ContinuousOn H (Set.univ ×ˢ Icc 0 T))
    (hg : ContinuousOn g (Set.univ ×ˢ Icc 0 T))
    (hderiv : ∀ x, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun τ => H (x, τ)) (g (x, s)) (Icc 0 T) s) :
    ContDiffOn ℝ 1 (fun t => ∫ x in AnalysisBase.Domains.euclideanCell d, H (x, t)) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, H (x, s))
          (∫ x in AnalysisBase.Domains.euclideanCell d, g (x, t)) (Icc 0 T) t := by
  let F : ℝ → ℝ := fun t => ∫ x in AnalysisBase.Domains.euclideanCell d, H (x, t)
  let G : ℝ → ℝ := fun t => ∫ x in AnalysisBase.Domains.euclideanCell d, g (x, t)
  have hG_cont : ContinuousOn G (Icc 0 T) := continuousOn_cell_integral hg
  have hF_ftc : ∀ t ∈ Icc 0 T, F t = F 0 + ∫ s in (0 : ℝ)..t, G s := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · have hftc_x : ∀ x : EuclideanSpace ℝ (Fin d),
          H (x, t) - H (x, 0) = ∫ s in Ioc 0 t, g (x, s) := by
        intro x
        have hsub : Icc 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
        have hH_slice : ContinuousOn (fun τ => H (x, τ)) (Icc 0 t) :=
          hH.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs => ⟨trivial, hsub hs⟩
        have hd_oo : ∀ s ∈ Ioo 0 t, HasDerivAt (fun τ => H (x, τ)) (g (x, s)) s := fun s hs =>
          (hderiv x s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
            (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
        have hg_slice : ContinuousOn (fun s => g (x, s)) (Icc 0 t) :=
          hg.comp (continuous_const.prodMk continuous_id).continuousOn
            fun s hs => ⟨trivial, hsub hs⟩
        have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hH_slice
          hd_oo (hg_slice.intervalIntegrable_of_Icc ht_pos.le)
        rw [intervalIntegral.integral_of_le ht_pos.le] at hI
        exact hI.symm
      have hHt_cont : Continuous (fun x => H (x, t)) :=
        hH.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, ht⟩
      have hH0_cont : Continuous (fun x => H (x, 0)) :=
        hH.comp_continuous (continuous_id.prodMk continuous_const)
          fun _ => ⟨trivial, le_rfl, hT.le⟩
      have hdiff_F : F t - F 0 =
          ∫ x in AnalysisBase.Domains.euclideanCell d, ∫ s in Ioc 0 t, g (x, s) := by
        dsimp only [F]
        rw [← integral_cell_sub hHt_cont hH0_cont]
        exact integral_congr_ae (Filter.Eventually.of_forall hftc_x)
      let K : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
        {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ×ˢ Icc 0 t
      have hK_comp : IsCompact K := (isCompact_closedCell d).prod isCompact_Icc
      have hK_sub : K ⊆ Set.univ ×ˢ Icc 0 T := fun _ hp => ⟨trivial, hp.2.1, hp.2.2.trans ht.2⟩
      have hprod_sub : AnalysisBase.Domains.euclideanCell d ×ˢ Ioc 0 t ⊆ K :=
        fun _ hp => ⟨fun i => Ioc_subset_Icc_self (hp.1 i), Ioc_subset_Icc_self hp.2⟩
      have hint_prod : Integrable g
          ((volume.restrict (AnalysisBase.Domains.euclideanCell d)).prod
            (volume.restrict (Ioc 0 t))) := by
        rw [Measure.prod_restrict]
        exact ((hg.mono hK_sub).integrableOn_compact hK_comp).mono_set hprod_sub
      have hfub :
          (∫ x in AnalysisBase.Domains.euclideanCell d, ∫ s in Ioc 0 t, g (x, s)) =
            ∫ s in Ioc 0 t, G s :=
        (integral_prod g hint_prod).symm.trans (integral_prod_symm g hint_prod)
      rw [hfub, ← intervalIntegral.integral_of_le ht_pos.le] at hdiff_F
      linarith
  let clamp : ℝ → ℝ := fun s => max 0 (min T s)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc 0 T := fun s =>
    ⟨le_max_left 0 (min T s), max_le hT.le (min_le_left T s)⟩
  have hclamp_id : ∀ s ∈ Icc 0 T, clamp s = s := fun s hs => by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  let G_ext : ℝ → ℝ := fun s => G (clamp s)
  have hG_ext_cont : Continuous G_ext := hG_cont.comp_continuous hclamp_cont hclamp_mem
  let F_ext : ℝ → ℝ := fun t => F 0 + ∫ s in (0 : ℝ)..t, G_ext s
  have hF_ext_deriv : ∀ t : ℝ, HasDerivAt F_ext (G_ext t) t := fun t =>
    (hG_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (F 0)
  have hF_ext_cd : ContDiff ℝ 1 F_ext := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hF_ext_deriv t).differentiableAt, ?_⟩
    have hdeq : deriv F_ext = G_ext := funext fun t => (hF_ext_deriv t).deriv
    rwa [hdeq]
  have hF_eq : ∀ t ∈ Icc 0 T, F t = F_ext t := by
    intro t ht
    rw [hF_ftc t ht]
    dsimp only [F_ext]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    dsimp only [G_ext]
    rw [hclamp_id s ⟨hs.1, hs.2.trans ht.2⟩]
  refine ⟨hF_ext_cd.contDiffOn.congr hF_eq, fun t ht => ?_⟩
  have hd_within : HasDerivWithinAt F_ext (G t) (Icc 0 T) t := by
    have hGt : G_ext t = G t := by dsimp only [G_ext]; rw [hclamp_id t ht]
    rw [← hGt]
    exact (hF_ext_deriv t).hasDerivWithinAt
  exact hd_within.congr hF_eq (hF_eq t ht)

/-! ### Public theorems -/

/-- **Entropy dissipation identities for the Fokker–Planck equation on the torus** (GPV, Chapter 4,
§4.2, Proposition 4.4, equations (4.5) and (4.6), printed p. 36): if `m > 0` is a `C^{2,1}`
spatially periodic solution on `ℝ^d × [0, T]` (`0 < T`) of `m_t + div_x (b m) = Δ_x m` with `C¹`
spatially periodic drift `b`, and `φ ∈ C²((0, ∞))`, then `t ↦ ∫_{euclideanCell d} φ(m(x, t)) dx`
is `C¹` on `[0, T]` and satisfies both entropy dissipation identities (4.5) and (4.6) at every
`t ∈ [0, T]`. -/
theorem fokker_planck_entropy_dissipation {d : ℕ} {T : ℝ} (hT : 0 < T)
    {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (Set.univ ×ˢ Set.Icc 0 T))
    (hmx : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x => m (x, t)))
    (hm_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => m (x, t)))
    (hm_pos : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 < m (x, t))
    (hb : ContDiffOn ℝ 1 b (Set.univ ×ˢ Set.Icc 0 T))
    (hb_per : ∀ t ∈ Set.Icc 0 T, AnalysisBase.Domains.IsPeriodic (fun x => b (x, t)))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioi 0))
    (hpde : ∀ x, ∀ t ∈ Set.Icc 0 T,
      derivWithin (fun s => m (x, s)) (Set.Icc 0 T) t +
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * m (y, t)) x =
        ∑ i : Fin d,
          AnalysisBase.Domains.partialDeriv i
            (AnalysisBase.Domains.partialDeriv i (fun y => m (y, t))) x) :
    ContDiffOn ℝ 1
        (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, φ (m (x, s)))
        (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, φ (m (x, s)))
            (Set.Icc 0 T) t +
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x) *
              (m (x, t) * deriv φ (m (x, t)) - φ (m (x, t)))) =
          -(∫ x in AnalysisBase.Domains.euclideanCell d,
            deriv (deriv φ) (m (x, t)) * ‖gradient (fun y => m (y, t)) x‖ ^ 2) ∧
        derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, φ (m (x, s)))
            (Set.Icc 0 T) t -
          (∫ x in AnalysisBase.Domains.euclideanCell d,
            m (x, t) * deriv (deriv φ) (m (x, t)) *
              inner ℝ (gradient (fun y => m (y, t)) x) (b (x, t))) =
          -(∫ x in AnalysisBase.Domains.euclideanCell d,
            deriv (deriv φ) (m (x, t)) * ‖gradient (fun y => m (y, t)) x‖ ^ 2) := by
  have hφ' : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) :=
    hφ.deriv_of_isOpen isOpen_Ioi (by decide)
  have hφ''_cont : ContinuousOn (deriv (deriv φ)) (Ioi 0) :=
    hφ'.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hφ_diffAt : ∀ {z : ℝ}, 0 < z → DifferentiableAt ℝ φ z := fun {z} hz =>
    (hφ.differentiableOn (by decide) z hz).differentiableAt (Ioi_mem_nhds hz)
  have hφ'_diffAt : ∀ {z : ℝ}, 0 < z → DifferentiableAt ℝ (deriv φ) z := fun {z} hz =>
    (hφ'.differentiableOn (by decide) z hz).differentiableAt (Ioi_mem_nhds hz)
  have hm_maps : Set.MapsTo m (Set.univ ×ˢ Icc 0 T) (Ioi 0) :=
    fun p hp => hm_pos p.1 p.2 hp.2
  have hH_cont : ContinuousOn (fun p => φ (m p)) (Set.univ ×ˢ Icc 0 T) :=
    hφ.continuousOn.comp hm.continuousOn hm_maps
  let g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p => deriv φ (m p) * derivWithin (fun s => m (p.1, s)) (Icc 0 T) p.2
  have hg_cont : ContinuousOn g (Set.univ ×ˢ Icc 0 T) :=
    (hφ'.continuousOn.comp hm.continuousOn hm_maps).mul (continuousOn_derivWithin_slice_t hT hm)
  have hH_deriv : ∀ x, ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun τ => φ (m (x, τ))) (g (x, s)) (Icc 0 T) s := fun x s hs =>
    (hφ_diffAt (hm_pos x s hs)).hasDerivAt.comp_hasDerivWithinAt s
      (hasDerivWithinAt_slice_t hT hm x hs)
  obtain ⟨hF_cd, hF_deriv⟩ :=
    contDiffOn_and_hasDerivWithinAt_cell_integral hT hH_cont hg_cont hH_deriv
  refine ⟨hF_cd, fun t ht => ?_⟩
  have hF_eq : derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, φ (m (x, s)))
      (Icc 0 T) t = ∫ x in AnalysisBase.Domains.euclideanCell d, g (x, t) :=
    (hF_deriv t ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  let mx : EuclideanSpace ℝ (Fin d) → ℝ := fun x => m (x, t)
  have hmx_cd2 : ContDiff ℝ 2 mx := hmx t ht
  have hmx_cd1 : ContDiff ℝ 1 mx := hmx_cd2.of_le (m := 1) (by decide)
  have hmx_diff : Differentiable ℝ mx := hmx_cd1.differentiable (by decide)
  have hmx_per : AnalysisBase.Domains.IsPeriodic mx := hm_per t ht
  have hmx_pos : ∀ x, 0 < mx x := fun x => hm_pos x t ht
  have hφm_cd1 : ContDiff ℝ 1 (fun x => φ (mx x)) := by
    rw [← contDiffOn_univ]
    exact (hφ.of_le (m := 1) (by decide)).comp hmx_cd1.contDiffOn fun x _ => hmx_pos x
  have hφ'm_cd1 : ContDiff ℝ 1 (fun x => deriv φ (mx x)) := by
    rw [← contDiffOn_univ]
    exact hφ'.comp hmx_cd1.contDiffOn fun x _ => hmx_pos x
  have hφ''m_cont : Continuous (fun x => deriv (deriv φ) (mx x)) :=
    hφ''_cont.comp_continuous hmx_cd1.continuous fun x => hmx_pos x
  have hdm_cd1 : ∀ i : Fin d, ContDiff ℝ 1 (AnalysisBase.Domains.partialDeriv i mx) := fun i =>
    (hmx_cd2.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  have hdm_diff : ∀ i : Fin d, Differentiable ℝ (AnalysisBase.Domains.partialDeriv i mx) :=
    fun i => (hdm_cd1 i).differentiable (by decide)
  have hbi_cd1 : ∀ i : Fin d, ContDiff ℝ 1 (fun x => b (x, t) i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (contDiff_slice_x hb ht)
  have hbi_diff : ∀ i : Fin d, Differentiable ℝ (fun x => b (x, t) i) := fun i =>
    (hbi_cd1 i).differentiable (by decide)
  have hbm_cd1 : ∀ i : Fin d, ContDiff ℝ 1 (fun x => b (x, t) i * mx x) := fun i =>
    (hbi_cd1 i).mul hmx_cd1
  have hdiff_ibp : ∀ i : Fin d,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        deriv φ (mx x) *
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i mx) x) =
      -(∫ x in AnalysisBase.Domains.euclideanCell d,
        deriv (deriv φ) (mx x) * (AnalysisBase.Domains.partialDeriv i mx x) ^ 2) := by
    intro i
    let flux_diff : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => deriv φ (mx x) * AnalysisBase.Domains.partialDeriv i mx x
    have hfd_cd : ContDiff ℝ 1 flux_diff := hφ'm_cd1.mul (hdm_cd1 i)
    have hfd_per : AnalysisBase.Domains.IsPeriodic flux_diff := fun k x => by
      have hm_eq : mx (x + WithLp.toLp 2 (fun j => (k j : ℝ))) = mx x := hmx_per k x
      have hdm_eq := hmx_per.partialDeriv i k x
      dsimp only [flux_diff]; rw [hm_eq, hdm_eq]
    have hzero := integral_partialDeriv_eq_zero_of_contDiff_one hfd_cd hfd_per i
    have hpt : ∀ x, AnalysisBase.Domains.partialDeriv i flux_diff x =
        deriv (deriv φ) (mx x) * (AnalysisBase.Domains.partialDeriv i mx x) ^ 2 +
          deriv φ (mx x) *
            AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i mx) x := by
      intro x
      have hpr := partialDeriv_mul_eq (hφ'm_cd1.differentiable (by decide)) (hdm_diff i) i x
      have hcr := partialDeriv_comp_eq (hφ'_diffAt (hmx_pos x)) (hmx_diff x) i
      dsimp only [flux_diff]; rw [hpr, hcr]; ring
    simp_rw [hpt] at hzero
    rw [integral_cell_add (f := fun x => deriv (deriv φ) (mx x) *
          (AnalysisBase.Domains.partialDeriv i mx x) ^ 2)
      (g := fun x => deriv φ (mx x) *
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i mx) x)
      (hφ''m_cont.mul ((hdm_cd1 i).continuous.pow 2))
      (hφ'm_cd1.continuous.mul
        (((hdm_cd1 i).continuous_fderiv (by decide)).clm_apply continuous_const))] at hzero
    linarith
  have hdrift_ibp1 : ∀ i : Fin d,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        deriv φ (mx x) *
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * mx y) x) =
      -(∫ x in AnalysisBase.Domains.euclideanCell d,
        mx x * deriv (deriv φ) (mx x) *
          (AnalysisBase.Domains.partialDeriv i mx x * b (x, t) i)) := by
    intro i
    let flux_b1 : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => (b (x, t) i * mx x) * deriv φ (mx x)
    have hfb_cd : ContDiff ℝ 1 flux_b1 := (hbm_cd1 i).mul hφ'm_cd1
    have hfb_per : AnalysisBase.Domains.IsPeriodic flux_b1 := fun k x => by
      have hb_eq : b (x + WithLp.toLp 2 (fun j => (k j : ℝ)), t) = b (x, t) := hb_per t ht k x
      have hm_eq : mx (x + WithLp.toLp 2 (fun j => (k j : ℝ))) = mx x := hmx_per k x
      dsimp only [flux_b1]; rw [hb_eq, hm_eq]
    have hzero := integral_partialDeriv_eq_zero_of_contDiff_one hfb_cd hfb_per i
    have hpt : ∀ x, AnalysisBase.Domains.partialDeriv i flux_b1 x =
        deriv φ (mx x) *
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * mx y) x +
        mx x * deriv (deriv φ) (mx x) *
          (AnalysisBase.Domains.partialDeriv i mx x * b (x, t) i) := by
      intro x
      have hpr := partialDeriv_mul_eq ((hbm_cd1 i).differentiable (by decide))
        (hφ'm_cd1.differentiable (by decide)) i x
      have hcr := partialDeriv_comp_eq (hφ'_diffAt (hmx_pos x)) (hmx_diff x) i
      dsimp only [flux_b1]; rw [hpr, hcr]; ring
    simp_rw [hpt] at hzero
    rw [integral_cell_add
      (f := fun x => deriv φ (mx x) *
        AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * mx y) x)
      (g := fun x => mx x * deriv (deriv φ) (mx x) *
        (AnalysisBase.Domains.partialDeriv i mx x * b (x, t) i))
      (hφ'm_cd1.continuous.mul
        (((hbm_cd1 i).continuous_fderiv (by decide)).clm_apply continuous_const))
      ((hmx_cd1.continuous.mul hφ''m_cont).mul
        ((hdm_cd1 i).continuous.mul (hbi_cd1 i).continuous))] at hzero
    linarith
  have hdrift_ibp2 : ∀ i : Fin d,
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x *
          (mx x * deriv φ (mx x) - φ (mx x))) +
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        mx x * deriv (deriv φ) (mx x) *
          (AnalysisBase.Domains.partialDeriv i mx x * b (x, t) i)) = 0 := by
    intro i
    let leg : EuclideanSpace ℝ (Fin d) → ℝ := fun x => mx x * deriv φ (mx x) - φ (mx x)
    have hleg_cd : ContDiff ℝ 1 leg := (hmx_cd1.mul hφ'm_cd1).sub hφm_cd1
    let flux_b2 : EuclideanSpace ℝ (Fin d) → ℝ := fun x => b (x, t) i * leg x
    have hfb2_cd : ContDiff ℝ 1 flux_b2 := (hbi_cd1 i).mul hleg_cd
    have hfb2_per : AnalysisBase.Domains.IsPeriodic flux_b2 := fun k x => by
      have hb_eq : b (x + WithLp.toLp 2 (fun j => (k j : ℝ)), t) = b (x, t) := hb_per t ht k x
      have hm_eq : mx (x + WithLp.toLp 2 (fun j => (k j : ℝ))) = mx x := hmx_per k x
      dsimp only [flux_b2, leg]; rw [hb_eq, hm_eq]
    have hzero := integral_partialDeriv_eq_zero_of_contDiff_one hfb2_cd hfb2_per i
    have hpt : ∀ x, AnalysisBase.Domains.partialDeriv i flux_b2 x =
        AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x *
          (mx x * deriv φ (mx x) - φ (mx x)) +
        mx x * deriv (deriv φ) (mx x) *
          (AnalysisBase.Domains.partialDeriv i mx x * b (x, t) i) := by
      intro x
      have hpr := partialDeriv_mul_eq (hbi_diff i) (hleg_cd.differentiable (by decide)) i x
      have hsub := partialDeriv_sub_eq ((hmx_cd1.mul hφ'm_cd1).differentiable (by decide))
        (hφm_cd1.differentiable (by decide)) i x
      have hpr_m := partialDeriv_mul_eq hmx_diff (hφ'm_cd1.differentiable (by decide)) i x
      have hcr1 := partialDeriv_comp_eq (hφ'_diffAt (hmx_pos x)) (hmx_diff x) i
      have hcr0 := partialDeriv_comp_eq (hφ_diffAt (hmx_pos x)) (hmx_diff x) i
      dsimp only [flux_b2, leg] at hpr hsub ⊢
      rw [hpr, hsub, hpr_m, hcr1, hcr0]; ring
    simp_rw [hpt] at hzero
    rw [integral_cell_add
      (f := fun x => AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x *
        (mx x * deriv φ (mx x) - φ (mx x)))
      (g := fun x => mx x * deriv (deriv φ) (mx x) *
        (AnalysisBase.Domains.partialDeriv i mx x * b (x, t) i))
      ((((hbi_cd1 i).continuous_fderiv (by decide)).clm_apply continuous_const).mul
        hleg_cd.continuous)
      ((hmx_cd1.continuous.mul hφ''m_cont).mul
        ((hdm_cd1 i).continuous.mul (hbi_cd1 i).continuous))] at hzero
    exact hzero
  have hpde_g : ∀ x, g (x, t) =
      (∑ i : Fin d, deriv φ (mx x) *
        AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i mx) x) -
      (∑ i : Fin d, deriv φ (mx x) *
        AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * mx y) x) := by
    intro x
    have hmt : derivWithin (fun s => m (x, s)) (Icc 0 T) t =
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i
          (AnalysisBase.Domains.partialDeriv i mx) x) -
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * mx y) x) :=
      eq_sub_of_add_eq (hpde x t ht)
    dsimp only [g, mx] at hmt ⊢
    rw [hmt, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have hint_diff_i : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntegrableOn
        (fun x => deriv φ (mx x) *
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i mx) x)
        (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      (hφ'm_cd1.continuous.mul
        (((hdm_cd1 i).continuous_fderiv (by decide)).clm_apply continuous_const))
  have hint_drift_i : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntegrableOn
        (fun x => deriv φ (mx x) *
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * mx y) x)
        (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      (hφ'm_cd1.continuous.mul
        (((hbm_cd1 i).continuous_fderiv (by decide)).clm_apply continuous_const))
  have hint_grad_i : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntegrableOn
        (fun x => deriv (deriv φ) (mx x) * (AnalysisBase.Domains.partialDeriv i mx x) ^ 2)
        (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      (hφ''m_cont.mul ((hdm_cd1 i).continuous.pow 2))
  have hint_inner_i : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntegrableOn
        (fun x => mx x * deriv (deriv φ) (mx x) *
          (AnalysisBase.Domains.partialDeriv i mx x * b (x, t) i))
        (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((hmx_cd1.continuous.mul hφ''m_cont).mul
        ((hdm_cd1 i).continuous.mul (hbi_cd1 i).continuous))
  have hint_divb_i : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntegrableOn
        (fun x => AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x *
          (mx x * deriv φ (mx x) - φ (mx x)))
        (AnalysisBase.Domains.euclideanCell d) := fun i _ =>
    AnalysisBase.Domains.integrableOn_euclideanCell
      ((((hbi_cd1 i).continuous_fderiv (by decide)).clm_apply continuous_const).mul
        ((hmx_cd1.mul hφ'm_cd1).sub hφm_cd1).continuous)
  have hsum_diff :
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        ∑ i : Fin d, deriv φ (mx x) *
          AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i mx) x) =
      -(∫ x in AnalysisBase.Domains.euclideanCell d,
        deriv (deriv φ) (mx x) * ‖gradient mx x‖ ^ 2) := by
    rw [integral_finsetSum Finset.univ hint_diff_i]
    simp_rw [hdiff_ibp, Finset.sum_neg_distrib]
    rw [← integral_finsetSum Finset.univ hint_grad_i]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Finset.mul_sum, norm_sq_gradient_eq_sum_partialDeriv]
  have hsum_drift1 :
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        ∑ i : Fin d, deriv φ (mx x) *
          AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i * mx y) x) =
      -(∫ x in AnalysisBase.Domains.euclideanCell d,
        mx x * deriv (deriv φ) (mx x) * inner ℝ (gradient mx x) (b (x, t))) := by
    rw [integral_finsetSum Finset.univ hint_drift_i]
    simp_rw [hdrift_ibp1, Finset.sum_neg_distrib]
    rw [← integral_finsetSum Finset.univ hint_inner_i]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Finset.mul_sum, inner_gradient_eq_sum_partialDeriv]
  have hsum_drift2 :
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x) *
          (mx x * deriv φ (mx x) - φ (mx x))) +
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        mx x * deriv (deriv φ) (mx x) * inner ℝ (gradient mx x) (b (x, t))) = 0 := by
    have hlhs :
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          (∑ i : Fin d, AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x) *
            (mx x * deriv φ (mx x) - φ (mx x))) =
        ∑ i ∈ (Finset.univ : Finset (Fin d)),
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            AnalysisBase.Domains.partialDeriv i (fun y => b (y, t) i) x *
              (mx x * deriv φ (mx x) - φ (mx x)) := by
      simp_rw [Finset.sum_mul]
      exact integral_finsetSum Finset.univ hint_divb_i
    have hrhs :
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          mx x * deriv (deriv φ) (mx x) * inner ℝ (gradient mx x) (b (x, t))) =
        ∑ i ∈ (Finset.univ : Finset (Fin d)),
          ∫ x in AnalysisBase.Domains.euclideanCell d,
            mx x * deriv (deriv φ) (mx x) *
              (AnalysisBase.Domains.partialDeriv i mx x * b (x, t) i) := by
      simp_rw [inner_gradient_eq_sum_partialDeriv, Finset.mul_sum]
      exact integral_finsetSum Finset.univ hint_inner_i
    rw [hlhs, hrhs, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => hdrift_ibp2 i
  have hg_int :
      (∫ x in AnalysisBase.Domains.euclideanCell d, g (x, t)) =
      -(∫ x in AnalysisBase.Domains.euclideanCell d,
        deriv (deriv φ) (mx x) * ‖gradient mx x‖ ^ 2) +
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        mx x * deriv (deriv φ) (mx x) * inner ℝ (gradient mx x) (b (x, t))) := by
    simp_rw [hpde_g]
    rw [integral_sub (integrable_finsetSum Finset.univ hint_diff_i)
      (integrable_finsetSum Finset.univ hint_drift_i), hsum_diff, hsum_drift1]
    ring
  rw [hF_eq, hg_int]
  dsimp only [mx] at hsum_drift2 ⊢
  constructor <;> linarith

/-- Helper rewriting equation (4.6) into a single cell integral once `deriv (deriv φ)` is
evaluated on `(0, ∞)`. -/
private theorem entropy_deriv_eq_of_d2 {d : ℕ} {D : ℝ}
    {mx : EuclideanSpace ℝ (Fin d) → ℝ}
    {bx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ ψ₂ : ℝ → ℝ}
    (hmx_cont : Continuous mx) (hmx_pos : ∀ x, 0 < mx x)
    (hψ₂_cont : Continuous fun x => ψ₂ (mx x))
    (hinner_cont : Continuous fun x => inner ℝ (gradient mx x) (bx x))
    (hgrad_sq_cont : Continuous fun x => ‖gradient mx x‖ ^ 2)
    (hd2 : ∀ {z : ℝ}, 0 < z → deriv (deriv φ) z = ψ₂ z)
    (h46 : D -
      (∫ x in AnalysisBase.Domains.euclideanCell d,
        mx x * deriv (deriv φ) (mx x) * inner ℝ (gradient mx x) (bx x)) =
      -(∫ x in AnalysisBase.Domains.euclideanCell d,
        deriv (deriv φ) (mx x) * ‖gradient mx x‖ ^ 2)) :
    D = ∫ x in AnalysisBase.Domains.euclideanCell d,
      (mx x * ψ₂ (mx x) * inner ℝ (gradient mx x) (bx x) -
        ψ₂ (mx x) * ‖gradient mx x‖ ^ 2) := by
  have ha : (∫ x in AnalysisBase.Domains.euclideanCell d,
      mx x * deriv (deriv φ) (mx x) * inner ℝ (gradient mx x) (bx x)) =
      ∫ x in AnalysisBase.Domains.euclideanCell d,
        mx x * ψ₂ (mx x) * inner ℝ (gradient mx x) (bx x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hd2 (hmx_pos x)])
  have hb : (∫ x in AnalysisBase.Domains.euclideanCell d,
      deriv (deriv φ) (mx x) * ‖gradient mx x‖ ^ 2) =
      ∫ x in AnalysisBase.Domains.euclideanCell d, ψ₂ (mx x) * ‖gradient mx x‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hd2 (hmx_pos x)])
  rw [ha, hb] at h46
  rw [integral_cell_sub
    (f := fun x => mx x * ψ₂ (mx x) * inner ℝ (gradient mx x) (bx x))
    (g := fun x => ψ₂ (mx x) * ‖gradient mx x‖ ^ 2)
    ((hmx_cont.mul hψ₂_cont).mul hinner_cont) (hψ₂_cont.mul hgrad_sq_cont)]
  linarith

/-- **Specializations of Fokker–Planck entropy dissipation** (GPV, Chapter 4, §4.2, Proposition 4.5,
inequalities (4.7), (4.8), and (4.9), printed pp. 36–37): there exist universal constants `C > 0`
and `c > 0` such that for every positive `C^{2,1}` spatially periodic solution `m > 0` on
`ℝ^d × [0, T]` (`0 < T`) of `m_t + div_x (b m) = Δ_x m` with `C¹` spatially periodic drift `b`,
the functionals `∫ (1 / m)`, `∫ log m`, and `∫ m log m` over `euclideanCell d` are `C¹` on `[0, T]`
and satisfy (4.7), (4.8), and (4.9) at every `t ∈ [0, T]`. -/
theorem fokker_planck_log_entropy_dissipation :
    ∃ C > 0, ∃ c > 0,
      ∀ {d : ℕ} {T : ℝ}, 0 < T →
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
          ContDiffOn ℝ 1
              (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, 1 / m (x, s))
              (Set.Icc 0 T) ∧
            ContDiffOn ℝ 1
              (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, Real.log (m (x, s)))
              (Set.Icc 0 T) ∧
            ContDiffOn ℝ 1
              (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d,
                m (x, s) * Real.log (m (x, s)))
              (Set.Icc 0 T) ∧
            ∀ t ∈ Set.Icc 0 T,
              derivWithin
                  (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, 1 / m (x, s))
                  (Set.Icc 0 T) t ≤
                C * (∫ x in AnalysisBase.Domains.euclideanCell d,
                    ‖b (x, t)‖ ^ 2 / m (x, t)) -
                  c * ∫ x in AnalysisBase.Domains.euclideanCell d,
                    ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t) ^ 3 ∧
              -(C * ∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2) +
                  c * ∫ x in AnalysisBase.Domains.euclideanCell d,
                    ‖gradient (fun y => Real.log (m (y, t))) x‖ ^ 2 ≤
                derivWithin
                  (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, Real.log (m (x, s)))
                  (Set.Icc 0 T) t ∧
              derivWithin
                  (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d,
                    m (x, s) * Real.log (m (x, s)))
                  (Set.Icc 0 T) t ≤
                (∫ x in AnalysisBase.Domains.euclideanCell d,
                    ‖b (x, t)‖ * ‖gradient (fun y => m (y, t)) x‖) -
                  ∫ x in AnalysisBase.Domains.euclideanCell d,
                    ‖gradient (fun y => m (y, t)) x‖ ^ 2 / m (x, t) := by
  refine ⟨1, one_pos, 1 / 2, by positivity, ?_⟩
  intro d T hT m b hm hmx hm_per hm_pos hb hb_per hpde
  have hφ1_cd : ContDiffOn ℝ 2 (fun z : ℝ => 1 / z) (Ioi 0) :=
    contDiffOn_const.div contDiffOn_id fun _ hz => ne_of_gt hz
  have hφ1_d2 : ∀ {z : ℝ}, 0 < z → deriv (deriv (fun w : ℝ => 1 / w)) z = 2 / z ^ 3 := by
    intro z hz
    have hd1_eq : deriv (fun w : ℝ => 1 / w) =ᶠ[𝓝 z] -((fun w : ℝ => w ^ 2)⁻¹) := by
      filter_upwards [Ioi_mem_nhds hz] with w hw
      have hw1 : HasDerivAt (fun u : ℝ => 1 / u) (-(w ^ 2)⁻¹) w := by
        simpa only [one_div] using hasDerivAt_inv (ne_of_gt hw)
      exact hw1.deriv
    rw [hd1_eq.deriv_eq]
    have hpow : HasDerivAt (fun w : ℝ => w ^ 2) (2 * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
    have hinv := (hpow.inv (ne_of_gt (sq_pos_of_pos hz))).neg
    rw [hinv.deriv]
    field_simp [ne_of_gt hz]
    ring
  have hφ2_cd : ContDiffOn ℝ 2 Real.log (Ioi 0) :=
    Real.contDiffOn_log.mono fun _ hz => Set.mem_compl_singleton_iff.mpr (ne_of_gt hz)
  have hφ2_d2 : ∀ {z : ℝ}, 0 < z → deriv (deriv Real.log) z = -(z ^ 2)⁻¹ := by
    intro z hz
    rw [Real.deriv_log']
    exact (hasDerivAt_inv (ne_of_gt hz)).deriv
  have hφ3_cd : ContDiffOn ℝ 2 (fun z : ℝ => z * Real.log z) (Ioi 0) :=
    contDiffOn_id.mul hφ2_cd
  have hφ3_d2 : ∀ {z : ℝ}, 0 < z → deriv (deriv (fun w : ℝ => w * Real.log w)) z = z⁻¹ := by
    intro z hz
    have hd1_eq : deriv (fun w : ℝ => w * Real.log w) =ᶠ[𝓝 z] fun w => Real.log w + 1 := by
      filter_upwards [Ioi_mem_nhds hz] with w hw
      have hw_ne : w ≠ 0 := ne_of_gt hw
      have hw1 : HasDerivAt (fun u : ℝ => u * Real.log u) (1 * Real.log w + w * w⁻¹) w :=
        (hasDerivAt_id w).mul (Real.hasDerivAt_log hw_ne)
      rw [one_mul, mul_inv_cancel₀ hw_ne] at hw1
      exact hw1.deriv
    rw [hd1_eq.deriv_eq]
    have hd2 : HasDerivAt (fun w : ℝ => Real.log w + 1) (z⁻¹ + 0) z :=
      (Real.hasDerivAt_log (ne_of_gt hz)).add (hasDerivAt_const z 1)
    rw [add_zero] at hd2
    exact hd2.deriv
  obtain ⟨hcd1, heq1⟩ :=
    fokker_planck_entropy_dissipation hT hm hmx hm_per hm_pos hb hb_per hφ1_cd hpde
  obtain ⟨hcd2, heq2⟩ :=
    fokker_planck_entropy_dissipation hT hm hmx hm_per hm_pos hb hb_per hφ2_cd hpde
  obtain ⟨hcd3, heq3⟩ :=
    fokker_planck_entropy_dissipation hT hm hmx hm_per hm_pos hb hb_per hφ3_cd hpde
  refine ⟨hcd1, hcd2, hcd3, fun t ht => ?_⟩
  let mx : EuclideanSpace ℝ (Fin d) → ℝ := fun x => m (x, t)
  let bx : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x => b (x, t)
  have hmx_cd2 : ContDiff ℝ 2 mx := hmx t ht
  have hmx_cd1 : ContDiff ℝ 1 mx := hmx_cd2.of_le (m := 1) (by decide)
  have hmx_diff : Differentiable ℝ mx := hmx_cd1.differentiable (by decide)
  have hmx_cont : Continuous mx := hmx_cd1.continuous
  have hmx_pos : ∀ x, 0 < mx x := fun x => hm_pos x t ht
  have hmx_ne : ∀ x, mx x ≠ 0 := fun x => ne_of_gt (hmx_pos x)
  have hbx_cont : Continuous bx := (contDiff_slice_x hb ht).continuous
  have hgrad_sq_cont : Continuous (fun x => ‖gradient mx x‖ ^ 2) := by
    have hsum_eq : (fun x => ‖gradient mx x‖ ^ 2) =
        fun x => ∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i mx x) ^ 2 :=
      funext (norm_sq_gradient_eq_sum_partialDeriv mx)
    rw [hsum_eq]
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((hmx_cd2.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous.pow 2
  have hgrad_cont : Continuous (fun x => ‖gradient mx x‖) := by
    have heq : (fun x => ‖gradient mx x‖) = fun x => √(‖gradient mx x‖ ^ 2) :=
      funext fun x => (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    exact Real.continuous_sqrt.comp hgrad_sq_cont
  have hinner_cont : Continuous (fun x => inner ℝ (gradient mx x) (bx x)) := by
    have heq : (fun x => inner ℝ (gradient mx x) (bx x)) =
        fun x => ∑ i : Fin d, AnalysisBase.Domains.partialDeriv i mx x * bx x i :=
      funext fun x => inner_gradient_eq_sum_partialDeriv mx x (bx x)
    rw [heq]
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((hmx_cd2.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hbx_cont)
  -- Proof of (4.7).
  have hineq1 :
      derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, 1 / m (x, s))
          (Icc 0 T) t ≤
        1 * (∫ x in AnalysisBase.Domains.euclideanCell d, ‖bx x‖ ^ 2 / mx x) -
          (1 / 2) * ∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient mx x‖ ^ 2 / mx x ^ 3 := by
    have hψ1_cont : Continuous (fun x => 2 / mx x ^ 3) :=
      continuous_const.div (hmx_cont.pow 3) fun x => pow_ne_zero 3 (hmx_ne x)
    rw [entropy_deriv_eq_of_d2 hmx_cont hmx_pos hψ1_cont hinner_cont hgrad_sq_cont hφ1_d2
      (heq1 t ht).2]
    have hb2m_cont : Continuous (fun x => ‖bx x‖ ^ 2 / mx x) :=
      (hbx_cont.norm.pow 2).div hmx_cont hmx_ne
    have hgm3_cont : Continuous (fun x => ‖gradient mx x‖ ^ 2 / mx x ^ 3) :=
      hgrad_sq_cont.div (hmx_cont.pow 3) fun x => pow_ne_zero 3 (hmx_ne x)
    have hmono :
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          (mx x * (2 / mx x ^ 3) * inner ℝ (gradient mx x) (bx x) -
            (2 / mx x ^ 3) * ‖gradient mx x‖ ^ 2)) ≤
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          (1 * (‖bx x‖ ^ 2 / mx x) - (1 / 2) * (‖gradient mx x‖ ^ 2 / mx x ^ 3)) :=
      integral_cell_mono
        (((hmx_cont.mul hψ1_cont).mul hinner_cont).sub (hψ1_cont.mul hgrad_sq_cont))
        ((continuous_const.mul hb2m_cont).sub (continuous_const.mul hgm3_cont)) fun x => by
          have hm0 : 0 < mx x := hmx_pos x
          have hcs : inner ℝ (gradient mx x) (bx x) ≤ ‖gradient mx x‖ * ‖bx x‖ :=
            real_inner_le_norm _ _
          have h1 : mx x * (2 / mx x ^ 3) * inner ℝ (gradient mx x) (bx x) ≤
              mx x * (2 / mx x ^ 3) * (‖gradient mx x‖ * ‖bx x‖) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
          have hsq : 0 ≤ (‖bx x‖ * mx x - ‖gradient mx x‖) ^ 2 / mx x ^ 3 := by positivity
          have hg0 : 0 ≤ (1 / 2) * (‖gradient mx x‖ ^ 2 / mx x ^ 3) := by positivity
          have hid : 1 * (‖bx x‖ ^ 2 / mx x) - (1 / 2) * (‖gradient mx x‖ ^ 2 / mx x ^ 3) -
              (mx x * (2 / mx x ^ 3) * (‖gradient mx x‖ * ‖bx x‖) -
                (2 / mx x ^ 3) * ‖gradient mx x‖ ^ 2) =
              (‖bx x‖ * mx x - ‖gradient mx x‖) ^ 2 / mx x ^ 3 +
                (1 / 2) * (‖gradient mx x‖ ^ 2 / mx x ^ 3) := by
            field_simp [ne_of_gt hm0]; ring
          linarith
    rw [integral_cell_sub (f := fun x => 1 * (‖bx x‖ ^ 2 / mx x))
      (g := fun x => (1 / 2) * (‖gradient mx x‖ ^ 2 / mx x ^ 3))
      (continuous_const.mul hb2m_cont) (continuous_const.mul hgm3_cont),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  -- Proof of (4.8).
  have hineq2 :
      -(1 * ∫ x in AnalysisBase.Domains.euclideanCell d, ‖bx x‖ ^ 2) +
          (1 / 2) * ∫ x in AnalysisBase.Domains.euclideanCell d,
            ‖gradient (fun y => Real.log (mx y)) x‖ ^ 2 ≤
        derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, Real.log (m (x, s)))
          (Icc 0 T) t := by
    have hψ2_cont : Continuous (fun x => -(mx x ^ 2)⁻¹) :=
      ((hmx_cont.pow 2).inv₀ fun x => pow_ne_zero 2 (hmx_ne x)).neg
    rw [entropy_deriv_eq_of_d2 hmx_cont hmx_pos hψ2_cont hinner_cont hgrad_sq_cont hφ2_d2
      (heq2 t ht).2]
    have hb2_cont : Continuous (fun x => ‖bx x‖ ^ 2) := hbx_cont.norm.pow 2
    have hglog_cont : Continuous (fun x => ‖gradient (fun y => Real.log (mx y)) x‖ ^ 2) := by
      have hlog_eq : (fun x => ‖gradient (fun y => Real.log (mx y)) x‖ ^ 2) =
          fun x => ‖gradient mx x‖ ^ 2 / mx x ^ 2 :=
        funext fun x => norm_sq_gradient_log_eq hmx_diff (hmx_pos x)
      rw [hlog_eq]
      exact hgrad_sq_cont.div (hmx_cont.pow 2) fun x => pow_ne_zero 2 (hmx_ne x)
    have hmono :
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          ((1 / 2) * ‖gradient (fun y => Real.log (mx y)) x‖ ^ 2 - 1 * ‖bx x‖ ^ 2)) ≤
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          (mx x * (-(mx x ^ 2)⁻¹) * inner ℝ (gradient mx x) (bx x) -
            (-(mx x ^ 2)⁻¹) * ‖gradient mx x‖ ^ 2) :=
      integral_cell_mono
        ((continuous_const.mul hglog_cont).sub (continuous_const.mul hb2_cont))
        (((hmx_cont.mul hψ2_cont).mul hinner_cont).sub (hψ2_cont.mul hgrad_sq_cont)) fun x => by
          rw [norm_sq_gradient_log_eq hmx_diff (hmx_pos x)]
          have hm0 : 0 < mx x := hmx_pos x
          have hcs : inner ℝ (gradient mx x) (bx x) ≤ ‖gradient mx x‖ * ‖bx x‖ :=
            real_inner_le_norm _ _
          have h1 : mx x * (mx x ^ 2)⁻¹ * inner ℝ (gradient mx x) (bx x) ≤
              mx x * (mx x ^ 2)⁻¹ * (‖gradient mx x‖ * ‖bx x‖) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
          have hsq : 0 ≤ (‖bx x‖ * mx x - ‖gradient mx x‖) ^ 2 / (2 * mx x ^ 2) := by positivity
          have hb0 : 0 ≤ (1 / 2) * ‖bx x‖ ^ 2 := by positivity
          have hid : (-(mx x * (mx x ^ 2)⁻¹ * (‖gradient mx x‖ * ‖bx x‖)) -
              (-(mx x ^ 2)⁻¹) * ‖gradient mx x‖ ^ 2) -
              ((1 / 2) * (‖gradient mx x‖ ^ 2 / mx x ^ 2) - 1 * ‖bx x‖ ^ 2) =
              (‖bx x‖ * mx x - ‖gradient mx x‖) ^ 2 / (2 * mx x ^ 2) +
                (1 / 2) * ‖bx x‖ ^ 2 := by
            field_simp [ne_of_gt hm0]; ring
          have hneg_rw : mx x * (-(mx x ^ 2)⁻¹) * inner ℝ (gradient mx x) (bx x) =
              -(mx x * (mx x ^ 2)⁻¹ * inner ℝ (gradient mx x) (bx x)) := by ring
          linarith
    rw [integral_cell_sub
      (f := fun x => (1 / 2) * ‖gradient (fun y => Real.log (mx y)) x‖ ^ 2)
      (g := fun x => 1 * ‖bx x‖ ^ 2)
      (continuous_const.mul hglog_cont) (continuous_const.mul hb2_cont),
      integral_const_mul, integral_const_mul] at hmono
    linarith
  -- Proof of (4.9).
  have hineq3 :
      derivWithin (fun s => ∫ x in AnalysisBase.Domains.euclideanCell d,
          m (x, s) * Real.log (m (x, s))) (Icc 0 T) t ≤
        (∫ x in AnalysisBase.Domains.euclideanCell d, ‖bx x‖ * ‖gradient mx x‖) -
          ∫ x in AnalysisBase.Domains.euclideanCell d, ‖gradient mx x‖ ^ 2 / mx x := by
    have hψ3_cont : Continuous (fun x => (mx x)⁻¹) := hmx_cont.inv₀ hmx_ne
    rw [entropy_deriv_eq_of_d2 hmx_cont hmx_pos hψ3_cont hinner_cont hgrad_sq_cont hφ3_d2
      (heq3 t ht).2]
    have hbm_cont : Continuous (fun x => ‖bx x‖ * ‖gradient mx x‖) :=
      hbx_cont.norm.mul hgrad_cont
    have hgm_cont : Continuous (fun x => ‖gradient mx x‖ ^ 2 / mx x) :=
      hgrad_sq_cont.div hmx_cont hmx_ne
    have hmono :
        (∫ x in AnalysisBase.Domains.euclideanCell d,
          (mx x * (mx x)⁻¹ * inner ℝ (gradient mx x) (bx x) -
            (mx x)⁻¹ * ‖gradient mx x‖ ^ 2)) ≤
        ∫ x in AnalysisBase.Domains.euclideanCell d,
          (‖bx x‖ * ‖gradient mx x‖ - ‖gradient mx x‖ ^ 2 / mx x) :=
      integral_cell_mono
        (((hmx_cont.mul hψ3_cont).mul hinner_cont).sub (hψ3_cont.mul hgrad_sq_cont))
        (hbm_cont.sub hgm_cont) fun x => by
          rw [mul_inv_cancel₀ (hmx_ne x), one_mul, ← div_eq_inv_mul]
          have hcs : inner ℝ (gradient mx x) (bx x) ≤ ‖gradient mx x‖ * ‖bx x‖ :=
            real_inner_le_norm _ _
          linarith
    rwa [integral_cell_sub (f := fun x => ‖bx x‖ * ‖gradient mx x‖)
      (g := fun x => ‖gradient mx x‖ ^ 2 / mx x) hbm_cont hgm_cont] at hmono
  exact ⟨hineq1, hineq2, hineq3⟩

/-- **Integrated logarithmic gradient `L²` estimate for Fokker–Planck** (GPV, Chapter 4, §4.2,
Corollary 4.6, inequality (4.10), printed p. 37): for every `γ > 0`, there exist constants `C > 0`
and `Cγ > 0` (depending only on `γ`) such that for every positive `C^{2,1}` spatially periodic
solution `m > 0` on `ℝ^d × [0, T]` (`0 < T`) of `m_t + div_x (b m) = Δ_x m` with `C¹` spatially
periodic drift `b` and initial datum `m(·, 0) = m₀` satisfying `∫_{euclideanCell d} m₀ = 1` and
`m₀ > γ`, inequality (4.10) holds. -/
theorem fokker_planck_grad_log_l2_bound {γ : ℝ} (hγ : 0 < γ) :
    ∃ C > 0, ∃ Cγ > 0,
      ∀ {d : ℕ} {T : ℝ}, 0 < T →
        ∀ {m : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
          {b : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d)}
          {m₀ : EuclideanSpace ℝ (Fin d) → ℝ},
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
          (∀ x, m (x, 0) = m₀ x) →
          (∫ x in AnalysisBase.Domains.euclideanCell d, m₀ x) = 1 →
          (∀ x, γ < m₀ x) →
          (∫ t in (0 : ℝ)..T, ∫ x in AnalysisBase.Domains.euclideanCell d,
              ‖gradient (fun y => Real.log (m (y, t))) x‖ ^ 2) ≤
            C * (∫ t in (0 : ℝ)..T,
              ∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, t)‖ ^ 2) + Cγ := by
  obtain ⟨C₀, hC₀, c₀, hc₀, hlog_diss⟩ := fokker_planck_log_entropy_dissipation
  refine ⟨C₀ / c₀, div_pos hC₀ hc₀, (|Real.log γ| + 1) / c₀, by positivity, ?_⟩
  intro d T hT m b m₀ hm hmx hm_per hm_pos hb hb_per hpde hm₀ hmass0 hm₀_gt
  obtain ⟨_, hF_cd, _, hineqs⟩ := hlog_diss hT hm hmx hm_per hm_pos hb hb_per hpde
  let F : ℝ → ℝ := fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, Real.log (m (x, s))
  let B : ℝ → ℝ := fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, ‖b (x, s)‖ ^ 2
  let G : ℝ → ℝ := fun s => ∫ x in AnalysisBase.Domains.euclideanCell d,
    ‖gradient (fun y => Real.log (m (y, s))) x‖ ^ 2
  have hF'_cont : ContinuousOn (derivWithin F (Icc 0 T)) (Icc 0 T) :=
    hF_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hB_cont : ContinuousOn B (Icc 0 T) :=
    continuousOn_cell_integral (hb.continuousOn.norm.pow 2)
  have hG_integrand_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        ‖gradient (fun y => Real.log (m (y, p.2))) p.1‖ ^ 2)
      (Set.univ ×ˢ Icc 0 T) := by
    have hsum_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
          (∑ i : Fin d, (AnalysisBase.Domains.partialDeriv i (fun y => m (y, p.2)) p.1) ^ 2) /
            m p ^ 2)
        (Set.univ ×ˢ Icc 0 T) := by
      refine (continuousOn_finsetSum Finset.univ fun i _ =>
        (continuousOn_partialDeriv_slice_x hT hm i).pow 2).div (hm.continuousOn.pow 2) ?_
      intro p hp
      exact pow_ne_zero 2 (ne_of_gt (hm_pos p.1 p.2 hp.2))
    refine hsum_cont.congr fun p hp => ?_
    have hmx_diff : Differentiable ℝ (fun y => m (y, p.2)) :=
      ((hmx p.2 hp.2).of_le (m := 1) (by decide)).differentiable (by decide)
    rw [norm_sq_gradient_log_eq hmx_diff (hm_pos p.1 p.2 hp.2),
      norm_sq_gradient_eq_sum_partialDeriv]
  have hG_cont : ContinuousOn G (Icc 0 T) := continuousOn_cell_integral hG_integrand_cont
  have hF'_int : IntervalIntegrable (derivWithin F (Icc 0 T)) volume 0 T :=
    hF'_cont.intervalIntegrable_of_Icc hT.le
  have hB_int : IntervalIntegrable B volume 0 T := hB_cont.intervalIntegrable_of_Icc hT.le
  have hG_int : IntervalIntegrable G volume 0 T := hG_cont.intervalIntegrable_of_Icc hT.le
  have hF_deriv_oo : ∀ s ∈ Ioo 0 T, HasDerivAt F (derivWithin F (Icc 0 T) s) s := fun s hs =>
    (hF_cd.differentiableOn (by decide) s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hftc_F : (∫ t in (0 : ℝ)..T, derivWithin F (Icc 0 T) t) = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hF_cd.continuousOn hF_deriv_oo
      hF'_int
  have hmono_t :
      (∫ t in (0 : ℝ)..T, (c₀ * G t - C₀ * B t)) ≤
        ∫ t in (0 : ℝ)..T, derivWithin F (Icc 0 T) t :=
    intervalIntegral.integral_mono_on hT.le
      ((hG_int.const_mul c₀).sub (hB_int.const_mul C₀)) hF'_int
      fun t ht => by linarith [(hineqs t ht).2.1]
  rw [intervalIntegral.integral_sub (hG_int.const_mul c₀) (hB_int.const_mul C₀),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc_F] at hmono_t
  -- Mass conservation at `t = T` by specializing Proposition 4.4 to `φ(z) = z`.
  obtain ⟨hmass_cd, hmass_eq⟩ := fokker_planck_entropy_dissipation hT hm hmx hm_per hm_pos hb
    hb_per (φ := fun z : ℝ => z) contDiffOn_id hpde
  have hmass_T : (∫ x in AnalysisBase.Domains.euclideanCell d, m (x, T)) = 1 := by
    let M : ℝ → ℝ := fun s => ∫ x in AnalysisBase.Domains.euclideanCell d, m (x, s)
    have hM_deriv0 : ∀ s ∈ Ioo 0 T, HasDerivAt M 0 s := by
      intro s hs
      have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
      have h46 := (hmass_eq s hs_Icc).2
      have hd2_id : deriv (deriv (fun z : ℝ => z)) = fun _ => 0 := by
        rw [deriv_id'', deriv_const']
      simp only [hd2_id, zero_mul, mul_zero, integral_zero, sub_zero, neg_zero] at h46
      have hd := (hmass_cd.differentiableOn (by decide) s hs_Icc).hasDerivWithinAt
      change HasDerivWithinAt M (derivWithin M (Icc 0 T) s) (Icc 0 T) s at hd
      rw [h46] at hd
      exact hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hmass_cd.continuousOn
      hM_deriv0 intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, hm₀, hmass0] at hI
    linarith
  have hT_Icc : T ∈ Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
  have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hFT_le : F T ≤ 0 := by
    have hmT_cont : Continuous (fun x => m (x, T)) := (contDiff_slice_x hm hT_Icc).continuous
    have hlogT_cont : Continuous (fun x => Real.log (m (x, T))) :=
      Real.continuousOn_log.comp_continuous hmT_cont fun x =>
        Set.mem_compl_singleton_iff.mpr (ne_of_gt (hm_pos x T hT_Icc))
    have hle_int : (∫ x in AnalysisBase.Domains.euclideanCell d, Real.log (m (x, T))) ≤
        ∫ x in AnalysisBase.Domains.euclideanCell d, (m (x, T) - 1) :=
      integral_cell_mono hlogT_cont (hmT_cont.sub continuous_const)
        fun x => Real.log_le_sub_one_of_pos (hm_pos x T hT_Icc)
    rw [integral_cell_sub (f := fun x => m (x, T)) (g := fun _ => (1 : ℝ))
      hmT_cont continuous_const, hmass_T, integral_const_euclideanCell d 1, sub_self] at hle_int
    exact hle_int
  have hF0_ge : Real.log γ ≤ F 0 := by
    have hm0_cont : Continuous (fun x => m (x, 0)) := (contDiff_slice_x hm h0_Icc).continuous
    have hlog0_cont : Continuous (fun x => Real.log (m (x, 0))) :=
      Real.continuousOn_log.comp_continuous hm0_cont fun x =>
        Set.mem_compl_singleton_iff.mpr (ne_of_gt (hm_pos x 0 h0_Icc))
    have hge_int : (∫ _ in AnalysisBase.Domains.euclideanCell d, Real.log γ) ≤
        ∫ x in AnalysisBase.Domains.euclideanCell d, Real.log (m (x, 0)) :=
      integral_cell_mono continuous_const hlog0_cont fun x => by
        rw [hm₀ x]
        exact Real.log_le_log hγ (hm₀_gt x).le
    rwa [integral_const_euclideanCell d (Real.log γ)] at hge_int
  have hneg_log_le : -Real.log γ ≤ |Real.log γ| := neg_le_abs (Real.log γ)
  have hcG_le : c₀ * (∫ t in (0 : ℝ)..T, G t) ≤
      C₀ * (∫ t in (0 : ℝ)..T, B t) + (|Real.log γ| + 1) := by
    linarith
  calc ∫ t in (0 : ℝ)..T, G t
      = (c₀ * ∫ t in (0 : ℝ)..T, G t) / c₀ := by field_simp [ne_of_gt hc₀]
    _ ≤ (C₀ * (∫ t in (0 : ℝ)..T, B t) + (|Real.log γ| + 1)) / c₀ :=
        div_le_div_of_nonneg_right hcG_le hc₀.le
    _ = C₀ / c₀ * (∫ t in (0 : ℝ)..T, B t) + (|Real.log γ| + 1) / c₀ := by ring

end PDEBase.FokkerPlanck
