/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.EnvelopeTheorems
import PDEBase.Control.FirstVariation

/-!
# The canonical system and uniqueness of optimal trajectories

For a Tonelli problem whose Lagrangian is the Legendre transform of a `C²` Hamiltonian
(`L x v = ⨆ p, (-⟪p, v⟫ - H x p)`), an optimal path `γ` with momentum `p`
(`PDEBase.Control.momentum_exists`) solves the canonical system
`γ' = -∂ₚH (γ, p)`, `p' = ∂ₓH (γ, p) + ∂ₓc (γ, s)`
(Cannarsa–Sinestrari, *Semiconcave Functions, Hamilton–Jacobi Equations, and Optimal Control*,
Section 6.4; Fleming–Soner, Chapter I, Section I.5; Evans, *Partial Differential Equations*,
Section 3.3.1, Theorem 2, p. 119). At a point where the value function is differentiable the
initial momentum is the gradient, so the optimal path is unique by Cauchy–Lipschitz, and by
Rademacher's theorem this holds for almost every initial point.

## Main declarations

* `PDEBase.Control.IsHamiltonian`: the standing hypotheses on `H`.
* `PDEBase.Control.canonical_system`: `p` is continuous and `(γ, p)` solves the canonical system,
  with right derivatives at every `s ∈ [t, T)`.
* `PDEBase.Control.momentum_eq_of_hasGradientAt`: at a differentiability point of `value 0 ·`
  the initial momentum is the gradient.
* `PDEBase.Control.optimal_unique_of_differentiable`: uniqueness of the optimal path.
* `PDEBase.Control.ae_unique_optimal`: uniqueness for almost every initial point.

## Implementation notes

`H` is only assumed convex in `p` (strict convexity is not used: the `C¹` regularity of `L` is a
hypothesis `IsSmooth L c`). The Hamiltonian is `C²` on `E × E`, so its gradients are locally
Lipschitz, which is what the Cauchy–Lipschitz uniqueness needs on the compact box that contains
`(γ, p)` (position and momentum bounds from `PDEBase.Control.speed_bound` and
`PDEBase.Control.superdifferential`).
-/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Control

variable {d : ℕ}

/-! ### The Hamiltonian setting -/

/-- The Hamiltonian `H x p` (position, momentum): `C²` on `E × E`, convex in the momentum with
the lower growth `‖p‖ ^ q / C - C ≤ H x p` (`q > 1`), whose Legendre transform in the sign
convention `L x v = ⨆ p, (-⟪p, v⟫ - H x p)` is the Lagrangian `L`. -/
structure IsHamiltonian (H L : Euc d → Euc d → ℝ) (q C : ℝ) : Prop where
  one_lt : 1 < q
  C_pos : 0 < C
  contDiff : ContDiff ℝ 2 (Function.uncurry H)
  convex : ∀ x, ConvexOn ℝ univ (H x)
  lower : ∀ x p, ‖p‖ ^ q / C - C ≤ H x p
  legendre_eq : ∀ x v, L x v = AnalysisBase.Convex.legendre H x v

section Hamiltonian

variable {H L : Euc d → Euc d → ℝ} {q C : ℝ}

/-- `H` seen as a smooth Lagrangian-like function (with the zero reward), so that the gradient
lemmas of `PDEBase.Control.FirstVariation` apply: `DxL H` is `∂ₓH` and `DvL H` is `∂ₚH`. -/
lemma IsHamiltonian.isSmooth (hH : IsHamiltonian H L q C) :
    IsSmooth H (fun _ _ => (0 : ℝ)) where
  L_contDiff := hH.contDiff.of_le (by norm_num)
  c_diff := fun _ => differentiable_const _
  c_grad_cont := by simpa [gradient] using continuous_const

lemma IsHamiltonian.differentiable_right (hH : IsHamiltonian H L q C) (x : Euc d) :
    Differentiable ℝ (H x) := fun p => hH.isSmooth.differentiableAt_right x p

lemma IsSmooth.differentiableAt_left {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
    (hs : IsSmooth L c) (x v : Euc d) : DifferentiableAt ℝ (fun y => L y v) x :=
  (HasFDerivAt.comp (f := fun e : Euc d => (e, v)) x (hs.hasFDerivAt_uncurry (x, v))
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x v)).differentiableAt

/-- The gradients `∂ₓH`, `∂ₚH` are `C¹` on `E × E`. -/
lemma IsHamiltonian.contDiff_DxL (hH : IsHamiltonian H L q C) :
    ContDiff ℝ 1 (fun z : Euc d × Euc d => DxL H z.1 z.2) := by
  have h : (fun z : Euc d × Euc d => DxL H z.1 z.2) = fun z =>
      (InnerProductSpace.toDual ℝ (Euc d)).symm
        ((fderiv ℝ (Function.uncurry H) z).comp (ContinuousLinearMap.inl ℝ (Euc d) (Euc d))) := by
    funext z
    unfold DxL gradient
    rw [hH.isSmooth.fderiv_left]
  rw [h]
  exact (InnerProductSpace.toDual ℝ (Euc d)).symm.contDiff.comp
    ((hH.contDiff.fderiv_right (m := 1) (by norm_num)).clm_comp contDiff_const)

lemma IsHamiltonian.contDiff_DvL (hH : IsHamiltonian H L q C) :
    ContDiff ℝ 1 (fun z : Euc d × Euc d => DvL H z.1 z.2) := by
  have h : (fun z : Euc d × Euc d => DvL H z.1 z.2) = fun z =>
      (InnerProductSpace.toDual ℝ (Euc d)).symm
        ((fderiv ℝ (Function.uncurry H) z).comp (ContinuousLinearMap.inr ℝ (Euc d) (Euc d))) := by
    funext z
    unfold DvL gradient
    rw [hH.isSmooth.fderiv_right]
  rw [h]
  exact (InnerProductSpace.toDual ℝ (Euc d)).symm.contDiff.comp
    ((hH.contDiff.fderiv_right (m := 1) (by norm_num)).clm_comp contDiff_const)

/-- A `C¹` map is Lipschitz on a compact convex set. -/
lemma exists_lipschitzOnWith_of_contDiff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} (hf : ContDiff ℝ 1 f) {s : Set X}
    (hs : Convex ℝ s) (hc : IsCompact s) : ∃ K : NNReal, LipschitzOnWith K f s := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨C.toNNReal, ?_⟩
  refine hs.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => hf.differentiable (by norm_num) x)
    (fun x hx => ?_)
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
  exact (hC x hx).trans (le_max_left _ _)

end Hamiltonian

/-! ### The canonical system -/

section Canonical

variable {r T t : ℝ} {ω : ℝ → Euc d} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
  {g : Euc d → ℝ} {a b B A M Ac : ℝ} {K : NNReal} {x : Euc d} {H : Euc d → Euc d → ℝ}
  {q C : ℝ}

/-- The right derivative of a primitive of a function continuous on `[t, T]`. -/
lemma hasDerivWithinAt_primitive {G f : ℝ → Euc d} (hG : ContinuousOn G (Icc t T)) {u : ℝ}
    (hu : u ∈ Ico t T) {C₀ : Euc d} (hf : ∀ v ∈ Icc t T, f v = C₀ + ∫ w in t..v, G w) :
    HasDerivWithinAt f (G u) (Ici u) u := by
  have hmem : Icc t T ∈ 𝓝[Ici u] u := Icc_mem_nhdsGE_of_mem hu
  have hii : IntervalIntegrable G volume t u :=
    (hG.mono (Icc_subset_Icc le_rfl hu.2.le)).intervalIntegrable_of_Icc hu.1
  have hmemI : Icc t T ∈ 𝓝[Ioi u] u := nhdsWithin_mono _ Ioi_subset_Ici_self hmem
  have hmeas : StronglyMeasurableAtFilter G (𝓝[Ioi u] u) volume :=
    (hG.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u).filter_mono
      (nhdsWithin_le_of_mem hmemI)
  have hcont : ContinuousWithinAt G (Ioi u) u :=
    ((hG u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin hmem).mono Ioi_subset_Ici_self
  have h1 := (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici u) (t := Ioi u) hii hmeas
    hcont).const_add C₀
  refine h1.congr_of_eventuallyEq ?_ (hf u ⟨hu.1, hu.2.le⟩)
  filter_upwards [hmem] with v hv using hf v hv

/-- Pointwise duality: if `∂ᵥL (y, v) = -π` then `v = -∂ₚH (y, π)` and
`∂ₓL (y, v) = -∂ₓH (y, π)`. -/
lemma duality_at {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} (hs : IsSmooth L c)
    (hH : IsHamiltonian H L q C) {y v π : Euc d} (h : DvL L y v = -π) :
    v = -gradient (H y) π ∧ DxL L y v = -gradient (fun z => H z π) y := by
  have e : L y = AnalysisBase.Convex.legendre H y := funext (hH.legendre_eq y)
  have e' : (fun z => L z v) = fun z => AnalysisBase.Convex.legendre H z v :=
    funext fun z => hH.legendre_eq z v
  have h' : gradient (AnalysisBase.Convex.legendre H y) v = -π := by rw [← e]; exact h
  have hgrad : HasGradientAt (AnalysisBase.Convex.legendre H y) (-π) v := by
    have := (hs.differentiableAt_right y v).hasGradientAt
    rw [e, h'] at this
    exact this
  refine ⟨(AnalysisBase.Convex.legendre_feedback hH.one_lt hH.C_pos hH.lower hH.convex
    hH.differentiable_right hgrad).1, ?_⟩
  have hLx : DifferentiableAt ℝ (fun z => AnalysisBase.Convex.legendre H z v) y := by
    rw [← e']; exact hs.differentiableAt_left y v
  have := AnalysisBase.Convex.gradient_legendre_position hH.one_lt hH.C_pos hH.lower hH.convex
    hH.differentiable_right hgrad (hH.isSmooth.differentiableAt_left y π) hLx
  rw [← e'] at this
  exact this

variable (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac)
  (hs : IsSmooth L c) (hH : IsHamiltonian H L q C)

include hL hc hAc hs hH in
/-- **The canonical system.** Let `ω` be admissible from `t < T` and `p` as in
`momentum_exists` (increment formula and `∂ᵥL (γ, ω) = -p` a.e.). Then `p` is continuous on
`[t, T]`, and for every `u ∈ [t, T)`, within `Ici u`: `γ' = -∂ₚH (γ, p)` and
`p' = ∂ₓH (γ, p) + ∂ₓc (γ, u)`. -/
theorem canonical_system (htT : t < T) (h : Admissible r T t ω) {p : ℝ → Euc d}
    (hpb : ∀ s₁ ∈ Icc t T, ∀ s₂ ∈ Icc t T, s₁ ≤ s₂ →
      p s₂ - p s₁ = -∫ u in s₁..s₂, forcing L c (path x t ω) ω u)
    (hDv : ∀ᵐ u ∂(volume.restrict (Ioc t T)), DvL L (path x t ω u) (ω u) = -p u) :
    ContinuousOn p (Icc t T) ∧
    (∀ u ∈ Ico t T, HasDerivWithinAt (path x t ω) (-gradient (H (path x t ω u)) (p u))
      (Ici u) u) ∧
    (∀ u ∈ Ico t T, HasDerivWithinAt p
      (gradient (fun y => H y (p u)) (path x t ω u) + gradient (fun y => c y u) (path x t ω u))
      (Ici u) u) := by
  have hr := hL.one_lt
  have htT' := htT.le
  have hA0 := hL.A_nonneg
  set γ := path x t ω with hγdef
  have hγ : ContinuousOn γ (Icc t T) := continuousOn_path_Icc hr htT' h x
  have hpLip : ∀ u ∈ Icc t T, ∀ v ∈ Icc t T, u ≤ v → ‖p v - p u‖ ≤ (A + Ac) * (v - u) := by
    intro u hu v hv huv
    rw [hpb u hu v hv huv, norm_neg]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := A + Ac)
      (f := forcing L c γ ω) (fun w _ => norm_forcing_le hL hc hAc γ ω w)
    rw [abs_of_nonneg (sub_nonneg.2 huv)] at this
    linarith
  have hpc : ContinuousOn p (Icc t T) := by
    have hAA : 0 ≤ A + Ac := by linarith
    refine (LipschitzOnWith.of_dist_le_mul (K := (A + Ac).toNNReal)
      fun u hu v hv => ?_).continuousOn
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hAA]
    rcases le_total u v with huv | huv
    · have := hpLip u hu v hv huv
      rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
      linarith
    · have := hpLip v hv u hu huv
      rw [abs_of_nonneg (sub_nonneg.2 huv)]
      linarith
  have hpair : ContinuousOn (fun u => (γ u, p u)) (Icc t T) := hγ.prodMk hpc
  have hGp : ContinuousOn (fun u => -DvL H (γ u) (p u)) (Icc t T) :=
    (hH.isSmooth.continuous_DvL.comp_continuousOn hpair).neg
  have hGq : ContinuousOn (fun u => DxL H (γ u) (p u) + Dxc c (γ u) u) (Icc t T) :=
    (hH.isSmooth.continuous_DxL.comp_continuousOn hpair).add
      (hs.c_grad_cont.comp_continuousOn (hγ.prodMk continuousOn_id))
  have hmain : ∀ᵐ u ∂(volume.restrict (Ioc t T)), ω u = -DvL H (γ u) (p u) ∧
      forcing L c γ ω u = -(DxL H (γ u) (p u) + Dxc c (γ u) u) := by
    filter_upwards [hDv] with u hu
    obtain ⟨h1, h2⟩ := duality_at hs hH hu
    refine ⟨h1, ?_⟩
    unfold forcing
    rw [h2]
    simp only [DxL]
    abel
  have hmain' := (ae_restrict_iff' measurableSet_Ioc).1 hmain
  refine ⟨hpc, fun u hu => ?_, fun u hu => ?_⟩
  · refine hasDerivWithinAt_primitive (C₀ := x) hGp hu fun v hv => ?_
    simp only [γ, path]
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hmain'] with w hw hwm
    rw [uIoc_of_le hv.1] at hwm
    exact (hw ⟨hwm.1, hwm.2.trans hv.2⟩).1
  · refine hasDerivWithinAt_primitive (C₀ := p t) hGq hu fun v hv => ?_
    have h1 := hpb t ⟨le_rfl, htT'⟩ v hv hv.1
    have h2 : ∫ w in t..v, forcing L c γ ω w =
        -∫ w in t..v, (DxL H (γ w) (p w) + Dxc c (γ w) w) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hmain'] with w hw hwm
      rw [uIoc_of_le hv.1] at hwm
      exact (hw ⟨hwm.1, hwm.2.trans hv.2⟩).2
    rw [h2, neg_neg] at h1
    rw [← h1]; abel

end Canonical

/-! ### Uniqueness at differentiability points -/

section Uniqueness

variable {r T t s : ℝ} {ω : ℝ → Euc d} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
  {g : Euc d → ℝ} {a b B A M Ac : ℝ} {K : NNReal} {x : Euc d} {H : Euc d → Euc d → ℝ}
  {q C : ℝ}

/-- A function with gradient `D` at `y` and a supergradient `p` there has `p = D`. -/
lemma eq_of_superdiff_of_hasGradientAt {V : Euc d → ℝ} {y D p : Euc d}
    (hD : HasGradientAt V D y)
    (hsup : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (0 : Euc d),
      V (y + k) ≤ V y + inner ℝ p k + ε * ‖k‖) : p = D := by
  by_contra hne
  set w : Euc d := D - p with hw
  have hw0 : w ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hε : 0 < ‖w‖ / 4 := by positivity
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hD.hasFDerivAt).def hε
  obtain ⟨δ, hδ, hδk⟩ := Metric.eventually_nhds_iff.1 (hsup _ hε |>.and hlo)
  set k : Euc d := ((δ / 2) / ‖w‖) • w with hk
  have hkn : ‖k‖ = δ / 2 := by
    rw [hk, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hkw : inner ℝ w k = (δ / 2) * ‖w‖ := by
    rw [hk, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  obtain ⟨h1, h2⟩ := hδk (y := k) (by rw [dist_zero_right, hkn]; linarith)
  rw [Real.norm_eq_abs, hkn] at h2
  have h3 := (abs_le.1 h2).1
  have hDk : (InnerProductSpace.toDual ℝ (Euc d) D) k = inner ℝ D k :=
    InnerProductSpace.toDual_apply_apply ..
  rw [hDk] at h3
  have hDw : inner ℝ D k = inner ℝ p k + inner ℝ w k := by
    rw [hw, inner_sub_left]; ring
  rw [hkn] at h1
  nlinarith

/-- **The initial momentum is the gradient.** If `x ↦ value 0 x` has gradient `D` at `y` and
`ω` is optimal from `(0, y)` with momentum `p`, then `p 0 = D`. -/
theorem momentum_eq_of_hasGradientAt (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hAc : 0 ≤ Ac) (hs : IsSmooth L c) (hg : LipschitzWith K g) (hT : 0 < T) {y D : Euc d}
    (hD : HasGradientAt (fun z => value r L c g T 0 z) D y) (h : Admissible r T 0 ω)
    (hopt : ∀ ω' : ℝ → Euc d, Admissible r T 0 ω' →
      action L c g T 0 y ω ≤ action L c g T 0 y ω') {p : ℝ → Euc d}
    (hpb : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, s₁ ≤ s₂ →
      p s₂ - p s₁ = -∫ u in s₁..s₂, forcing L c (path y 0 ω) ω u)
    (hDv : ∀ᵐ u ∂(volume.restrict (Ioc 0 T)), DvL L (path y 0 ω u) (ω u) = -p u) :
    p 0 = D := by
  have hsd := (superdifferential hL hc hAc hs hg le_rfl hT h hopt hpb hDv).1
  have hp0 : path y 0 ω 0 = y := path_self y 0 ω
  rw [hp0] at hsd
  refine eq_of_superdiff_of_hasGradientAt hD fun ε hε => ?_
  filter_upwards [hsd ε hε] with k hk
  exact hk

/-- The displacement of a path with speed at most `Mv`. -/
lemma norm_path_sub_le_speed {Mv : ℝ} (hts : t ≤ s) (hsT : s ≤ T)
    (hspd : ∀ᵐ u ∂(volume.restrict (Ioc t T)), ‖ω u‖ ≤ Mv) :
    ‖path x t ω s - x‖ ≤ Mv * (s - t) := by
  have e : path x t ω s - x = ∫ σ in t..s, ω σ := by simp [path]
  rw [e]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (f := ω) (g := fun _ => Mv) hts
    (by
      have := (ae_restrict_iff' measurableSet_Ioc).1 hspd
      filter_upwards [this] with σ hσ hmem
      exact hσ ⟨hmem.1, hmem.2.trans hsT⟩) intervalIntegrable_const
  simpa [mul_comm] using h1

/-- The canonical vector field `(γ, p) ↦ (-∂ₚH (γ, p), ∂ₓH (γ, p) + ∂ₓc (γ, s))` is Lipschitz on a
compact box, uniformly in time. -/
lemma lipschitzOn_field (hH : IsHamiltonian H L q C) {Lc : ℝ} (hLc : 0 ≤ Lc)
    (hcL : ∀ x y s, ‖Dxc c x s - Dxc c y s‖ ≤ Lc * ‖x - y‖) (y : Euc d) (R₁ R₂ : ℝ) :
    ∃ K : NNReal, ∀ s : ℝ, LipschitzOnWith K
      (fun z : Euc d × Euc d => (-DvL H z.1 z.2, DxL H z.1 z.2 + Dxc c z.1 s))
      (Metric.closedBall y R₁ ×ˢ Metric.closedBall (0 : Euc d) R₂) := by
  have hconv : Convex ℝ (Metric.closedBall y R₁ ×ˢ Metric.closedBall (0 : Euc d) R₂) :=
    (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hcomp : IsCompact (Metric.closedBall y R₁ ×ˢ Metric.closedBall (0 : Euc d) R₂) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨K1, h1⟩ := exists_lipschitzOnWith_of_contDiff hH.contDiff_DvL hconv hcomp
  obtain ⟨K2, h2⟩ := exists_lipschitzOnWith_of_contDiff hH.contDiff_DxL hconv hcomp
  refine ⟨max K1 (K2 + Lc.toNNReal), fun s => ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
  have e1 : dist (DvL H z.1 z.2) (DvL H z'.1 z'.2) ≤ K1 * dist z z' := h1.dist_le_mul z hz z' hz'
  have e2 : dist (DxL H z.1 z.2) (DxL H z'.1 z'.2) ≤ K2 * dist z z' := h2.dist_le_mul z hz z' hz'
  have e3 : dist (Dxc c z.1 s) (Dxc c z'.1 s) ≤ Lc * dist z z' := by
    rw [dist_eq_norm]
    refine (hcL z.1 z'.1 s).trans ?_
    rw [← dist_eq_norm]
    have hf : dist z.1 z'.1 ≤ dist z z' := by rw [Prod.dist_eq]; exact le_max_left _ _
    exact mul_le_mul_of_nonneg_left hf hLc
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · simp only [dist_neg_neg]
    refine e1.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact_mod_cast le_max_left _ _
  · simp only
    calc dist (DxL H z.1 z.2 + Dxc c z.1 s) (DxL H z'.1 z'.2 + Dxc c z'.1 s)
        ≤ dist (DxL H z.1 z.2) (DxL H z'.1 z'.2) + dist (Dxc c z.1 s) (Dxc c z'.1 s) :=
          dist_add_add_le _ _ _ _
      _ ≤ (K2 + Lc) * dist z z' := by nlinarith
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        have : ((K2 + Lc.toNNReal : NNReal) : ℝ) = K2 + Lc := by
          simp [Real.coe_toNNReal _ hLc]
        rw [← this]
        exact_mod_cast le_max_right _ _

variable (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac)
  (hs : IsSmooth L c) (hH : IsHamiltonian H L q C) (hg : LipschitzWith K g) (hT : 0 < T)

include hL hc hAc hs hH hg hT in
/-- An optimal path from a differentiability point of `value 0 ·`, together with its momentum,
solves the canonical system from the initial datum `(y, D)` inside a compact box. -/
lemma optimal_solves_canonical {y D : Euc d}
    (hD : HasGradientAt (fun z => value r L c g T 0 z) D y) {ω : ℝ → Euc d}
    (hω : Admissible r T 0 ω)
    (hopt : ∀ ω' : ℝ → Euc d, Admissible r T 0 ω' →
      action L c g T 0 y ω ≤ action L c g T 0 y ω') :
    ∃ p : ℝ → Euc d, ContinuousOn p (Icc 0 T) ∧ p 0 = D ∧
      (∀ u ∈ Ico 0 T, HasDerivWithinAt (fun u => (path y 0 ω u, p u))
        (-DvL H (path y 0 ω u) (p u), DxL H (path y 0 ω u) (p u) + Dxc c (path y 0 ω u) u)
        (Ici u) u) ∧
      (∀ u ∈ Ico 0 T, (path y 0 ω u, p u) ∈
        Metric.closedBall y (speedConst r a b B (K + T * (A + Ac)) * T) ×ˢ
          Metric.closedBall (0 : Euc d) (K + T * (A + Ac))) := by
  obtain ⟨p, hpb, hDv⟩ := momentum_exists hL hc hAc hs hT hω hopt
  have hp0 := momentum_eq_of_hasGradientAt hL hc hAc hs hg hT hD hω hopt hpb hDv
  obtain ⟨hpc, hγd, hpd⟩ := canonical_system hL hc hAc hs hH hT hω hpb hDv
  have hspd := speed_bound hL hc hAc hs hg hT.le le_rfl hT.le hω hopt
  have hMv : 0 ≤ speedConst r a b B (K + T * (A + Ac)) :=
    le_trans zero_le_one (one_le_speedConst _ _ _ _ _)
  have hA0 := hL.A_nonneg
  refine ⟨p, hpc, hp0, fun u hu => (hγd u hu).prodMk (hpd u hu), fun u hu => ?_⟩
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have := norm_path_sub_le_speed (x := y) hu.1 hu.2.le hspd
    nlinarith [hu.2]
  · rw [Metric.mem_closedBall, dist_zero_right]
    have := (superdifferential hL hc hAc hs hg hu.1 hu.2 hω hopt hpb hDv).2
    have h2 : (T - u) * (A + Ac) ≤ T * (A + Ac) :=
      mul_le_mul_of_nonneg_right (by linarith [hu.1]) (by linarith)
    linarith

include hL hc hAc hs hH hg hT in
/-- **Uniqueness of the optimal path at a differentiability point.** If `x ↦ value 0 x` is
differentiable at `y` and `ω, ω'` are optimal from `(0, y)`, their paths coincide on `[0, T]`.
Here `Lc` is a Lipschitz constant of `∂ₓc` in the position, uniformly in time. -/
theorem optimal_unique_of_differentiable {Lc : ℝ} (hLc : 0 ≤ Lc)
    (hcL : ∀ x y s, ‖Dxc c x s - Dxc c y s‖ ≤ Lc * ‖x - y‖) {y D : Euc d}
    (hD : HasGradientAt (fun z => value r L c g T 0 z) D y) {ω ω' : ℝ → Euc d}
    (hω : Admissible r T 0 ω)
    (hopt : ∀ ω'' : ℝ → Euc d, Admissible r T 0 ω'' →
      action L c g T 0 y ω ≤ action L c g T 0 y ω'')
    (hω' : Admissible r T 0 ω')
    (hopt' : ∀ ω'' : ℝ → Euc d, Admissible r T 0 ω'' →
      action L c g T 0 y ω' ≤ action L c g T 0 y ω'') :
    ∀ u ∈ Icc 0 T, path y 0 ω u = path y 0 ω' u := by
  obtain ⟨p, hpc, hp0, hd, hbox⟩ := optimal_solves_canonical hL hc hAc hs hH hg hT hD hω hopt
  obtain ⟨p', hpc', hp0', hd', hbox'⟩ :=
    optimal_solves_canonical hL hc hAc hs hH hg hT hD hω' hopt'
  obtain ⟨K1, hK1⟩ := lipschitzOn_field (c := c) hH hLc hcL y
    (speedConst r a b B (K + T * (A + Ac)) * T) (K + T * (A + Ac))
  have hr := hL.one_lt
  have := ODE_solution_unique_of_mem_Icc_right (a := 0) (b := T)
    (v := fun s z => (-DvL H z.1 z.2, DxL H z.1 z.2 + Dxc c z.1 s))
    (s := fun _ => Metric.closedBall y (speedConst r a b B (K + T * (A + Ac)) * T) ×ˢ
      Metric.closedBall (0 : Euc d) (K + T * (A + Ac))) (K := K1)
    (f := fun u => (path y 0 ω u, p u)) (g := fun u => (path y 0 ω' u, p' u))
    (fun u _ => hK1 u) ((continuousOn_path_Icc hr hT.le hω y).prodMk hpc) hd hbox
    ((continuousOn_path_Icc hr hT.le hω' y).prodMk hpc') hd' hbox'
    (by simp [path_self, hp0, hp0'])
  intro u hu
  exact congrArg Prod.fst (this hu)

include hL hc hAc hs hH hg hT in
/-- **Almost every initial point has a unique optimal path.** -/
theorem ae_unique_optimal {Lc : ℝ} (hLc : 0 ≤ Lc)
    (hcL : ∀ x y s, ‖Dxc c x s - Dxc c y s‖ ≤ Lc * ‖x - y‖) :
    ∀ᵐ y : Euc d, ∀ ω ω' : ℝ → Euc d, Admissible r T 0 ω →
      (∀ ω'' : ℝ → Euc d, Admissible r T 0 ω'' →
        action L c g T 0 y ω ≤ action L c g T 0 y ω'') → Admissible r T 0 ω' →
      (∀ ω'' : ℝ → Euc d, Admissible r T 0 ω'' →
        action L c g T 0 y ω' ≤ action L c g T 0 y ω'') →
      ∀ u ∈ Icc 0 T, path y 0 ω u = path y 0 ω' u := by
  have hA0 := hL.A_nonneg
  have hΛ : 0 ≤ (T - 0) * (A + Ac) + K := by
    have := K.2
    have : 0 ≤ (T - 0) * (A + Ac) := by
      have : 0 ≤ T - 0 := by linarith
      positivity
    linarith
  have hlip : LipschitzWith (((T - 0) * (A + Ac) + K).toNNReal) (value r L c g T 0) := by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    have := value_lipschitz_x hL hc hg hT.le x' (x - x')
    rw [add_sub_cancel, ← norm_neg (x - x'), neg_sub] at this
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hΛ]
    rw [norm_sub_rev] at this
    exact this
  filter_upwards [hlip.ae_differentiableAt (μ := volume)] with y hy ω ω' h1 h2 h3 h4
  exact optimal_unique_of_differentiable hL hc hAc hs hH hg hT hLc hcL hy.hasGradientAt h1 h2 h3 h4

end Uniqueness


end PDEBase.Control

end
