/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.SignedDistanceBall

/-!
# The compact collar of a `C²` domain

For a `C²` domain `Ω` (see `IsC2Domain`) in a nontrivial finite-dimensional real inner product
space, with `d = signedDist Ω`:

* `IsC2Domain.isCompact_frontier`, `IsC2Domain.frontier_nonempty`: the frontier is compact, and
  nonempty when `Ω` is nonempty (this needs `Nontrivial E`: in the zero space `Ω = univ` is
  bounded with empty frontier).
* `C2Collar Ω δ U`: bundled data, `d` is `C²` on the open set `U` which contains the compact collar
  `{x | |d x| ≤ δ}`.  `IsC2Domain.exists_collar` produces it.
* `C2Collar.isCompact_collar`, `C2Collar.exists_hessian_bound`: the collar is compact and the
  derivative of `gradient d` is bounded on it.
* `contDiffOn_gradient`, `inner_fderiv_gradient`: regularity and symmetry of the Hessian.
-/

namespace AnalysisBase.Domains

open Set Metric Filter Topology

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E}

/-- `|d x|` is the distance to the frontier. -/
theorem abs_signedDist (Ω : Set E) (x : E) : |signedDist Ω x| = infDist x (frontier Ω) := by
  unfold signedDist
  split_ifs
  · exact abs_of_nonneg infDist_nonneg
  · rw [abs_neg]; exact abs_of_nonneg infDist_nonneg

/-- The gradient of a `C²` function on an open set is `C¹` there. -/
theorem contDiffOn_gradient {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (gradient f) U := by
  have h : ContDiffOn ℝ 1 (fun y => fderiv ℝ f y) U := hf.fderiv_of_isOpen hU (by norm_num)
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn h

/-- `gradient f` is differentiable at points of the open set where `f` is `C²`. -/
theorem differentiableAt_gradient {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U) : DifferentiableAt ℝ (gradient f) x :=
  ((contDiffOn_gradient hU hf).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)

/-- The Hessian of `f` in terms of `gradient f`: `⟪D(∇f) v, w⟫ = D²f v w`. -/
theorem inner_fderiv_gradient {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U) (v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have h1 : ContDiffOn ℝ 1 (fun y => fderiv ℝ f y) U := hf.fderiv_of_isOpen hU (by norm_num)
  have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y) x :=
    (h1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have h3 := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
    h2.hasFDerivAt
  have h4 : gradient f = fun y => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y) := rfl
  have h5 : fderiv ℝ (gradient f) x = _ := h3.fderiv
  rw [h5]
  simp [InnerProductSpace.toDual_symm_apply]

/-- Symmetry of the Hessian of a `C²` function. -/
theorem inner_fderiv_gradient_symm {f : E → ℝ} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U) (v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = inner ℝ (fderiv ℝ (gradient f) x w) v := by
  rw [inner_fderiv_gradient hU hf hx, inner_fderiv_gradient hU hf hx]
  exact ((hf.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)) v w

section Compact

/-- The frontier of a `C²` domain is compact. -/
theorem IsC2Domain.isCompact_frontier (h : IsC2Domain Ω) : IsCompact (frontier Ω) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_frontier
    (h.2.1.closure.subset frontier_subset_closure)

variable [Nontrivial E]

/-- The frontier of a nonempty `C²` domain is nonempty. -/
theorem IsC2Domain.frontier_nonempty (h : IsC2Domain Ω) (hne : Ω.Nonempty) :
    (frontier Ω).Nonempty :=
  frontier_nonempty_of_ne_univ hne fun hu =>
    NormedSpace.unbounded_univ ℝ E (hu ▸ h.2.1)

/-- Bundled data for a `C²` collar: `Ω` is open with compact nonempty frontier, `d = signedDist Ω`
is `C²` on the open set `U`, and `U` contains the compact collar `{|d| ≤ δ}`. -/
structure C2Collar (Ω : Set E) (δ : ℝ) (U : Set E) : Prop where
  delta_pos : 0 < δ
  isOpen_domain : IsOpen Ω
  isCompact_frontier : IsCompact (frontier Ω)
  frontier_nonempty : (frontier Ω).Nonempty
  isOpen : IsOpen U
  collar_subset : {x | |signedDist Ω x| ≤ δ} ⊆ U
  contDiffOn : ContDiffOn ℝ 2 (signedDist Ω) U

/-- **Compact collar.**  A nonempty `C²` domain has a collar `{|d| ≤ δ}` inside an open set on
which `d` is `C²`. -/
theorem IsC2Domain.exists_collar (h : IsC2Domain Ω) (hne : Ω.Nonempty) :
    ∃ (δ : ℝ) (U : Set E), C2Collar Ω δ U := by
  obtain ⟨U, hU, hKU, hd⟩ := h.2.2
  have hK := h.isCompact_frontier
  have hF := h.frontier_nonempty hne
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨δ, U, ⟨hδ, h.1, hK, hF, hU, fun x hx => hsub ?_, hd⟩⟩
  obtain ⟨y, hy, hxy⟩ := hK.exists_infDist_eq_dist hF x
  refine mem_cthickening_of_dist_le x y δ _ hy ?_
  rw [← hxy, ← abs_signedDist]
  exact hx

variable {δ : ℝ} {U : Set E}

/-- The collar is compact. -/
theorem C2Collar.isCompact_collar (h : C2Collar Ω δ U) :
    IsCompact {x | |signedDist Ω x| ≤ δ} := by
  have hc : Continuous (signedDist Ω) := (signedDist_lipschitz Ω).continuous
  refine (h.isCompact_frontier.cthickening (r := δ)).of_isClosed_subset
    (isClosed_le hc.abs continuous_const) fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := h.isCompact_frontier.exists_infDist_eq_dist h.frontier_nonempty x
  refine mem_cthickening_of_dist_le x y δ _ hy ?_
  rw [← hxy, ← abs_signedDist]
  exact hx

/-- `d` is `C²` on the open collar `{|d| < δ}`, which is open. -/
theorem C2Collar.contDiffOn_open_collar (h : C2Collar Ω δ U) :
    IsOpen {x | |signedDist Ω x| < δ} ∧
      ContDiffOn ℝ 2 (signedDist Ω) {x | |signedDist Ω x| < δ} :=
  ⟨isOpen_lt ((signedDist_lipschitz Ω).continuous.abs) continuous_const,
    h.contDiffOn.mono fun x hx => h.collar_subset (le_of_lt (show |signedDist Ω x| < δ from hx))⟩

/-- **Hessian bound.**  The derivative of `∇d` is bounded on the collar. -/
theorem C2Collar.exists_hessian_bound (h : C2Collar Ω δ U) :
    ∃ M : ℝ, ∀ x, |signedDist Ω x| ≤ δ → ‖fderiv ℝ (gradient (signedDist Ω)) x‖ ≤ M := by
  have hcont : ContinuousOn (fderiv ℝ (gradient (signedDist Ω))) U :=
    (contDiffOn_gradient h.isOpen h.contDiffOn).continuousOn_fderiv_of_isOpen h.isOpen le_rfl
  obtain ⟨M, hM⟩ := h.isCompact_collar.exists_bound_of_continuousOn
    (hcont.mono h.collar_subset)
  exact ⟨M, fun x hx => hM x hx⟩

end Compact

end AnalysisBase.Domains
