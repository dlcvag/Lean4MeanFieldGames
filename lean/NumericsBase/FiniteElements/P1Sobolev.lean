/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import NumericsBase.FiniteElements.MeshNestedP0
import AnalysisBase.Sobolev.TorusCube

/-!
# Continuous piecewise-affine functions are Sobolev

Let `T : Mesh d` be a periodic simplicial mesh and `Mesh.IsP1 T u Du` the paper's `V¹`: `u` is
continuous and integer-periodic on `ℝ^d` and affine on each cell, with slope `Du` almost
everywhere (see `MeshNestedP0.lean`). This file proves:

* `Mesh.IsP1.lipschitzWith`: `u` is Lipschitz on `ℝ^d` (a segment meets finitely many convex
  cells, and `u` has a pointwise Lipschitz bound at each point, by local finiteness of the
  translated cells);
* `Mesh.IsP1.hasFDerivAt_of_mem_interior`: on the interior of each cell, `u` is differentiable
  with gradient the slope; `Mesh.IsP1.ae_hasFDerivAt`: `u` is differentiable at almost every point
  of the cube with gradient `Du`;
* `Mesh.IsP1.integral_mul_eq_neg_integral_mul_fderiv`: the cube integration by parts
  `∫ Du_i φ = - ∫ u ∂_i φ` against every `C¹` integer-periodic `φ`, proved by difference quotients
  (the translated integral of a periodic function equals the integral);
* `Mesh.IsP1.hasWeakDeriv`, `Mesh.IsP1.exists_w1p`: `u` is, for every `p ≥ 1` including `p = ∞`,
  the value of an element of the torus Sobolev space `W1p d p`, with gradient the cellwise slope.

The route is the plan's alternative to Rademacher: the weak gradient is identified by dominated
convergence of difference quotients, using only the pointwise differentiability in cell interiors.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ContDiff

namespace NumericsBase.FiniteElements

noncomputable section

/-- The gradient of an affine function with slope `a`, as a continuous linear map on `ℝ^d`:
`v ↦ ∑ j, a j * v j`. -/
def gradCLM {d : ℕ} (a : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ j, a j • (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ)

theorem gradCLM_apply {d : ℕ} (a v : Fin d → ℝ) : gradCLM a v = dotProduct a v := by
  simp [gradCLM, dotProduct]

/-- The translate of the cell `T.cell i` by the integer vector `k`. -/
def Mesh.tcell {d : ℕ} (T : Mesh d) (i : Fin T.card) (k : Fin d → ℤ) : Set (Fin d → ℝ) :=
  {x | x - (fun j => (k j : ℝ)) ∈ T.cell i}

section Lipschitz

variable {d : ℕ} {T : Mesh d} {u : (Fin d → ℝ) → ℝ} {Du : (Fin d → ℝ) → (Fin d → ℝ)}

theorem Mesh.isClosed_tcell (T : Mesh d) (i : Fin T.card) (k : Fin d → ℤ) :
    IsClosed (T.tcell i k) :=
  (T.isCompact_cell i).isClosed.preimage (continuous_id.sub continuous_const)

/-- The translated cells cover `ℝ^d`. -/
theorem Mesh.exists_mem_tcell (T : Mesh d) (x : Fin d → ℝ) :
    ∃ (i : Fin T.card) (k : Fin d → ℤ), x ∈ T.tcell i k := by
  have hx : x - (fun j => ((⌊x j⌋ : ℤ) : ℝ)) ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    constructor
    · intro j
      exact sub_nonneg.2 (Int.floor_le _)
    · intro j
      have := Int.fract_lt_one (x j)
      rw [Int.fract] at this
      exact this.le
  rw [← T.cover] at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  exact ⟨i, fun j => ⌊x j⌋, hi⟩

/-- Only finitely many translated cells meet a ball of radius one. -/
theorem Mesh.finite_tcell_meets (T : Mesh d) (x₀ : Fin d → ℝ) :
    {p : Fin T.card × (Fin d → ℤ) |
      (T.tcell p.1 p.2 ∩ Metric.ball x₀ 1).Nonempty}.Finite := by
  have hfin : (Set.pi Set.univ fun j : Fin d => Set.Icc (⌊x₀ j - 2⌋) (⌈x₀ j + 1⌉)).Finite :=
    Set.Finite.pi (fun j => Set.finite_Icc _ _)
  refine (Set.finite_univ.prod hfin).subset ?_
  rintro ⟨i, k⟩ ⟨y, hy, hyb⟩
  refine ⟨Set.mem_univ _, ?_⟩
  intro j _
  have hyk := T.cell_subset_Icc i hy
  have h0 : 0 ≤ y j - (k j : ℝ) := hyk.1 j
  have h1 : y j - (k j : ℝ) ≤ 1 := hyk.2 j
  have hd : |y j - x₀ j| < 1 := by
    have := (dist_pi_lt_iff one_pos).1 hyb j
    simpa [Real.dist_eq] using this
  rw [abs_lt] at hd
  constructor
  · rw [Int.floor_le_iff]
    linarith
  · rw [Int.le_ceil_iff]
    linarith

/-- Slopes and shifts of the cellwise affine functions. -/
theorem Mesh.IsP1.exists_slopes (h : T.IsP1 u Du) :
    ∃ (a : Fin T.card → Fin d → ℝ) (b : Fin T.card → ℝ),
      (∀ i, ∀ x ∈ T.cell i, u x = dotProduct (a i) x + b i) ∧
      ∀ i, ∀ᵐ x ∂cubeMeasure d, x ∈ T.cell i → Du x = a i := by
  choose a b h1 h2 using h.affine
  exact ⟨a, b, h1, h2⟩

theorem abs_dotProduct_le {d : ℕ} (a v : Fin d → ℝ) :
    |dotProduct a v| ≤ (∑ j, |a j|) * ‖v‖ := by
  rw [dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j) (abs_nonneg _)

/-- A pointwise Lipschitz bound at every point: this is where local finiteness of the translated
cells is used. -/
theorem Mesh.IsP1.exists_eventually_abs_sub_le (h : T.IsP1 u Du) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x₀, ∀ᶠ x in 𝓝 x₀, |u x - u x₀| ≤ L * ‖x - x₀‖ := by
  obtain ⟨a, b, ha, -⟩ := h.exists_slopes
  refine ⟨∑ i, ∑ j, |a i j|, by positivity, fun x₀ => ?_⟩
  have hS := T.finite_tcell_meets x₀
  let P : Set (Fin T.card × (Fin d → ℤ)) :=
    {p | (T.tcell p.1 p.2 ∩ Metric.ball x₀ 1).Nonempty ∧ x₀ ∉ T.tcell p.1 p.2}
  have hP : P.Finite := hS.subset fun p hp => hp.1
  let B : Set (Fin d → ℝ) := ⋃ p ∈ P, T.tcell p.1 p.2
  have hBc : IsClosed B := hP.isClosed_biUnion fun p _ => T.isClosed_tcell p.1 p.2
  have hx0B : x₀ ∉ B := by
    simp only [B, Set.mem_iUnion, not_exists]
    intro p hp
    exact fun hx => hp.2 hx
  have hN : Metric.ball x₀ 1 ∩ Bᶜ ∈ 𝓝 x₀ :=
    inter_mem (Metric.ball_mem_nhds _ one_pos) (hBc.isOpen_compl.mem_nhds hx0B)
  filter_upwards [hN] with x hxN
  obtain ⟨hxb, hxB⟩ := hxN
  obtain ⟨i, k, hxi⟩ := T.exists_mem_tcell x
  have hx0 : x₀ ∈ T.tcell i k := by
    by_contra hn
    exact hxB (Set.mem_iUnion₂.2 ⟨(i, k), ⟨⟨x, hxi, hxb⟩, hn⟩, hxi⟩)
  have hu : ∀ y ∈ T.tcell i k,
      u y = dotProduct (a i) (y - fun j => (k j : ℝ)) + b i := by
    intro y hy
    have hper := h.periodic k (y - fun j => (k j : ℝ))
    rw [sub_add_cancel] at hper
    rw [hper]
    exact ha i _ hy
  have hdiff : u x - u x₀ = dotProduct (a i) (x - x₀) := by
    rw [hu x hxi, hu x₀ hx0, add_sub_add_right_eq_sub, ← dotProduct_sub, sub_sub_sub_cancel_right]
  rw [hdiff]
  refine (abs_dotProduct_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, |a i j|)
    (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
  exact le_rfl

/-- A continuous function of one variable with a local Lipschitz bound at every point of `[0,1]`
satisfies that bound between `0` and `1`. -/
theorem abs_sub_le_of_eventually_abs_sub_le {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ}
    (h : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ t in 𝓝 t₀, |g t - g t₀| ≤ M * |t - t₀|) :
    |g 1 - g 0| ≤ M := by
  have hs : IsClosed {t : ℝ | |g t - g 0| ≤ M * t} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have := (hs.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt (a := 0) (b := 1)
    (by simp) zero_le_one ?_
  · simpa using this
  · rintro x ⟨hx, hx0, hx1⟩
    have hev := (h x ⟨hx0, hx1.le⟩).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi x))
    obtain ⟨t, ht, htx⟩ := (hev.and (Ioc_mem_nhdsGT hx1)).exists
    refine ⟨t, ?_, htx⟩
    have hxt : |t - x| = t - x := abs_of_pos (sub_pos.2 htx.1)
    rw [hxt] at ht
    have hx' : |g x - g 0| ≤ M * x := hx
    have : |g t - g 0| ≤ |g t - g x| + |g x - g 0| := abs_sub_le _ _ _
    change |g t - g 0| ≤ M * t
    linarith

/-- **A continuous periodic piecewise-affine function is Lipschitz** (plan item I5). -/
theorem Mesh.IsP1.exists_lipschitzWith (h : T.IsP1 u Du) :
    ∃ L : ℝ≥0, LipschitzWith L u := by
  obtain ⟨L, hL0, hL⟩ := h.exists_eventually_abs_sub_le
  refine ⟨⟨L, hL0⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (u x) (u y) ≤ L * dist x y
  let g : ℝ → ℝ := fun t => u (y + t • (x - y))
  have hgc : Continuous g := h.continuous.comp (by fun_prop)
  have hloc : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
      ∀ᶠ t in 𝓝 t₀, |g t - g t₀| ≤ (L * ‖x - y‖) * |t - t₀| := by
    intro t₀ _
    have hc : Continuous fun t : ℝ => y + t • (x - y) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (hL (y + t₀ • (x - y)))] with t ht
    refine ht.trans (le_of_eq ?_)
    have : y + t • (x - y) - (y + t₀ • (x - y)) = (t - t₀) • (x - y) := by
      rw [sub_smul]; abel
    rw [this, norm_smul, Real.norm_eq_abs]
    ring
  have := abs_sub_le_of_eventually_abs_sub_le hgc hloc
  simp only [g, one_smul, zero_smul, add_zero, add_sub_cancel] at this
  simpa [Real.dist_eq, dist_eq_norm, abs_sub_comm, mul_comm] using this

/-- Lipschitz with a chosen constant. -/
theorem Mesh.IsP1.lipschitzWith (h : T.IsP1 u Du) : ∃ L : ℝ≥0, LipschitzWith L u :=
  h.exists_lipschitzWith

end Lipschitz

section Deriv

variable {d : ℕ} {T : Mesh d} {u : (Fin d → ℝ) → ℝ} {Du : (Fin d → ℝ) → (Fin d → ℝ)}

/-- **Differentiability in each cell interior**: `u` is differentiable at every interior point of
the cell `T.cell i`, with derivative the slope `a`, and `Du = a` almost everywhere on the cell. -/
theorem Mesh.IsP1.hasFDerivAt_of_mem_interior (h : T.IsP1 u Du) (i : Fin T.card) :
    ∃ a : Fin d → ℝ, (∀ᵐ x ∂cubeMeasure d, x ∈ T.cell i → Du x = a) ∧
      ∀ x ∈ interior (T.cell i), HasFDerivAt u (gradCLM a) x := by
  obtain ⟨a, b, ha, hDu⟩ := h.exists_slopes
  refine ⟨a i, hDu i, fun x hx => ?_⟩
  have hev : (fun z => gradCLM (a i) z + b i) =ᶠ[𝓝 x] u := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with z hz
    rw [ha i z hz, gradCLM_apply]
  exact ((gradCLM (a i)).hasFDerivAt.add_const (b i)).congr_of_eventuallyEq hev.symm

/-- `u` is differentiable at almost every point of the cube, with derivative the cellwise slope
`Du`. -/
theorem Mesh.IsP1.ae_hasFDerivAt (h : T.IsP1 u Du) :
    ∀ᵐ x ∂cubeMeasure d, HasFDerivAt u (gradCLM (Du x)) x := by
  choose a hDu hD using fun i => h.hasFDerivAt_of_mem_interior i
  have hall : ∀ᵐ x ∂cubeMeasure d, ∀ i, x ∈ T.cell i → Du x = a i := ae_all_iff.2 hDu
  filter_upwards [T.ae_cube_exists_cell, hall] with x hx hx'
  obtain ⟨i, hi, -⟩ := hx
  rw [hx' i (interior_subset hi)]
  exact hD i x hi

/-- `Du` is piecewise constant in each coordinate. -/
theorem Mesh.IsP1.isP0_gradient (h : T.IsP1 u Du) (j : Fin d) :
    T.IsP0 (fun x => Du x j) := by
  obtain ⟨a, b, -, hDu⟩ := h.exists_slopes
  intro i
  refine ⟨a i j, ?_⟩
  filter_upwards [hDu i] with x hx hxc
  rw [hx hxc]

theorem Mesh.IsP1.memLp_gradient (h : T.IsP1 u Du) (j : Fin d) (p : ℝ≥0∞) :
    MemLp (fun x => Du x j) p (cubeMeasure d) :=
  (h.isP0_gradient j).memLp p

theorem Mesh.IsP1.memLp (h : T.IsP1 u Du) (p : ℝ≥0∞) : MemLp u p (cubeMeasure d) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).exists_bound_of_continuousOn
    h.continuous.continuousOn
  refine (memLp_top_of_bound h.continuous.aestronglyMeasurable C ?_).mono_exponent le_top
  rw [cubeMeasure_eq_Icc]
  exact (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hC)

theorem Mesh.IsP1.integrable (h : T.IsP1 u Du) : Integrable u (cubeMeasure d) :=
  memLp_one_iff_integrable.1 (h.memLp 1)

end Deriv

section Integral

variable {d : ℕ}

theorem integrable_cube_of_continuous {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (cubeMeasure d) := by
  rw [cubeMeasure_eq_Icc]
  exact hf.integrableOn_Icc

/-- The integral over the cube of an integer-periodic function is invariant under translation. -/
theorem integral_cube_add_eq {F : (Fin d → ℝ) → ℝ}
    (hF : ∀ (k : Fin d → ℤ) x, F (x + fun i => (k i : ℝ)) = F x) (v : Fin d → ℝ) :
    ∫ x, F (x + v) ∂cubeMeasure d = ∫ x, F x ∂cubeMeasure d := by
  have hG : ∀ (k : Fin d → ℤ) x, (fun y => F (y + v)) (x + fun i => (k i : ℝ)) =
      (fun y => F (y + v)) x := by
    intro k x
    simp only
    rw [add_right_comm]
    exact hF k (x + v)
  have h1 := AnalysisBase.Domains.cubeToTorus_integral (d := d) (fun y => F (y + v))
  have h2 := AnalysisBase.Domains.cubeToTorus_integral (d := d) F
  refine h1.symm.trans (Eq.trans ?_ h2)
  have hfun : AnalysisBase.Domains.cubeToTorus (fun y => F (y + v)) = fun y =>
      AnalysisBase.Domains.cubeToTorus F
        (y + AnalysisBase.Domains.torusQuotient d (WithLp.toLp 2 v)) := by
    funext y
    obtain ⟨x, rfl⟩ : ∃ x : Fin d → ℝ,
        AnalysisBase.Domains.torusQuotient d (WithLp.toLp 2 x) = y := by
      refine ⟨WithLp.ofLp (AnalysisBase.Domains.torusSection d y), ?_⟩
      rw [WithLp.toLp_ofLp]
      exact (AnalysisBase.Domains.cellEquiv d).symm_apply_apply y
    have hq : AnalysisBase.Domains.torusQuotient d (WithLp.toLp 2 x) +
        AnalysisBase.Domains.torusQuotient d (WithLp.toLp 2 v) =
        AnalysisBase.Domains.torusQuotient d (WithLp.toLp 2 (x + v)) := by
      funext i
      exact (AddCircle.coe_add (1 : ℝ) (x i) (v i)).symm
    rw [hq, AnalysisBase.Domains.cubeToTorus_lift _ hG x,
      AnalysisBase.Domains.cubeToTorus_lift F hF (x + v)]
  rw [hfun]
  exact integral_add_right_eq_self (fun y => AnalysisBase.Domains.cubeToTorus F y) _

/-- The directional difference quotient of a function differentiable at `x`. -/
theorem hasDerivAt_comp_line {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) →L[ℝ] ℝ}
    {x : Fin d → ℝ} (hf : HasFDerivAt f f' x) (v : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (f' v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : HasFDerivAt f f' (x + (0 : ℝ) • v) := by simpa using hf
  exact h0.comp_hasDerivAt 0 hline

theorem tendsto_slope_line {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) →L[ℝ] ℝ}
    {x : Fin d → ℝ} (hf : HasFDerivAt f f' x) (v : Fin d → ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ * (f (x + t • v) - f x)) (𝓝[≠] 0) (𝓝 (f' v)) := by
  have := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_comp_line hf v)
  simpa [smul_eq_mul] using this

theorem norm_single_le_one (i : Fin d) : ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases hj : j = i <;> simp [hj]

end Integral

section Weak

variable {d : ℕ} {T : Mesh d} {u : (Fin d → ℝ) → ℝ} {Du : (Fin d → ℝ) → (Fin d → ℝ)}

/-- **The cellwise gradient is the weak gradient** (cube form, plan item I5): for every `C¹`
integer-periodic `φ`, `∫_cube Du_i φ = - ∫_cube u ∂_i φ`. The proof takes difference quotients:
`(u(· + t e_i) - u)/t → Du_i` almost everywhere (differentiability in the cell interiors), boundedly
(Lipschitz), and the translated integral of a periodic function equals the integral. -/
theorem Mesh.IsP1.integral_mul_eq_neg_integral_mul_fderiv (h : T.IsP1 u Du) (i : Fin d)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hper : ∀ (k : Fin d → ℤ) x, φ (x + fun j => (k j : ℝ)) = φ x) :
    ∫ x, Du x i * φ x ∂cubeMeasure d =
      -∫ x, u x * fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i) ∂cubeMeasure d := by
  set μ := cubeMeasure d with hμ
  set e : Fin d → ℝ := Pi.single i 1 with he
  have hbe : Pi.basisFun ℝ (Fin d) i = e := by simp [he]
  rw [hbe]
  have hu := h.continuous
  have hφc : Continuous φ := hφ.continuous
  have hφd : ∀ x, DifferentiableAt ℝ φ x := fun x => hφ.differentiable one_ne_zero x
  have hdφ : Continuous fun x => fderiv ℝ φ x := hφ.continuous_fderiv one_ne_zero
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    rw [hμ, cubeMeasure_eq_Icc]
    exact ae_restrict_mem measurableSet_Icc
  obtain ⟨L, hL⟩ := h.exists_lipschitzWith
  obtain ⟨Cφ, hCφ⟩ := (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφc.continuousOn
  obtain ⟨Cu, hCu⟩ := (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hu.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : Fin d → ℝ)) (b := 2)).exists_bound_of_continuousOn
    hdφ.continuousOn
  have he1 := norm_single_le_one (d := d) i
  rw [← he] at he1
  -- the two difference quotients
  let w : Fin d → ℝ := -e
  let F : ℝ → (Fin d → ℝ) → ℝ := fun t x => t⁻¹ * (u (x + t • e) - u x) * φ x
  let G : ℝ → (Fin d → ℝ) → ℝ := fun t x => u x * (t⁻¹ * (φ (x + t • w) - φ x))
  have hFG : ∀ t : ℝ, t ≠ 0 → ∫ x, F t x ∂μ = ∫ x, G t x ∂μ := by
    intro t ht
    have hFper : ∀ (k : Fin d → ℤ) x, (fun x => u x * φ (x + t • w))
        (x + fun j => (k j : ℝ)) = (fun x => u x * φ (x + t • w)) x := by
      intro k x
      simp only
      rw [h.periodic k x, add_right_comm, hper k (x + t • w)]
    have key : ∫ x, u (x + t • e) * φ x ∂μ = ∫ x, u x * φ (x + t • w) ∂μ := by
      have := integral_cube_add_eq (F := fun x => u x * φ (x + t • w)) hFper (t • e)
      rw [← this]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [w, smul_neg, add_assoc, add_neg_cancel, add_zero]
    have i1 : Integrable (fun x => u (x + t • e) * φ x) μ :=
      integrable_cube_of_continuous (by fun_prop)
    have i2 : Integrable (fun x => u x * φ x) μ := integrable_cube_of_continuous (by fun_prop)
    have i3 : Integrable (fun x => u x * φ (x + t • w)) μ :=
      integrable_cube_of_continuous (by fun_prop)
    have e1 : ∀ x, F t x = t⁻¹ * (u (x + t • e) * φ x - u x * φ x) := fun x => by
      simp only [F]; ring
    have e2 : ∀ x, G t x = t⁻¹ * (u x * φ (x + t • w) - u x * φ x) := fun x => by
      simp only [G]; ring
    simp_rw [e1, e2]
    rw [integral_const_mul, integral_const_mul, integral_sub i1 i2, integral_sub i3 i2, key]
  -- limit of `∫ F t`
  have hF : Tendsto (fun t => ∫ x, F t x ∂μ) (𝓝[≠] 0) (𝓝 (∫ x, Du x i * φ x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (L : ℝ) * Cφ) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun t => (by fun_prop : Continuous (F t)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hae] with x hx
      have ht' : t ≠ 0 := ht
      have h1 := hL.dist_le_mul (x + t • e) x
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h1
      have h2 := hCφ x hx
      have hpos : 0 < |t| := abs_pos.2 ht'
      have hq : |t|⁻¹ * |u (x + t • e) - u x| ≤ L := by
        rw [inv_mul_le_iff₀ hpos]
        calc |u (x + t • e) - u x| ≤ (L : ℝ) * (|t| * ‖e‖) := h1
          _ ≤ (L : ℝ) * (|t| * 1) := by gcongr
          _ = |t| * L := by ring
      have hn : ‖F t x‖ = |t|⁻¹ * |u (x + t • e) - u x| * ‖φ x‖ := by
        simp only [F, norm_mul, norm_inv]
        rw [Real.norm_eq_abs t, Real.norm_eq_abs (u (x + t • e) - u x)]
      change ‖F t x‖ ≤ (L : ℝ) * Cφ
      rw [hn]
      exact mul_le_mul hq h2 (norm_nonneg _) L.coe_nonneg
    · filter_upwards [h.ae_hasFDerivAt] with x hx
      have := (tendsto_slope_line hx e).mul_const (φ x)
      have hg : gradCLM (Du x) e = Du x i := by
        simp [gradCLM_apply, dotProduct, he, Pi.single_apply]
      rw [hg] at this
      exact this
  -- limit of `∫ G t`
  have hG : Tendsto (fun t => ∫ x, G t x ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ x, u x * fderiv ℝ φ x w ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => Cu * M) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun t => (by fun_prop : Continuous (G t)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with t ht ht1
      filter_upwards [hae] with x hx
      have ht' : t ≠ 0 := ht
      have ht1' : |t| < 1 := by simpa using ht1
      have hpos : 0 < |t| := abs_pos.2 ht'
      have hw1 : ‖w‖ ≤ 1 := by simpa [w] using he1
      have hv : ‖t • w‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs]
        nlinarith [norm_nonneg w]
      have hvj : ∀ j, |(t • w) j| ≤ 1 := fun j => by
        have := (norm_le_pi_norm (t • w) j).trans hv
        simpa using this
      have hx0 : ∀ j, 0 ≤ x j := fun j => hx.1 j
      have hx1 : ∀ j, x j ≤ 1 := fun j => hx.2 j
      have hxK : x ∈ Set.Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => 2) := by
        refine ⟨fun j => ?_, fun j => ?_⟩
        · change (-1 : ℝ) ≤ x j
          linarith [hx0 j]
        · change x j ≤ 2
          linarith [hx1 j]
      have hmem : x + t • w ∈ Set.Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => 2) := by
        refine ⟨fun j => ?_, fun j => ?_⟩
        · change (-1 : ℝ) ≤ x j + (t • w) j
          linarith [hx0 j, (abs_le.1 (hvj j)).1]
        · change x j + (t • w) j ≤ 2
          linarith [hx1 j, (abs_le.1 (hvj j)).2]
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hxK)
      have hmv := (convex_Icc (fun _ : Fin d => (-1 : ℝ))
        (fun _ => 2)).norm_image_sub_le_of_norm_fderiv_le (f := φ)
        (fun z _ => hφd z) (fun z hz => hM z hz) hxK hmem
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hmv
      have hq : |t|⁻¹ * ‖φ (x + t • w) - φ x‖ ≤ M := by
        rw [inv_mul_le_iff₀ hpos]
        calc ‖φ (x + t • w) - φ x‖ ≤ M * (|t| * ‖w‖) := hmv
          _ ≤ M * (|t| * 1) := by gcongr
          _ = |t| * M := by ring
      have hCu0 : 0 ≤ Cu := (norm_nonneg _).trans (hCu x hx)
      have hn : ‖G t x‖ = ‖u x‖ * (|t|⁻¹ * ‖φ (x + t • w) - φ x‖) := by
        simp only [G, norm_mul, norm_inv]
        rw [Real.norm_eq_abs t]
      change ‖G t x‖ ≤ Cu * M
      rw [hn]
      exact mul_le_mul (hCu x hx) hq (by positivity) hCu0
    · filter_upwards with x
      have hd := tendsto_slope_line (hφd x).hasFDerivAt w
      exact hd.const_mul (u x)
  have hFG' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∫ x, G t x ∂μ = ∫ x, F t x ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with t ht using (hFG t ht).symm
  have hlim := tendsto_nhds_unique hF (hG.congr' hFG')
  rw [hlim]
  simp only [w, map_neg, mul_neg, integral_neg]

/-- The cube weak-derivative equation against `C^∞` integer-periodic tests, in the exact form used
by `AnalysisBase.Sobolev.Torus.exists_w1p_of_cube`. -/
theorem Mesh.IsP1.weak_deriv (h : T.IsP1 u Du) (i : Fin d) :
    MemLp (fun x => Du x i) 1 (cubeMeasure d) ∧
      ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) φ →
        (∀ (k : Fin d → ℤ) x, φ (x + fun j => (k j : ℝ)) = φ x) →
        (∫ x, Du x i * φ x ∂cubeMeasure d) =
          -(∫ x, u x * fderiv ℝ φ x (Pi.basisFun ℝ (Fin d) i) ∂cubeMeasure d) :=
  ⟨h.memLp_gradient i 1, fun _ hφ hper =>
    h.integral_mul_eq_neg_integral_mul_fderiv i (hφ.of_le (by exact_mod_cast le_top)) hper⟩

/-- **`V¹` functions are Sobolev** (plan item I5): for every `p ≥ 1`, including `p = ∞`, a
continuous periodic piecewise-affine function is the value of an element of the torus Sobolev
space `W1p d p`, whose coordinate gradients are the cellwise slopes `Du`. -/
theorem Mesh.IsP1.exists_w1p {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : T.IsP1 u Du) :
    ∃ U : AnalysisBase.Sobolev.Torus.W1p d p,
      AnalysisBase.Sobolev.Torus.value U =ᵐ[AnalysisBase.Domains.torusMeasure d]
          AnalysisBase.Domains.cubeToTorus u ∧
        ∀ i, AnalysisBase.Sobolev.Torus.gradient i U =ᵐ[AnalysisBase.Domains.torusMeasure d]
          AnalysisBase.Domains.cubeToTorus (fun x => Du x i) :=
  AnalysisBase.Sobolev.Torus.exists_w1p_of_cube u Du (h.memLp p)
    (fun i => h.memLp_gradient i p) h.weak_deriv

/-- The torus weak-derivative relation for `V¹` functions. -/
theorem Mesh.IsP1.hasWeakDeriv (h : T.IsP1 u Du) (i : Fin d) :
    AnalysisBase.Domains.HasWeakDeriv i (AnalysisBase.Domains.cubeToTorus u)
      (AnalysisBase.Domains.cubeToTorus (fun x => Du x i)) :=
  (AnalysisBase.Sobolev.Torus.hasWeakDeriv_cubeToTorus_iff h.integrable).2 (h.weak_deriv i)

end Weak

end

end NumericsBase.FiniteElements
