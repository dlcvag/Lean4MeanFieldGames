/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.StaticViscosityTest

/-!
# Supremum of Static Viscosity Subsolutions

This file formalizes Lemma 1.29 (`inf of subsolution is subsolution`, `chapter1-HJ.tex`,
lines 1458–1467; proof at lines 1476–1499) and the preceding remark (`chapter1-HJ.tex`, line 1456)
of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*:

* The pointwise maximum of two static viscosity subsolutions of `F(x, u, Du) = 0` on `Ω` is a
  static viscosity subsolution (`isStaticViscositySubsolution_max`, with the `u + H(x, Du) = 0`
  specialization `isStaticViscositySubsolution_add_max`).
* For an open set `Ω ⊆ ℝⁿ` and continuous `F` on `Ω × ℝ × ℝⁿ`, the pointwise supremum of a nonempty
  family of continuous static viscosity subsolutions of `F(x, u, Du) = 0` on `Ω`, if finite
  (pointwise bounded above) and continuous on `Ω`, is a static viscosity subsolution
  (`isStaticViscositySubsolution_iSup`, set-family form `isStaticViscositySubsolution_sSup`, and
  the `u + H(x, Du) = 0` specialization `isStaticViscositySubsolution_add_iSup`).

The proof of `isStaticViscositySubsolution_iSup` follows Tran's proof (`chapter1-HJ.tex`,
lines 1476–1499) step by step via `isStaticViscositySubsolution_iff_contDiff`: perturb a `C¹` test
function `φ` by `‖x - x₀‖²`, pick a sequence `i_k` with `u x₀ - f (i_k) x₀ < 1 / (k + 1)`, maximize
`f (i_k) - ψ` over a compact ball `closedBall x₀ r ⊆ Ω` at `x_k`, obtain `x_k → x₀` and
`f (i_k) x_k → u x₀`, apply the subsolution test for `f (i_k)` at `x_k`, and let `k → ∞`.

## Main declarations

* `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_max`
* `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iSup`
* `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_sSup`
* `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_add_max`
* `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_add_iSup`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Maximum of two static viscosity subsolutions -/

/-- **Remark before Lemma 1.29, general form** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter1-HJ.tex`, line 1456):
The pointwise maximum of two static viscosity subsolutions of `F(x, u, Du) = 0` on `Ω` is a static
viscosity subsolution on `Ω`. -/
theorem isStaticViscositySubsolution_max {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : IsStaticViscositySubsolution Ω F u₁)
    (hu₂ : IsStaticViscositySubsolution Ω F u₂) :
    IsStaticViscositySubsolution Ω F (fun x => max (u₁ x) (u₂ x)) := by
  intro x hx p hp
  rcases le_total (u₁ x) (u₂ x) with hle | hle
  · have hmax : max (u₁ x) (u₂ x) = u₂ x := max_eq_right hle
    dsimp only
    rw [hmax]
    refine hu₂ x hx p fun ε hε => ?_
    filter_upwards [hp ε hε] with y hy
    rw [hmax] at hy
    exact (le_max_right (u₁ y) (u₂ y)).trans hy
  · have hmax : max (u₁ x) (u₂ x) = u₁ x := max_eq_left hle
    dsimp only
    rw [hmax]
    refine hu₁ x hx p fun ε hε => ?_
    filter_upwards [hp ε hε] with y hy
    rw [hmax] at hy
    exact (le_max_left (u₁ y) (u₂ y)).trans hy

/-! ### Supremum of static viscosity subsolutions (Lemma 1.29) -/

/-- **Lemma 1.29, general static equation** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `inf of subsolution is subsolution`, `chapter1-HJ.tex`, lines 1458–1467; proof
at lines 1476–1499):
Let `Ω ⊆ ℝⁿ` be open and `F` be continuous on `Ω × ℝ × ℝⁿ`. If `{f i}_{i ∈ ι}` (`ι` nonempty) is a
family of continuous static viscosity subsolutions of `F(x, u, Du) = 0` on `Ω` whose pointwise
supremum `u x = ⨆ i, f i x` is pointwise bounded above and continuous on `Ω`, then `u` is a static
viscosity subsolution on `Ω`. -/
theorem isStaticViscositySubsolution_iSup {n : ℕ} {ι : Type*} [Nonempty ι]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) Ω)
    (hf_sub : ∀ i, IsStaticViscositySubsolution Ω F (f i))
    (hbdd : ∀ x ∈ Ω, BddAbove (Set.range fun i => f i x))
    (hu_cont : ContinuousOn (fun x => ⨆ i, f i x) Ω) :
    IsStaticViscositySubsolution Ω F (fun x => ⨆ i, f i x) := by
  rw [isStaticViscositySubsolution_iff_contDiff hΩ hu_cont]
  intro φ hφ x₀ hx₀ hmax
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ⨆ i, f i x
  -- Choose r > 0 so K = closedBall x₀ r ⊆ Ω and u - φ ≤ u x₀ - φ x₀ on K
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hmax
  let r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ r
  have hK_comp : IsCompact K := isCompact_closedBall x₀ r
  have hK_sub_Ω : K ⊆ Ω := fun x hx =>
    hr₁_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hx)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)))
  have hK_max : ∀ x ∈ K, u x - φ x ≤ u x₀ - φ x₀ := fun x hx =>
    hr₂ (lt_of_le_of_lt (Metric.mem_closedBall.mp hx)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂_pos)))
  -- Perturb φ to ψ(x) = φ(x) + ‖x - x₀‖²
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => φ x + ‖x - x₀‖ ^ 2
  have hψ_cd : ContDiff ℝ 1 ψ :=
    hφ.add (((contDiff_norm_sq ℝ).of_le le_top).comp (contDiff_id.sub contDiff_const))
  have hgrad_ψ : gradient ψ x₀ = gradient φ x₀ := by
    have hfd_φ : HasFDerivAt φ (fderiv ℝ φ x₀) x₀ :=
      (hφ.differentiable one_ne_zero x₀).hasFDerivAt
    have hd_sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ‖x - x₀‖ ^ 2)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x₀ := by
      have hsub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => x - x₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x₀ :=
        (hasFDerivAt_id x₀).sub_const x₀
      have hsq := hsub.inner ℝ hsub
      have heq : (fun x : EuclideanSpace ℝ (Fin n) => ‖x - x₀‖ ^ 2) =
          (fun x : EuclideanSpace ℝ (Fin n) => inner ℝ (x - x₀) (x - x₀)) := by
        ext y; exact (real_inner_self_eq_norm_sq (y - x₀)).symm
      rw [heq]
      convert hsq using 1
      ext v
      simp [sub_self]
    have hfd_ψ : fderiv ℝ ψ x₀ = fderiv ℝ φ x₀ := by
      have hadd : HasFDerivAt ψ (fderiv ℝ φ x₀ + 0) x₀ := hfd_φ.add hd_sq
      simpa only [add_zero] using hadd.fderiv
    simp only [gradient, hfd_ψ]
  -- For each k : ℕ, choose i_k with u x₀ - 1 / (k + 1) < f (i_k) x₀
  have hex_i : ∀ k : ℕ, ∃ i : ι, u x₀ - 1 / ((k : ℝ) + 1) < f i x₀ := fun k => by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact exists_lt_of_lt_ciSup (sub_lt_self (u x₀) hpos)
  choose idx hidx using hex_i
  -- For each k : ℕ, maximize f (idx k) - ψ over compact K at x_k
  have hex_max : ∀ k : ℕ, ∃ x ∈ K, ∀ y ∈ K,
      f (idx k) y - ψ y ≤ f (idx k) x - ψ x := fun k => by
    have hcont : ContinuousOn (fun y => f (idx k) y - ψ y) K :=
      ((hf_cont (idx k)).mono hK_sub_Ω).sub hψ_cd.continuous.continuousOn
    obtain ⟨x, hxK, hxmax⟩ :=
      hK_comp.exists_isMaxOn ⟨x₀, Metric.mem_closedBall_self hr_pos.le⟩ hcont
    exact ⟨x, hxK, fun y hy => hxmax hy⟩
  choose seq hseq_mem hseq_max using hex_max
  -- Key bound: ‖seq k - x₀‖² < 1 / (k + 1) and u x₀ - 1/(k+1) - φ x₀ < f(idx k)(seq k) - φ(seq k)
  have hnorm_sq_lt : ∀ k : ℕ, ‖seq k - x₀‖ ^ 2 < 1 / ((k : ℝ) + 1) := fun k => by
    have h1 := hidx k
    have h2 : f (idx k) x₀ - ψ x₀ ≤ f (idx k) (seq k) - ψ (seq k) :=
      hseq_max k x₀ (Metric.mem_closedBall_self hr_pos.le)
    have h3 : f (idx k) (seq k) ≤ u (seq k) := le_ciSup (hbdd (seq k) (hK_sub_Ω (hseq_mem k))) _
    have h4 : u (seq k) - φ (seq k) ≤ u x₀ - φ x₀ := hK_max (seq k) (hseq_mem k)
    have hψ0 : ψ x₀ = φ x₀ := by simp [ψ]
    dsimp only [ψ] at h2
    linarith
  -- Hence seq k → x₀
  have hseq_tendsto : Tendsto seq atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : 1 / ((k : ℝ) + 1) < ε ^ 2 := by
      have hN_lt : 1 / ε ^ 2 < (k : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
      rw [div_lt_iff₀ hk_pos]
      have h2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN_lt
      linarith
    have hsq : ‖seq k - x₀‖ ^ 2 < ε ^ 2 := (hnorm_sq_lt k).trans h1
    nlinarith [norm_nonneg (seq k - x₀)]
  -- Also f (idx k) (seq k) → u x₀
  have hval_tendsto : Tendsto (fun k => f (idx k) (seq k)) atTop (𝓝 (u x₀)) := by
    have hφ_tend : Tendsto (fun k => φ (seq k)) atTop (𝓝 (φ x₀)) :=
      hφ.continuous.continuousAt.tendsto.comp hseq_tendsto
    have hinv_tend : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlo : Tendsto (fun k : ℕ => u x₀ - 1 / ((k : ℝ) + 1) + (φ (seq k) - φ x₀))
        atTop (𝓝 (u x₀)) := by
      have h := ((tendsto_const_nhds (x := u x₀)).sub hinv_tend).add
        (hφ_tend.sub (tendsto_const_nhds (x := φ x₀)))
      simpa only [sub_zero, sub_self, add_zero] using h
    have hhi : Tendsto (fun k : ℕ => u x₀ + (φ (seq k) - φ x₀)) atTop (𝓝 (u x₀)) := by
      have h := (tendsto_const_nhds (x := u x₀)).add (hφ_tend.sub (tendsto_const_nhds (x := φ x₀)))
      simpa only [sub_self, add_zero] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun k => ?_) (fun k => ?_)
    · have h1 := hidx k
      have h2 : f (idx k) x₀ - ψ x₀ ≤ f (idx k) (seq k) - ψ (seq k) :=
        hseq_max k x₀ (Metric.mem_closedBall_self hr_pos.le)
      have hψ0 : ψ x₀ = φ x₀ := by simp [ψ]
      have hnn : 0 ≤ ‖seq k - x₀‖ ^ 2 := sq_nonneg _
      dsimp only [ψ] at h2
      linarith
    · have h3 : f (idx k) (seq k) ≤ u (seq k) := le_ciSup (hbdd (seq k) (hK_sub_Ω (hseq_mem k))) _
      have h4 : u (seq k) - φ (seq k) ≤ u x₀ - φ x₀ := hK_max (seq k) (hseq_mem k)
      linarith
  -- For large k, seq k ∈ ball x₀ r, so seq k is a local max of f (idx k) - ψ
  have hev_ineq : ∀ᶠ k in atTop, F (seq k) (f (idx k) (seq k)) (gradient ψ (seq k)) ≤ 0 := by
    have hball_ev : ∀ᶠ k in atTop, seq k ∈ Metric.ball x₀ r :=
      hseq_tendsto.eventually (Metric.ball_mem_nhds x₀ hr_pos)
    filter_upwards [hball_ev] with k hk_ball
    have hloc : IsLocalMax (fun y => f (idx k) y - ψ y) (seq k) := by
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [Metric.isOpen_ball.mem_nhds hk_ball] with y hy
      exact hseq_max k y (Metric.ball_subset_closedBall hy)
    exact (isStaticViscositySubsolution_iff_contDiff hΩ (hf_cont (idx k))).mp (hf_sub (idx k))
      ψ hψ_cd (seq k) (hK_sub_Ω (hseq_mem k)) hloc
  -- Pass to the limit k → ∞ using continuity of F and gradient ψ
  have hgrad_tend : Tendsto (fun k => gradient ψ (seq k)) atTop (𝓝 (gradient ψ x₀)) := by
    have hfd_cont : Continuous (fderiv ℝ ψ) := hψ_cd.continuous_fderiv one_ne_zero
    have hgr_cont : Continuous (gradient ψ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hfd_cont
    exact hgr_cont.continuousAt.tendsto.comp hseq_tendsto
  have hF_at : ContinuousAt
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (x₀, u x₀, gradient ψ x₀) :=
    hF_cont.continuousAt ((hΩ.prod (isOpen_univ.prod isOpen_univ)).mem_nhds ⟨hx₀, trivial, trivial⟩)
  have hF_tend : Tendsto (fun k => F (seq k) (f (idx k) (seq k)) (gradient ψ (seq k)))
      atTop (𝓝 (F x₀ (u x₀) (gradient ψ x₀))) :=
    hF_at.tendsto.comp (hseq_tendsto.prodMk_nhds (hval_tendsto.prodMk_nhds hgrad_tend))
  have hlim : F x₀ (u x₀) (gradient ψ x₀) ≤ 0 :=
    le_of_tendsto hF_tend hev_ineq
  rwa [hgrad_ψ] at hlim

/-- **Set-family form of Lemma 1.29** (Tran, `chapter1-HJ.tex`, lines 1458–1467):
For a nonempty set `ℱ` of continuous static viscosity subsolutions of `F(x, u, Du) = 0` on an open
set `Ω ⊆ ℝⁿ`, if `u x = sSup {v x | v ∈ ℱ}` is pointwise bounded above and continuous on `Ω`, then
`u` is a static viscosity subsolution on `Ω`. -/
theorem isStaticViscositySubsolution_sSup {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => F q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ Set.univ))
    {ℱ : Set (EuclideanSpace ℝ (Fin n) → ℝ)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_cont : ∀ v ∈ ℱ, ContinuousOn v Ω)
    (hℱ_sub : ∀ v ∈ ℱ, IsStaticViscositySubsolution Ω F v)
    (hbdd : ∀ x ∈ Ω, BddAbove ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x) '' ℱ))
    (hu_cont : ContinuousOn
      (fun x => sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x) '' ℱ)) Ω) :
    IsStaticViscositySubsolution Ω F
      (fun x => sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x) '' ℱ)) := by
  have : Nonempty ℱ := hℱ_ne.to_subtype
  have heq : (fun x => sSup ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x) '' ℱ)) =
      (fun x => ⨆ i : ℱ, i.1 x) := by
    ext x
    rw [iSup]
    congr 1
    ext r
    simp
  rw [heq] at hu_cont ⊢
  refine isStaticViscositySubsolution_iSup hΩ hF_cont (f := fun i : ℱ => i.1)
    (fun i => hℱ_cont i.1 i.2) (fun i => hℱ_sub i.1 i.2) (fun x hx => ?_) hu_cont
  have hrange : (Set.range fun i : ℱ => i.1 x) =
      (fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x) '' ℱ := by
    ext r; simp
  rw [hrange]
  exact hbdd x hx

/-! ### Specializations to Tran's static equation `u + H(x, Du) = 0` on `ℝⁿ` -/

/-- **Remark before Lemma 1.29** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, line 1456):
The pointwise maximum of two static viscosity subsolutions of `u + H(x, Du) = 0` on `ℝⁿ` is a
static viscosity subsolution. -/
theorem isStaticViscositySubsolution_add_max {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u₁)
    (hu₂ : IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) u₂) :
    IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p)
      (fun x => max (u₁ x) (u₂ x)) :=
  isStaticViscositySubsolution_max hu₁ hu₂

/-- **Lemma 1.29** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`inf of subsolution is subsolution`, `chapter1-HJ.tex`, lines 1458–1467; proof lines 1476–1499):
For continuous `H : ℝⁿ × ℝⁿ → ℝ`, if `{f i}_{i ∈ ι}` (`ι` nonempty) is a family of continuous
static viscosity subsolutions of `u + H(x, Du) = 0` on `ℝⁿ` whose pointwise supremum
`u x = ⨆ i, f i x` is finite (pointwise bounded above) and continuous, then `u` is a static
viscosity subsolution of `u + H(x, Du) = 0` on `ℝⁿ`. -/
theorem isStaticViscositySubsolution_add_iSup {n : ℕ} {ι : Type*} [Nonempty ι]
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : ∀ i, Continuous (f i))
    (hf_sub : ∀ i, IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) (f i))
    (hbdd : ∀ x, BddAbove (Set.range fun i => f i x))
    (hu_cont : Continuous (fun x => ⨆ i, f i x)) :
    IsStaticViscositySubsolution Set.univ (fun x r p => r + H x p) (fun x => ⨆ i, f i x) := by
  have hF_cont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) => q.2.1 + H q.1 q.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ) := by
    have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) =>
        q.2.1) := continuous_fst.comp continuous_snd
    have h2 : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) =>
        H q.1 q.2.2) :=
      hH_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (h1.add h2).continuousOn
  exact isStaticViscositySubsolution_iSup isOpen_univ hF_cont (fun i => (hf_cont i).continuousOn)
    hf_sub (fun x _ => hbdd x) hu_cont.continuousOn

end PDEBase.HamiltonJacobi
