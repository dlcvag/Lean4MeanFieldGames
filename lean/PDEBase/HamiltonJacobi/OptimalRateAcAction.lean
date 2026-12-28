/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ActionInequality
import PDEBase.HamiltonJacobi.TonelliHamiltonianBasics
import PDEBase.Spec.Control.CauchyValue
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# The action inequality along absolutely continuous curves, at scale `ε`

Extension of Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Lemma 6.14
(`chapter-convextorus.tex`, lines 741–790), proved for Lipschitz curves in
`PDEBase.HamiltonJacobi.ActionInequality`, to the curves over which the Cauchy value function
`PDEBase.Control.cauchyValue` minimizes: `γ = path x t ω` with `ω ∈ L¹([0, t])` and
`L(γ/ε, ω)` integrable, for the oscillating Lagrangian `L(y/ε, ·)`.

If `v` is a Lipschitz solution of the cell problem `H(y, p + Dv) = c`, then
`⟪p, γ(t) - γ(0)⟫ + ε (v(γ(t)/ε) - v(γ(0)/ε)) ≤ ∫₀ᵗ L(γ(r)/ε, ω(r)) dr + t c`.

The proof mollifies `v` as in Lemma 6.14, and integrates along the curve using that
`r ↦ G(γ r)` is absolutely continuous (`G` is Lipschitz, `γ` is an integral of an `L¹` function)
with derivative `⟪Dv_k, ω⟫` almost everywhere, and Fenchel's inequality.

## Main results

* `PDEBase.HamiltonJacobi.action_inequality_cauchyAdmissible_of_static`: general hypotheses.
* `PDEBase.HamiltonJacobi.action_inequality_cauchyAdmissible`: periodic Tonelli `H`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Lp AnalysisBase.Sobolev
open PDEBase.Control
open scoped NNReal Convolution RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Helper lemmas for `H`, `L`, and Lipschitz curves -/

private lemma fenchel_ineq_lagrangianOfHamiltonian {n : ℕ}
    {H : E n → E n → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ L : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → L * ‖q‖ ≤ H x q)
    (x q v : E n) :
    inner ℝ q v ≤ lagrangianOfHamiltonian H x v + H x q := by
  have hsup_x : Superlinear (H x) := superlinear_of_uniform hH_sup x
  rw [lagrangianOfHamiltonian_eq_iSup (hH_conv x) hsup_x v]
  obtain ⟨R₁, hR₁⟩ := hH_sup (‖v‖ + 1)
  let R : ℝ := max R₁ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₁ 1)
  obtain ⟨M₁, hM₁⟩ := hH_bdd R hR_pos
  have hbdd : BddAbove (Set.range fun q' : E n => inner ℝ q' v - H x q') := by
    refine ⟨max 0 (R * ‖v‖ + M₁), ?_⟩
    rintro _ ⟨q', rfl⟩
    by_cases hq' : R ≤ ‖q'‖
    · have h1 : R₁ ≤ ‖q'‖ := (le_max_left R₁ 1).trans hq'
      have h2 : (‖v‖ + 1) * ‖q'‖ ≤ H x q' := hR₁ x q' h1
      have h3 : inner ℝ q' v ≤ ‖q'‖ * ‖v‖ := real_inner_le_norm q' v
      have hnn : 0 ≤ ‖q'‖ := norm_nonneg q'
      exact le_trans (by nlinarith) (le_max_left 0 _)
    · have hlt : ‖q'‖ < R := not_le.mp hq'
      have h1 : |H x q'| ≤ M₁ := hM₁ x q' hlt
      have h2 : -H x q' ≤ M₁ := by linarith [(abs_le.mp h1).1]
      have h3 : inner ℝ q' v ≤ ‖q'‖ * ‖v‖ := real_inner_le_norm q' v
      have h4 : ‖q'‖ * ‖v‖ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg v)
      exact le_trans (by linarith) (le_max_right 0 _)
  have hle : inner ℝ q v - H x q ≤ ⨆ q' : E n, (inner ℝ q' v - H x q') :=
    le_ciSup hbdd q
  linarith

private lemma shifted_bdd {n : ℕ}
    {H : E n → E n → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (p : E n) (c : ℝ) :
    ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x (p + q) - c| ≤ M := by
  intro R hR
  obtain ⟨M, hM⟩ := hH_bdd (‖p‖ + R) (by positivity)
  refine ⟨M + |c|, fun x q hq => ?_⟩
  have hnorm : ‖p + q‖ < ‖p‖ + R := (norm_add_le p q).trans_lt (by linarith)
  calc |H x (p + q) - c|
      ≤ |H x (p + q)| + |c| := abs_sub _ _
    _ ≤ M + |c| := by linarith [hM x (p + q) hnorm]

private lemma shifted_uc {n : ℕ}
    {H : E n → E n → ℝ}
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : E n) R))
    (p : E n) (c : ℝ) :
    ∀ R > 0, UniformContinuousOn (Function.uncurry (fun x q => H x (p + q) - c))
      (Set.univ ×ˢ Metric.ball (0 : E n) R) := by
  intro R hR
  have hshift : UniformContinuous (fun z : E n × E n => (z.1, p + z.2)) :=
    uniformContinuous_fst.prodMk (uniformContinuous_const.add uniformContinuous_snd)
  have hmaps : MapsTo (fun z : E n × E n => (z.1, p + z.2))
      (Set.univ ×ˢ Metric.ball (0 : E n) R)
      (Set.univ ×ˢ Metric.ball (0 : E n) (‖p‖ + R)) := by
    rintro ⟨x, q⟩ ⟨_, hq⟩
    refine ⟨Set.mem_univ _, ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hq ⊢
    exact (norm_add_le p q).trans_lt (by linarith)
  have hcomp := (hH_uc (‖p‖ + R) (by positivity)).comp hshift.uniformContinuousOn hmaps
  exact (uniformContinuous_id.sub uniformContinuous_const).comp_uniformContinuousOn hcomp

private lemma shifted_conv {n : ℕ}
    {H : E n → E n → ℝ}
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (p : E n) (c : ℝ) (x : E n) :
    ConvexOn ℝ Set.univ (fun q => H x (p + q) - c) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab => ?_⟩
  have hcomb : p + (a • q₁ + b • q₂) = a • (p + q₁) + b • (p + q₂) := by
    rw [smul_add, smul_add]
    have hp : a • p + b • p = p := by rw [← add_smul, hab, one_smul]
    calc p + (a • q₁ + b • q₂) = (a • p + b • p) + (a • q₁ + b • q₂) := by rw [hp]
      _ = (a • p + a • q₁) + (b • p + b • q₂) := by abel
  have hcv := (hH_conv x).2 (Set.mem_univ (p + q₁)) (Set.mem_univ (p + q₂)) ha hb hab
  simp only [smul_eq_mul] at hcv ⊢
  rw [hcomb]
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  linarith

/-- The mollifications of a Lipschitz static subsolution (as in the proof of Lemma 6.14):
smooth, `K`-Lipschitz, approximate subsolutions that converge pointwise. -/
private lemma exists_mollifiers {n : ℕ} {K : NNReal}
    {H : E n → E n → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : E n) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (p : E n) (c : ℝ) {v : E n → ℝ} (hv : LipschitzWith K v)
    (hsub : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v) :
    ∃ vSeq : ℕ → E n → ℝ, (∀ k, ContDiff ℝ (⊤ : ℕ∞) (vSeq k)) ∧
      (∀ k, LipschitzWith K (vSeq k)) ∧
      (∀ k y, H y (p + gradient (vSeq k) y) ≤ c + 1 / ((k : ℝ) + 1)) ∧
      ∀ x, Tendsto (fun k => vSeq k x) atTop (𝓝 (v x)) := by
  let Hp : E n → E n → ℝ := fun y q => H y (p + q) - c
  have hHp_bdd := shifted_bdd hH_bdd p c
  have hHp_uc := shifted_uc hH_uc p c
  have hHp_conv := shifted_conv hH_conv p c
  have hHp_cont : Continuous (Function.uncurry Hp) := continuous_of_uniformContinuousOn_balls hHp_uc
  -- Step 1: By Theorem 2.32, v satisfies H(y, p + ∇v(y)) ≤ c almost everywhere
  have hae : ∀ᵐ y ∂volume, Hp y (gradient v y) ≤ 0 := by
    have h0 := (isStaticViscositySubsolution_iff_ae_of_convex (lam := 0)
      hHp_bdd hHp_uc hHp_conv hv).mp (by simpa [Hp] using hsub)
    simpa only [zero_mul, zero_add] using h0
  -- Step 2: Mollify v as in the proof of Theorem 2.32 / Lemma 6.14
  let R : ℝ := (K : ℝ) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  obtain ⟨MR, hMR⟩ := hHp_bdd R hR_pos
  have hex_r : ∀ k : ℕ, ∃ r > 0, r ≤ 1 / ((k : ℝ) + 1) ∧
      ∀ x y q : E n, ‖y‖ ≤ r → ‖q‖ ≤ (K : ℝ) →
        |Hp (x - y) q - Hp x q| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp (hHp_uc R hR_pos) _ hε
    let r : ℝ := min (δ / 2) (1 / ((k : ℝ) + 1))
    refine ⟨r, lt_min (half_pos hδ_pos) hε, min_le_right _ _, fun x y q hy hq => ?_⟩
    have hq_ball : q ∈ Metric.ball (0 : E n) R := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [R]
      linarith
    have hdist : dist (x - y, q) (x, q) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have hsub' : x - y - x = -y := by abel
      rw [hsub', norm_neg]
      exact lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    have h := hδ (x - y, q) ⟨Set.mem_univ _, hq_ball⟩ (x, q) ⟨Set.mem_univ _, hq_ball⟩ hdist
    rw [Real.dist_eq] at h
    exact h.le
  choose rad hrad_pos hrad_le hrad_mod using hex_r
  let ρ : ℕ → E n → ℝ := fun k => bumpKernel volume (rad k) (hrad_pos k)
  let vSeq : ℕ → E n → ℝ := fun k => ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
  -- Weak gradient measurability and a.e. norm bound for v
  obtain ⟨_, _, hgrad_loc, hgrad_ae, _⟩ := lipschitz_weak_gradient hv
  have hgrad_eq : gradient v =
      fun y => WithLp.toLp 2 (fun i : Fin n => fderiv ℝ v y (EuclideanSpace.single i 1)) := by
    ext y i
    have h1 : ⟪gradient v y, EuclideanSpace.single i (1 : ℝ)⟫ =
        fderiv ℝ v y (EuclideanSpace.single i 1) := by
      rw [gradient]; exact InnerProductSpace.toDual_symm_apply
    dsimp only
    rw [← h1, PiLp.inner_apply]
    simp
  have hgrad_asm : AEStronglyMeasurable (gradient v) volume := by
    rw [hgrad_eq]; exact hgrad_loc.aestronglyMeasurable
  have hgrad_norm : ∀ᵐ y ∂volume, ‖gradient v y‖ ≤ (K : ℝ) := by
    rw [hgrad_eq]; exact hgrad_ae
  -- Each vSeq k is smooth, K-Lipschitz, and satisfies H(y, p + ∇vSeq_k(y)) ≤ c + 1/(k + 1)
  have hvSeq_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (vSeq k) := fun k =>
    contDiff_mollify_lipschitz hv (bumpKernel_contDiff volume (rad k) (hrad_pos k))
      (tsupport_bumpKernel volume (rad k) (hrad_pos k))
  have hvSeq_lip : ∀ k, LipschitzWith K (vSeq k) := fun k =>
    lipschitzWith_mollify hv
      (bumpKernel_contDiff volume (rad k) (hrad_pos k)).continuous
      (bumpKernel_nonneg volume (rad k) (hrad_pos k))
      (tsupport_bumpKernel volume (rad k) (hrad_pos k))
      (integral_bumpKernel volume (rad k) (hrad_pos k))
  have hvSeq_pde : ∀ k y, H y (p + gradient (vSeq k) y) ≤ c + 1 / ((k : ℝ) + 1) := by
    intro k y
    have hρ_cd : ContDiff ℝ 1 (ρ k) :=
      (bumpKernel_contDiff volume (rad k) (hrad_pos k)).of_le (by simp)
    have hρ_nn : ∀ z, 0 ≤ ρ k z := bumpKernel_nonneg volume (rad k) (hrad_pos k)
    have hρ_supp : tsupport (ρ k) ⊆ Metric.closedBall (0 : E n) (rad k) :=
      tsupport_bumpKernel volume (rad k) (hrad_pos k)
    have hρ_int : ∫ z, ρ k z = 1 := integral_bumpKernel volume (rad k) (hrad_pos k)
    have hρ_comp : HasCompactSupport (ρ k) :=
      hasCompactSupport_bumpKernel volume (rad k) (hrad_pos k)
    have hmp : MeasurePreserving (fun z : E n => y - z) volume volume :=
      Measure.measurePreserving_sub_left volume y
    have hgrad_sub_asm : AEStronglyMeasurable (fun z => gradient v (y - z)) volume :=
      hgrad_asm.comp_measurePreserving hmp
    have hgrad_sub_norm : ∀ᵐ z ∂volume, ‖gradient v (y - z)‖ ≤ (K : ℝ) :=
      hmp.quasiMeasurePreserving.ae hgrad_norm
    have hae_sub : ∀ᵐ z ∂volume, Hp (y - z) (gradient v (y - z)) ≤ 0 :=
      hmp.quasiMeasurePreserving.ae hae
    have hint_Hp : Integrable (fun z => ρ k z * Hp (y - z) (gradient v (y - z))) volume := by
      have hdom : Integrable (fun z => ρ k z * MR) volume :=
        (hρ_cd.continuous.integrable_of_hasCompactSupport hρ_comp).mul_const MR
      have hpair_asm : AEStronglyMeasurable (fun z => (y - z, gradient v (y - z))) volume :=
        (continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hgrad_sub_asm
      refine hdom.mono'
        (hρ_cd.continuous.aestronglyMeasurable.mul
          (hHp_cont.comp_aestronglyMeasurable hpair_asm)) ?_
      filter_upwards [hgrad_sub_norm] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn z)]
      refine mul_le_mul_of_nonneg_left ?_ (hρ_nn z)
      exact hMR (y - z) (gradient v (y - z)) (by dsimp [R]; linarith)
    have hjensen := convexOn_map_gradient_mollify_modulus_le hv hρ_cd hρ_nn hρ_supp hρ_int y
      (hHp_conv y) hint_Hp (hrad_mod k y)
    have hint_le : (∫ z, ρ k z * Hp (y - z) (gradient v (y - z))) ≤ 0 := by
      have h0 : (0 : ℝ) = ∫ _ : E n, (0 : ℝ) := by simp
      rw [h0]
      refine integral_mono_ae hint_Hp (integrable_zero _ _ _) ?_
      filter_upwards [hae_sub] with z hz
      exact mul_nonpos_of_nonneg_of_nonpos (hρ_nn z) hz
    dsimp only [Hp] at hjensen
    linarith
  have hvSeq_tend : ∀ x, Tendsto (fun k => vSeq k x) atTop (𝓝 (v x)) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) / ε)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hle := abs_mollify_sub_le (hrad_pos k).le hv
      (bumpKernel_contDiff volume (rad k) (hrad_pos k)).continuous
      (bumpKernel_nonneg volume (rad k) (hrad_pos k))
      (tsupport_bumpKernel volume (rad k) (hrad_pos k))
      (integral_bumpKernel volume (rad k) (hrad_pos k)) x
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : (K : ℝ) * rad k ≤ (K : ℝ) * (1 / ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (hrad_le k) K.coe_nonneg
    have hN_lt : (K : ℝ) / ε < (k : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
    have h2 : (K : ℝ) < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hN_lt
    have h3 : (K : ℝ) * (1 / ((k : ℝ) + 1)) < ε := by
      rw [mul_one_div, div_lt_iff₀ hk_pos]
      linarith
    exact lt_of_le_of_lt hle (lt_of_le_of_lt h1 h3)
  exact ⟨vSeq, hvSeq_smooth, hvSeq_lip, hvSeq_pde, hvSeq_tend⟩

/-- Domination by an absolutely continuous function gives absolute continuity. -/
private lemma ac_of_dist_le {f g : ℝ → ℝ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ s ∈ uIcc a b, ∀ r ∈ uIcc a b, dist (f s) (f r) ≤ dist (g s) (g r)) :
    AbsolutelyContinuousOnInterval f a b := by
  unfold AbsolutelyContinuousOnInterval at hg ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg)
    ?_ hg
  rw [eventually_inf_principal]
  filter_upwards with (m, I) hnI
  simp only [AbsolutelyContinuousOnInterval.disjWithin, mem_ofPred_eq] at hnI
  exact Finset.sum_le_sum fun i hi => h _ (hnI.1 i hi).1 _ (hnI.1 i hi).2

/-- The increment of a path is the integral of its velocity. -/
private lemma path_sub_path {n : ℕ} {x : E n} {t : ℝ} {ω : ℝ → E n}
    (hω : IntervalIntegrable ω volume 0 t) (ht : 0 ≤ t) {r s : ℝ}
    (hr : r ∈ Icc 0 t) (hs : s ∈ Icc 0 t) :
    path x t ω s - path x t ω r = ∫ σ in r..s, ω σ := by
  have hrt : IntervalIntegrable ω volume r t :=
    hω.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hr.2]; exact Icc_subset_Icc hr.1 le_rfl)
  have hst : IntervalIntegrable ω volume s t :=
    hω.mono_set (by rw [uIcc_of_le ht, uIcc_of_le hs.2]; exact Icc_subset_Icc hs.1 le_rfl)
  unfold path
  rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hst.symm hrt.symm]

/-- **The action inequality along absolutely continuous curves, at scale `ε`**, from a
Lipschitz static subsolution (Tran, Lemma 6.14, `chapter-convextorus.tex`, lines 741–790, for
the curves of the Cauchy value function). -/
theorem action_inequality_cauchyAdmissible_of_static {n : ℕ} {K : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ L : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → L * ‖q‖ ≤ H x q)
    (p : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : LipschitzWith K v)
    (hsub : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v)
    {ε : ℝ} (hε : 0 < ε) {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω : CauchyAdmissible (fun y w => lagrangianOfHamiltonian H (ε⁻¹ • y) w) x t ω) :
    inner ℝ p (x - path x t ω 0) + ε * (v (ε⁻¹ • x) - v (ε⁻¹ • path x t ω 0)) ≤
      (∫ r in (0 : ℝ)..t, lagrangianOfHamiltonian H (ε⁻¹ • path x t ω r) (ω r)) + t * c := by
  obtain ⟨vSeq, hsm, hlip, hpde, htend⟩ := exists_mollifiers hH_bdd hH_uc hH_conv p c hv hsub
  have hint_ω : IntervalIntegrable ω volume 0 t := hω.1
  have hint_L : IntervalIntegrable
      (fun r => lagrangianOfHamiltonian H (ε⁻¹ • path x t ω r) (ω r)) volume 0 t := hω.2
  have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
  have ht0 : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have htt : t ∈ uIcc 0 t := right_mem_uIcc
  have hpt : path x t ω t = x := by simp [path]
  have hk : ∀ k : ℕ,
      inner ℝ p (x - path x t ω 0) + ε * (vSeq k (ε⁻¹ • x) - vSeq k (ε⁻¹ • path x t ω 0)) ≤
        (∫ r in (0 : ℝ)..t, lagrangianOfHamiltonian H (ε⁻¹ • path x t ω r) (ω r)) +
          t * (c + 1 / ((k : ℝ) + 1)) := by
    intro k
    let G : E n → ℝ := fun y => inner ℝ p y + ε * vSeq k (ε⁻¹ • y)
    have hG : ∀ a b, dist (G a) (G b) ≤ (‖p‖ + K) * ‖a - b‖ := by
      intro a b
      have h1 : |inner ℝ p (a - b)| ≤ ‖p‖ * ‖a - b‖ := by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm p (a - b)
      have h2 : |vSeq k (ε⁻¹ • a) - vSeq k (ε⁻¹ • b)| ≤ K * (ε⁻¹ * ‖a - b‖) := by
        have := (hlip k).dist_le_mul (ε⁻¹ • a) (ε⁻¹ • b)
        rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos hεinv] at this
        exact this
      rw [Real.dist_eq]
      have : G a - G b = inner ℝ p (a - b) + ε * (vSeq k (ε⁻¹ • a) - vSeq k (ε⁻¹ • b)) := by
        simp only [G, inner_sub_right]; ring
      rw [this]
      calc |inner ℝ p (a - b) + ε * (vSeq k (ε⁻¹ • a) - vSeq k (ε⁻¹ • b))|
          ≤ |inner ℝ p (a - b)| + ε * |vSeq k (ε⁻¹ • a) - vSeq k (ε⁻¹ • b)| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_pos hε]
        _ ≤ ‖p‖ * ‖a - b‖ + ε * (K * (ε⁻¹ * ‖a - b‖)) := by gcongr
        _ = (‖p‖ + K) * ‖a - b‖ := by field_simp
    let Fk : ℝ → ℝ := fun r => G (path x t ω r)
    let Φ : ℝ → ℝ := fun r => ∫ σ in (0 : ℝ)..r, ‖ω σ‖
    have hΦ : AbsolutelyContinuousOnInterval Φ 0 t :=
      hint_ω.norm.absolutelyContinuousOnInterval_intervalIntegral ht0
    have hFk_ac : AbsolutelyContinuousOnInterval Fk 0 t := by
      refine ac_of_dist_le (hΦ.const_mul (‖p‖ + K)) ?_
      intro s hs r hr
      rw [uIcc_of_le ht] at hs hr
      have hrI : r ∈ Icc 0 t := hr
      have hsI : s ∈ Icc 0 t := hs
      have hint_sr : IntervalIntegrable (fun σ => ‖ω σ‖) volume r s := by
        refine hint_ω.norm.mono_set ?_
        rw [uIcc_of_le ht]
        exact uIcc_subset_Icc hrI hsI
      have hint_sr' : IntervalIntegrable ω volume r s := by
        refine hint_ω.mono_set ?_
        rw [uIcc_of_le ht]
        exact uIcc_subset_Icc hrI hsI
      have hΦd : Φ s - Φ r = ∫ σ in r..s, ‖ω σ‖ := by
        have hs' : IntervalIntegrable (fun σ => ‖ω σ‖) volume 0 s :=
          hint_ω.norm.mono_set (by
            rw [uIcc_of_le ht, uIcc_of_le hsI.1]; exact Icc_subset_Icc le_rfl hsI.2)
        have hr' : IntervalIntegrable (fun σ => ‖ω σ‖) volume 0 r :=
          hint_ω.norm.mono_set (by
            rw [uIcc_of_le ht, uIcc_of_le hrI.1]; exact Icc_subset_Icc le_rfl hrI.2)
        exact intervalIntegral.integral_interval_sub_left hs' hr'
      have hnn : 0 ≤ ‖p‖ + (K : ℝ) := by positivity
      calc dist (Fk s) (Fk r) ≤ (‖p‖ + K) * ‖path x t ω s - path x t ω r‖ := by
            rw [← dist_eq_norm]; exact hG _ _
        _ = (‖p‖ + K) * ‖∫ σ in r..s, ω σ‖ := by rw [path_sub_path hint_ω ht hrI hsI]
        _ ≤ (‖p‖ + K) * |∫ σ in r..s, ‖ω σ‖| := by
            gcongr; exact intervalIntegral.norm_integral_le_abs_integral_norm
        _ = dist ((‖p‖ + K) * Φ s) ((‖p‖ + K) * Φ r) := by
            rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hnn, hΦd]
    -- derivative almost everywhere
    have hae_deriv : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ uIcc 0 t →
        deriv Fk r ≤ lagrangianOfHamiltonian H (ε⁻¹ • path x t ω r) (ω r) +
          (c + 1 / ((k : ℝ) + 1)) := by
      filter_upwards [hint_ω.ae_hasDerivAt_integral] with r hr hr_mem
      have hγd : HasDerivAt (path x t ω) (ω r) r :=
        (hr hr_mem t htt).const_add x
      have hd1 : HasDerivAt (fun s => inner ℝ p (path x t ω s)) (inner ℝ p (ω r)) r :=
        (innerSL ℝ p).hasFDerivAt.comp_hasDerivAt r hγd
      have hγd' : HasDerivAt (fun s => ε⁻¹ • path x t ω s) (ε⁻¹ • ω r) r :=
        hγd.const_smul ε⁻¹
      have hv_diff : DifferentiableAt ℝ (vSeq k) (ε⁻¹ • path x t ω r) :=
        (hsm k).differentiable (by simp) _
      have hd2 := (hv_diff.hasFDerivAt.comp_hasDerivAt r hγd').const_mul ε
      have hgrad_apply : fderiv ℝ (vSeq k) (ε⁻¹ • path x t ω r) (ω r) =
          inner ℝ (gradient (vSeq k) (ε⁻¹ • path x t ω r)) (ω r) := by
        rw [gradient]
        exact (InnerProductSpace.toDual_symm_apply).symm
      have hscal : ε * (fderiv ℝ (vSeq k) (ε⁻¹ • path x t ω r) (ε⁻¹ • ω r)) =
          inner ℝ (gradient (vSeq k) (ε⁻¹ • path x t ω r)) (ω r) := by
        rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, hgrad_apply]
      rw [hscal] at hd2
      have hdF : HasDerivAt Fk (inner ℝ p (ω r) +
          inner ℝ (gradient (vSeq k) (ε⁻¹ • path x t ω r)) (ω r)) r := hd1.add hd2
      rw [hdF.deriv, ← inner_add_left]
      have hfenchel := fenchel_ineq_lagrangianOfHamiltonian hH_bdd hH_conv hH_sup
        (ε⁻¹ • path x t ω r) (p + gradient (vSeq k) (ε⁻¹ • path x t ω r)) (ω r)
      have := hpde k (ε⁻¹ • path x t ω r)
      linarith
    have hrhs : IntervalIntegrable
        (fun r => lagrangianOfHamiltonian H (ε⁻¹ • path x t ω r) (ω r) +
          (c + 1 / ((k : ℝ) + 1))) volume 0 t := hint_L.add intervalIntegrable_const
    have hae_Icc : ∀ᵐ r ∂(volume.restrict (Icc 0 t)), deriv Fk r ≤
        lagrangianOfHamiltonian H (ε⁻¹ • path x t ω r) (ω r) + (c + 1 / ((k : ℝ) + 1)) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae_deriv] with r hr hrm
      exact hr (by rwa [uIcc_of_le ht])
    have hmono := intervalIntegral.integral_mono_ae_restrict ht hFk_ac.intervalIntegrable_deriv
      hrhs hae_Icc
    rw [hFk_ac.integral_deriv_eq_sub, intervalIntegral.integral_add hint_L intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hFt : Fk t - Fk 0 = inner ℝ p (x - path x t ω 0) +
        ε * (vSeq k (ε⁻¹ • x) - vSeq k (ε⁻¹ • path x t ω 0)) := by
      simp only [Fk, G, hpt, inner_sub_right]; ring
    rw [← hFt]
    linarith
  have hlhs : Tendsto (fun k : ℕ => inner ℝ p (x - path x t ω 0) +
      ε * (vSeq k (ε⁻¹ • x) - vSeq k (ε⁻¹ • path x t ω 0))) atTop
      (𝓝 (inner ℝ p (x - path x t ω 0) + ε * (v (ε⁻¹ • x) - v (ε⁻¹ • path x t ω 0)))) :=
    tendsto_const_nhds.add (((htend _).sub (htend _)).const_mul ε)
  have hrhs : Tendsto (fun k : ℕ =>
      (∫ r in (0 : ℝ)..t, lagrangianOfHamiltonian H (ε⁻¹ • path x t ω r) (ω r)) +
        t * (c + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 ((∫ r in (0 : ℝ)..t, lagrangianOfHamiltonian H (ε⁻¹ • path x t ω r) (ω r)) +
        t * (c + 0))) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.add ?_))
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hk)
  simpa only [add_zero] using this

/-- **The action inequality along the curves of the Cauchy value function** (Tran, Lemma 6.14,
Remark 6.15, `chapter-convextorus.tex`, lines 741–790, at scale `ε`): for a periodic Tonelli
Hamiltonian `H`, a Lipschitz solution `v` of the cell problem `H(y, p + Dv) = c`, `ε > 0`, and a
curve `γ = path x t ω` with `ω ∈ L¹([0, t])` and `L(γ/ε, ω)` integrable,
`⟪p, γ(t) - γ(0)⟫ + ε (v(γ(t)/ε) - v(γ(0)/ε)) ≤ ∫₀ᵗ L(γ(r)/ε, ω(r)) dr + t c`. -/
theorem action_inequality_cauchyAdmissible {n : ℕ} {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    {ε : ℝ} (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal} (hvL : LipschitzWith K v)
    (hvc : IsCellSolution H p c v)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω : CauchyAdmissible (fun y w => lagrangianOfHamiltonian H (ε⁻¹ • y) w) x t ω) :
    inner ℝ p (x - path x t ω 0) + ε * (v (ε⁻¹ • x) - v (ε⁻¹ • path x t ω 0)) ≤
      (∫ r in (0 : ℝ)..t, lagrangianOfHamiltonian H (ε⁻¹ • path x t ω r) (ω r)) + t * c :=
  action_inequality_cauchyAdmissible_of_static (IsTonelliHamiltonian.bdd_ball hH)
    (fun R _ => hH.uniformContinuousOn_ball R) (IsTonelliHamiltonian.convexOn hH hT)
    (IsTonelliHamiltonian.superlinear hH hT) p c hvL hvc.1 hε ht hω

end PDEBase.HamiltonJacobi

end
