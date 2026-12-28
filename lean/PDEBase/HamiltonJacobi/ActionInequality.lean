/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.BumpKernel
import AnalysisBase.Sobolev.LipschitzMollification
import PDEBase.HamiltonJacobi.ConvexSubsolutions
import PDEBase.HamiltonJacobi.LagrangianOfHamiltonian
import PDEBase.HamiltonJacobi.HamiltonianBounds

/-!
# Lipschitz Subsolutions and the Action Inequality Along Lipschitz Curves

This file formalizes two results from Chapter 6 (`chapter-convextorus.tex`) of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*:

* **Lemma 6.14 with Remark 6.15** (`lem: any Lip curve` and `rem: any Lip curve`,
  `chapter-convextorus.tex`, lines 741–790):
  `action_inequality_of_isStaticViscositySubsolution` — if `v` is a Lipschitz static viscosity
  subsolution of `H(y, p + Dv) - c = 0` on `ℝⁿ`, then for every `T > 0` and every Lipschitz curve
  `γ` on `[-T, 0]`,
  `⟪p, γ(0) - γ(-T)⟫ + v(γ(0)) - v(γ(-T)) ≤ ∫ t in (-T)..0, (L(γ(t), γ'(t)) + c)`.
* **Theorem 6.27** (`thm: characterization of Lip subsolutions`, `chapter-convextorus.tex`,
  lines 1395–1440):
  `isStaticViscositySubsolution_tfae_action_inequality` — equivalence of (i) `v` is a static
  viscosity subsolution of `H(y, p + Dv) - c = 0`, (ii) `H(y, p + ∇v(y)) ≤ c` a.e., and
  (iii) the action inequality holds for every `T > 0` and every Lipschitz curve `γ` on `[-T, 0]`.

We also expose `intervalIntegrable_lagrangian_comp_lipschitz`, ensuring that the action integral
along any Lipschitz curve is genuinely integrable (not vacuous).

## Conventions

* `L = lagrangianOfHamiltonian H` (`PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`).
* The level `c : ℝ` replaces the effective Hamiltonian `H̄(p)` in the book, since neither proof
  uses anything about `H̄(p)` beyond it being a constant right-hand side.
* The hypotheses on `H` (`hH_bdd`, `hH_uc`, `hH_conv`, `hH_sup`) and `v` (`LipschitzWith K v`) are
  weaker than the periodic `C²` uniformly convex assumption (`eq: H Tonelli`, lines 630–635), so
  the theorems are strictly stronger than the book's statements while following the book's proofs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Lp AnalysisBase.Sobolev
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

/-! ### Clamping a Lipschitz curve on `[-T, 0]` to all of `ℝ` -/

private def clampIcc (T t : ℝ) : ℝ := max (-T) (min t 0)

private lemma clampIcc_mem {T : ℝ} (hT : 0 < T) (t : ℝ) : clampIcc T t ∈ Set.Icc (-T) 0 := by
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma clampIcc_eq_self {T t : ℝ} (ht : t ∈ Set.Icc (-T) 0) : clampIcc T t = t := by
  unfold clampIcc
  rw [min_eq_left ht.2, max_eq_right ht.1]

private lemma lipschitzWith_clampIcc (T : ℝ) : LipschitzWith 1 (clampIcc T) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clampIcc]
  have hmin : |min s 0 - min t 0| ≤ |s - t| := by
    rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht | ht
    · simp only [min_eq_left hs, min_eq_left ht, le_rfl]
    · simp only [min_eq_left hs, min_eq_right ht, sub_zero]
      rw [abs_of_nonpos hs, abs_of_nonpos (by linarith)]
      linarith
    · simp only [min_eq_right hs, min_eq_left ht, zero_sub, abs_neg]
      rw [abs_of_nonpos ht, abs_of_nonneg (by linarith)]
      linarith
    · simp only [min_eq_right hs, min_eq_right ht, sub_self, abs_zero, abs_nonneg]
  have hmax : ∀ a b : ℝ, |max (-T) a - max (-T) b| ≤ |a - b| := by
    intro a b
    rcases le_total (-T) a with ha | ha <;> rcases le_total (-T) b with hb | hb
    · simp only [max_eq_right ha, max_eq_right hb, le_rfl]
    · simp only [max_eq_right ha, max_eq_left hb]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · simp only [max_eq_left ha, max_eq_right hb]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp only [max_eq_left ha, max_eq_left hb, sub_self, abs_zero, abs_nonneg]
  exact (hmax _ _).trans hmin

private lemma norm_deriv_le_of_lipschitzWith {n : ℕ} {M : NNReal} {f : ℝ → E n}
    (hf : LipschitzWith M f) {t : ℝ} (hd : DifferentiableAt ℝ f t) :
    ‖deriv f t‖ ≤ (M : ℝ) := by
  have htend : Tendsto (fun h : ℝ => ‖h⁻¹ • (f (t + h) - f t)‖) (𝓝[>] 0) (𝓝 ‖deriv f t‖) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun h (hh : h ∈ Set.Ioi (0 : ℝ)) => ne_of_gt hh))
    exact h1.norm
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
  have hlip : ‖f (t + h) - f t‖ ≤ (M : ℝ) * ‖(t + h) - t‖ := by
    simpa only [dist_eq_norm] using hf.dist_le_mul (t + h) t
  have hsub : (t + h) - t = h := by ring
  rw [hsub, Real.norm_eq_abs, abs_of_pos hh] at hlip
  calc h⁻¹ * ‖f (t + h) - f t‖ ≤ h⁻¹ * ((M : ℝ) * h) :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hh.le)
    _ = (M : ℝ) := by field_simp [ne_of_gt hh]

private lemma ae_differentiableAt_and_norm_deriv_le {n : ℕ} {T : ℝ} (hT : 0 < T)
    {M : NNReal} {γ : ℝ → E n} (hγ : LipschitzOnWith M γ (Set.Icc (-T) 0)) :
    ∀ᵐ t ∂volume.restrict (Set.Ioc (-T) 0),
      t ∈ Set.Ioo (-T) 0 ∧ DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ (M : ℝ) := by
  let γ_ext : ℝ → E n := fun t => γ (clampIcc T t)
  have hγ_ext : LipschitzWith M γ_ext := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    have h1 := hγ.dist_le_mul (clampIcc T s) (clampIcc_mem hT s)
      (clampIcc T t) (clampIcc_mem hT t)
    have h2 := (lipschitzWith_clampIcc T).dist_le_mul s t
    simp only [NNReal.coe_one, one_mul] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 M.coe_nonneg)
  have hae_diff : ∀ᵐ t ∂volume.restrict (Set.Ioc (-T) 0), DifferentiableAt ℝ γ_ext t :=
    ae_restrict_of_ae hγ_ext.ae_differentiableAt
  have hae_ne : ∀ᵐ t ∂volume.restrict (Set.Ioc (-T) 0), t ≠ (0 : ℝ) := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp
  have hae_mem : ∀ᵐ t ∂volume.restrict (Set.Ioc (-T) 0), t ∈ Set.Ioc (-T) 0 :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hae_mem, hae_ne, hae_diff] with t ht_mem ht_ne ht_diff
  have ht_Ioo : t ∈ Set.Ioo (-T) 0 := ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht_ne⟩
  have heq : γ =ᶠ[𝓝 t] γ_ext := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_Ioo] with s hs
    exact (congrArg γ (clampIcc_eq_self ⟨hs.1.le, hs.2.le⟩)).symm
  have hd : DifferentiableAt ℝ γ t := ht_diff.congr_of_eventuallyEq heq
  have hdeq : deriv γ t = deriv γ_ext t := heq.deriv_eq
  refine ⟨ht_Ioo, hd, ?_⟩
  rw [hdeq]
  exact norm_deriv_le_of_lipschitzWith hγ_ext ht_diff

/-! ### Integrability of the Lagrangian along a Lipschitz curve -/

/-- **Integrability of `L(γ(t), γ'(t)) + c` along a Lipschitz curve** (implicit in Tran,
Chapter 6, Lemma 6.14, `chapter-convextorus.tex`, lines 744–748):
under `hH_bdd`, `hH_uc`, `hH_conv`, `hH_sup`, for any `T > 0` and any `M`-Lipschitz curve `γ` on
`[-T, 0]`, the integrand `t ↦ lagrangianOfHamiltonian H (γ t) (deriv γ t) + c` is
`IntervalIntegrable` on `(-T)..0`. -/
theorem intervalIntegrable_lagrangian_comp_lipschitz {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → K * ‖q‖ ≤ H x q)
    {T : ℝ} (hT : 0 < T) (c : ℝ)
    {M : NNReal} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : LipschitzOnWith M γ (Set.Icc (-T) 0)) :
    IntervalIntegrable
      (fun t => lagrangianOfHamiltonian H (γ t) (deriv γ t) + c)
      MeasureTheory.volume (-T) 0 := by
  have hL_cont : Continuous (Function.uncurry (lagrangianOfHamiltonian H)) :=
    continuous_of_uniformContinuousOn_balls fun R hR =>
      lagrangianOfHamiltonian_uniformContinuousOn_ball hH_bdd hH_uc hH_conv hH_sup hR
  obtain ⟨ML, hML⟩ := lagrangianOfHamiltonian_bounded_on_ball hH_bdd hH_conv hH_sup
    (R := (M : ℝ) + 1) (by positivity)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  have hγ_asm : AEStronglyMeasurable γ (volume.restrict (Set.Ioc (-T) 0)) :=
    (hγ.continuousOn.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hdγ_asm : AEStronglyMeasurable (deriv γ) (volume.restrict (Set.Ioc (-T) 0)) :=
    (aestronglyMeasurable_deriv γ (volume.restrict (Set.Ioc (-T) 0)))
  have hcomp_asm : AEStronglyMeasurable
      (fun t => lagrangianOfHamiltonian H (γ t) (deriv γ t) + c)
      (volume.restrict (Set.Ioc (-T) 0)) :=
    (hL_cont.comp_aestronglyMeasurable (hγ_asm.prodMk hdγ_asm)).add aestronglyMeasurable_const
  have hconst_int : IntegrableOn (fun _ : ℝ => ML + |c|) (Set.Ioc (-T) 0) volume :=
    integrableOn_const (by simp)
  refine hconst_int.mono' hcomp_asm ?_
  filter_upwards [ae_differentiableAt_and_norm_deriv_le hT hγ] with t ⟨_, _, hdt_le⟩
  rw [Real.norm_eq_abs]
  calc |lagrangianOfHamiltonian H (γ t) (deriv γ t) + c|
      ≤ |lagrangianOfHamiltonian H (γ t) (deriv γ t)| + |c| := abs_add_le _ _
    _ ≤ ML + |c| := by linarith [hML (γ t) (deriv γ t) (by linarith)]

/-! ### Item 1: Lemma 6.14 with Remark 6.15 -/

/-- **Lemma 6.14 with Remark 6.15** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
labels `lem: any Lip curve` and `rem: any Lip curve`, `chapter-convextorus.tex`, lines 741–790):
for a Hamiltonian `H` that is bounded and uniformly continuous on `ℝⁿ × B(0, R)` for all `R > 0`,
convex in `p`, and uniformly superlinear, with Legendre transform `L = lagrangianOfHamiltonian H`,
fix `p ∈ ℝⁿ` and `c ∈ ℝ` (replacing `H̄(p)` in the book). If `v : ℝⁿ → ℝ` is `K`-Lipschitz and is
a static viscosity subsolution of `H(y, p + Dv) - c = 0` on `ℝⁿ`, then for every `T > 0` and
every Lipschitz curve `γ` on `[-T, 0]`,
`⟪p, γ(0) - γ(-T)⟫ + v(γ(0)) - v(γ(-T)) ≤ ∫ t in (-T)..0, (L(γ(t), γ'(t)) + c)`. -/
theorem action_inequality_of_isStaticViscositySubsolution {n : ℕ} {K : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ L : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → L * ‖q‖ ≤ H x q)
    (p : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : LipschitzWith K v)
    (hsub : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v)
    {T : ℝ} (hT : 0 < T) {M : NNReal} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : LipschitzOnWith M γ (Set.Icc (-T) 0)) :
    inner ℝ p (γ 0 - γ (-T)) + v (γ 0) - v (γ (-T)) ≤
      ∫ t in (-T)..0, (lagrangianOfHamiltonian H (γ t) (deriv γ t) + c) := by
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
  -- Step 3: Apply Fenchel inequality + FTC along γ for each k
  have hint_L := intervalIntegrable_lagrangian_comp_lipschitz hH_bdd hH_uc hH_conv hH_sup hT c hγ
  have hineq_k : ∀ k : ℕ,
      inner ℝ p (γ 0 - γ (-T)) + vSeq k (γ 0) - vSeq k (γ (-T)) ≤
        (∫ t in (-T)..0, (lagrangianOfHamiltonian H (γ t) (deriv γ t) + c)) +
          T * (1 / ((k : ℝ) + 1)) := by
    intro k
    let Fk : ℝ → ℝ := fun t => inner ℝ p (γ t) + vSeq k (γ t)
    have hFk_lip : LipschitzOnWith ((‖p‖₊ + K) * M) Fk (Set.uIcc (-T) 0) := by
      rw [Set.uIcc_of_le (by linarith)]
      have h1 : LipschitzOnWith (‖p‖₊ * M) (fun t => inner ℝ p (γ t)) (Set.Icc (-T) 0) :=
        (innerSL ℝ p).lipschitzWith.comp_lipschitzOnWith hγ |>.weaken (by
          have hnorm : ‖innerSL ℝ p‖₊ ≤ ‖p‖₊ := by
            change (‖innerSL ℝ p‖ : ℝ) ≤ ‖p‖
            exact (innerSL ℝ p).opNorm_le_bound (norm_nonneg p)
              (fun w => by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm p w)
          exact mul_le_mul_of_nonneg_right hnorm M.coe_nonneg)
      have h2 : LipschitzOnWith (K * M) (fun t => vSeq k (γ t)) (Set.Icc (-T) 0) :=
        (hvSeq_lip k).comp_lipschitzOnWith hγ
      simpa only [add_mul] using h1.add h2
    have hFk_ac : AbsolutelyContinuousOnInterval Fk (-T) 0 :=
      hFk_lip.absolutelyContinuousOnInterval
    have hFTC : ∫ t in (-T)..0, deriv Fk t =
        inner ℝ p (γ 0 - γ (-T)) + vSeq k (γ 0) - vSeq k (γ (-T)) := by
      rw [hFk_ac.integral_deriv_eq_sub]
      dsimp only [Fk]
      rw [inner_sub_right]
      ring
    have hae_le : ∀ᵐ t ∂volume.restrict (Set.Ioc (-T) 0),
        deriv Fk t ≤
          (lagrangianOfHamiltonian H (γ t) (deriv γ t) + c) + 1 / ((k : ℝ) + 1) := by
      filter_upwards [ae_differentiableAt_and_norm_deriv_le hT hγ] with t ⟨_, hγ_diff, _⟩
      have hd1 : HasDerivAt (fun s => inner ℝ p (γ s)) (inner ℝ p (deriv γ t)) t :=
        (innerSL ℝ p).hasFDerivAt.comp_hasDerivAt t hγ_diff.hasDerivAt
      have hd2 : HasDerivAt (fun s => vSeq k (γ s))
          (inner ℝ (gradient (vSeq k) (γ t)) (deriv γ t)) t := by
        have hv_diff : DifferentiableAt ℝ (vSeq k) (γ t) :=
          (hvSeq_smooth k).differentiable (by simp) (γ t)
        have hcomp := hv_diff.hasFDerivAt.comp_hasDerivAt t hγ_diff.hasDerivAt
        have hgrad_apply : fderiv ℝ (vSeq k) (γ t) (deriv γ t) =
            inner ℝ (gradient (vSeq k) (γ t)) (deriv γ t) := by
          rw [gradient]
          exact (InnerProductSpace.toDual_symm_apply).symm
        rwa [hgrad_apply] at hcomp
      have hdFk : deriv Fk t = inner ℝ (p + gradient (vSeq k) (γ t)) (deriv γ t) := by
        have hdadd : HasDerivAt Fk
            (inner ℝ p (deriv γ t) + inner ℝ (gradient (vSeq k) (γ t)) (deriv γ t)) t :=
          hd1.add hd2
        rw [hdadd.deriv, inner_add_left]
      rw [hdFk]
      have hfenchel := fenchel_ineq_lagrangianOfHamiltonian hH_bdd hH_conv hH_sup
        (γ t) (p + gradient (vSeq k) (γ t)) (deriv γ t)
      have hpde := hvSeq_pde k (γ t)
      linarith
    have hint_rhs : IntervalIntegrable
        (fun t => (lagrangianOfHamiltonian H (γ t) (deriv γ t) + c) + 1 / ((k : ℝ) + 1))
        volume (-T) 0 :=
      hint_L.add intervalIntegrable_const
    have hae_le_Icc : ∀ᵐ t ∂volume.restrict (Set.Icc (-T) 0),
        deriv Fk t ≤
          (lagrangianOfHamiltonian H (γ t) (deriv γ t) + c) + 1 / ((k : ℝ) + 1) := by
      rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    have hmono := intervalIntegral.integral_mono_ae_restrict (by linarith)
      hFk_ac.intervalIntegrable_deriv hint_rhs hae_le_Icc
    rw [hFTC, intervalIntegral.integral_add hint_L intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hsub0 : (0 : ℝ) - (-T) = T := by ring
    rw [hsub0] at hmono
    exact hmono
  -- Step 4: Pass to the limit k → ∞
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
  have hlhs_tend : Tendsto
      (fun k => inner ℝ p (γ 0 - γ (-T)) + vSeq k (γ 0) - vSeq k (γ (-T)))
      atTop (𝓝 (inner ℝ p (γ 0 - γ (-T)) + v (γ 0) - v (γ (-T)))) :=
    (tendsto_const_nhds.add (hvSeq_tend (γ 0))).sub (hvSeq_tend (γ (-T)))
  have hrhs_tend : Tendsto
      (fun k : ℕ => (∫ t in (-T)..0, (lagrangianOfHamiltonian H (γ t) (deriv γ t) + c)) +
        T * (1 / ((k : ℝ) + 1)))
      atTop (𝓝 ((∫ t in (-T)..0, (lagrangianOfHamiltonian H (γ t) (deriv γ t) + c)) + 0)) := by
    refine tendsto_const_nhds.add ?_
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := T)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hineq_k)
  simpa only [add_zero] using hlim

/-! ### Item 2: Theorem 6.27 (Characterization of Lipschitz subsolutions) -/

private lemma tendsto_avg_integral_left {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ s in (-T)..0, g s) (𝓝[>] 0) (𝓝 (g 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (half_pos hε)
  have hmem : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ_pos
  filter_upwards [hmem] with T ⟨hT_pos, hT_lt⟩
  rw [Real.dist_eq]
  have hint_g : IntervalIntegrable g volume (-T) 0 := hg.intervalIntegrable (-T) 0
  have hrew : (1 / T) * (∫ s in (-T)..0, g s) - g 0 =
      (1 / T) * ∫ s in (-T)..0, (g s - g 0) := by
    rw [intervalIntegral.integral_sub hint_g intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [ne_of_gt hT_pos]
    ring
  rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hT_pos)]
  have hbound : |∫ s in (-T)..0, (g s - g 0)| ≤ (ε / 2) * T := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := 0)
      (f := fun s => g s - g 0) (C := ε / 2) (by
        intro s hs
        rw [Set.uIoc_of_le (by linarith)] at hs
        have hds : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonpos hs.2]
          linarith [hs.1]
        simpa [Real.norm_eq_abs, Real.dist_eq] using (hδ hds).le)
    rw [Real.norm_eq_abs, zero_sub, neg_neg, abs_of_pos hT_pos] at hnorm
    exact hnorm
  calc (1 / T) * |∫ s in (-T)..0, (g s - g 0)|
      ≤ (1 / T) * ((ε / 2) * T) := mul_le_mul_of_nonneg_left hbound (one_div_nonneg.mpr hT_pos.le)
    _ = ε / 2 := by field_simp [ne_of_gt hT_pos]
    _ < ε := half_lt_self hε

/-- **Theorem 6.27** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: characterization of Lip subsolutions`, `chapter-convextorus.tex`, lines 1395–1440):
for `H` bounded and uniformly continuous on `ℝⁿ × B(0, R)` for all `R > 0`, convex in `p`, and
uniformly superlinear, with `L = lagrangianOfHamiltonian H`, fixed `p ∈ ℝⁿ` and `c ∈ ℝ`
(replacing `H̄(p)` in the book), and `K`-Lipschitz `v : ℝⁿ → ℝ`, the following are equivalent:
(i) `v` is a static viscosity subsolution of `H(y, p + Dv) - c = 0` on `ℝⁿ`;
(ii) `H(y, p + ∇v(y)) ≤ c` for Lebesgue-almost every `y ∈ ℝⁿ`;
(iii) for every `T > 0` and every Lipschitz curve `γ` on `[-T, 0]`,
`⟪p, γ(0) - γ(-T)⟫ + v(γ(0)) - v(γ(-T)) ≤ ∫ t in (-T)..0, (L(γ(t), γ'(t)) + c)`. -/
theorem isStaticViscositySubsolution_tfae_action_inequality {n : ℕ} {K : NNReal}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x q, ‖q‖ < R → |H x q| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ L : ℝ, ∃ R : ℝ, ∀ x q, R ≤ ‖q‖ → L * ‖q‖ ≤ H x q)
    (p : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : LipschitzWith K v) :
    List.TFAE
      [ IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v,
        ∀ᵐ y ∂MeasureTheory.volume, H y (p + gradient v y) ≤ c,
        ∀ (T : ℝ), 0 < T → ∀ (M : NNReal) (γ : ℝ → EuclideanSpace ℝ (Fin n)),
          LipschitzOnWith M γ (Set.Icc (-T) 0) →
            inner ℝ p (γ 0 - γ (-T)) + v (γ 0) - v (γ (-T)) ≤
              ∫ t in (-T)..0, (lagrangianOfHamiltonian H (γ t) (deriv γ t) + c) ] := by
  have h12 : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v ↔
      ∀ᵐ y ∂volume, H y (p + gradient v y) ≤ c := by
    have h := isStaticViscositySubsolution_iff_ae_of_convex (lam := 0)
      (shifted_bdd hH_bdd p c) (shifted_uc hH_uc p c) (shifted_conv hH_conv p c) hv
    simpa only [zero_mul, zero_add, sub_nonpos] using h
  have h13 : IsStaticViscositySubsolution Set.univ (fun y _ q => H y (p + q) - c) v →
      ∀ (T : ℝ), 0 < T → ∀ (M : NNReal) (γ : ℝ → E n),
        LipschitzOnWith M γ (Set.Icc (-T) 0) →
          inner ℝ p (γ 0 - γ (-T)) + v (γ 0) - v (γ (-T)) ≤
            ∫ t in (-T)..0, (lagrangianOfHamiltonian H (γ t) (deriv γ t) + c) :=
    fun hsub T hT M γ hγ =>
      action_inequality_of_isStaticViscositySubsolution hH_bdd hH_uc hH_conv hH_sup
        p c hv hsub hT hγ
  have h32 : (∀ (T : ℝ), 0 < T → ∀ (M : NNReal) (γ : ℝ → E n),
      LipschitzOnWith M γ (Set.Icc (-T) 0) →
        inner ℝ p (γ 0 - γ (-T)) + v (γ 0) - v (γ (-T)) ≤
          ∫ t in (-T)..0, (lagrangianOfHamiltonian H (γ t) (deriv γ t) + c)) →
      ∀ᵐ y ∂volume, H y (p + gradient v y) ≤ c := by
    intro hact
    have hL_cont : Continuous (Function.uncurry (lagrangianOfHamiltonian H)) :=
      continuous_of_uniformContinuousOn_balls fun R hR =>
        lagrangianOfHamiltonian_uniformContinuousOn_ball hH_bdd hH_uc hH_conv hH_sup hR
    filter_upwards [hv.ae_differentiableAt] with x hx_diff
    have hsup_x : Superlinear (H x) := superlinear_of_uniform hH_sup x
    have hL_conv : ConvexOn ℝ Set.univ (lagrangianOfHamiltonian H x) :=
      convexOn_lagrangianOfHamiltonian (hH_conv x) hsup_x
    have hL_sup : Superlinear (lagrangianOfHamiltonian H x) :=
      superlinear_lagrangianOfHamiltonian (hH_conv x) hsup_x
    have hpoint : ∀ e : E n,
        inner ℝ e (p + gradient v x) - lagrangianOfHamiltonian H x e ≤ c := by
      intro e
      let γ : ℝ → E n := fun s => x + s • e
      have hγ_deriv : ∀ s, deriv γ s = e := fun s => by
        have hd : HasDerivAt γ e s :=
          (((hasDerivAt_id' s).smul_const e).const_add x).congr_deriv (one_smul ℝ e)
        exact hd.deriv
      have hγ_lip : ∀ T : ℝ, LipschitzOnWith ‖e‖₊ γ (Set.Icc (-T) 0) := by
        intro T
        refine (LipschitzWith.of_dist_le_mul fun s t => ?_).lipschitzOnWith
        simp only [γ, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
          Real.norm_eq_abs, coe_nnnorm, mul_comm]
        exact le_rfl
      have hineq_T : ∀ T : ℝ, 0 < T →
          inner ℝ p e + (v x - v (x - T • e)) / T ≤
            (1 / T) * ∫ s in (-T)..0, (lagrangianOfHamiltonian H (x + s • e) e + c) := by
        intro T hT
        have h := hact T hT ‖e‖₊ γ (hγ_lip T)
        simp only [γ, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg, hγ_deriv] at h
        have hsub : x - (x - T • e) = T • e := by abel
        rw [hsub, inner_smul_right] at h
        have hdiv := div_le_div_of_nonneg_right h hT.le
        have hTne : T ≠ 0 := ne_of_gt hT
        have hlhs : (T * inner ℝ p e + v x - v (x - T • e)) / T =
            inner ℝ p e + (v x - v (x - T • e)) / T := by
          field_simp [hTne]
          ring
        have hrhs : (∫ s in (-T)..0, (lagrangianOfHamiltonian H (x + s • e) e + c)) / T =
            (1 / T) * ∫ s in (-T)..0, (lagrangianOfHamiltonian H (x + s • e) e + c) := by
          field_simp [hTne]
        linarith
      -- Left-hand side limit as T → 0⁺
      have hline_deriv : HasDerivAt (fun s : ℝ => v (x + s • e))
          (inner ℝ (gradient v x) e) (0 : ℝ) := by
        have h1 : HasDerivAt (fun s : ℝ => x + s • e) e (0 : ℝ) :=
          (((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x).congr_deriv (one_smul ℝ e)
        have h2 := (show HasFDerivAt v (fderiv ℝ v x) (x + (0 : ℝ) • e) by
          simpa only [zero_smul, add_zero] using hx_diff.hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
        have hgrad : fderiv ℝ v x e = inner ℝ (gradient v x) e := by
          rw [gradient]
          exact (InnerProductSpace.toDual_symm_apply).symm
        rwa [hgrad] at h2
      have hslope_tend : Tendsto (fun T : ℝ => (v x - v (x - T • e)) / T)
          (𝓝[>] 0) (𝓝 (inner ℝ (gradient v x) e)) := by
        have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hline_deriv
        have hneg : Tendsto (fun T : ℝ => -T) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · simpa only [neg_zero] using
              (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
            exact neg_ne_zero.mpr (ne_of_gt hT)
        have h2 := h1.comp hneg
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
        simp only [Function.comp_apply, zero_add, zero_smul, add_zero, neg_smul,
          ← sub_eq_add_neg, smul_eq_mul]
        field_simp [ne_of_gt hT]
        ring
      have hlhs_tend : Tendsto (fun T : ℝ => inner ℝ p e + (v x - v (x - T • e)) / T)
          (𝓝[>] 0) (𝓝 (inner ℝ p e + inner ℝ (gradient v x) e)) :=
        tendsto_const_nhds.add hslope_tend
      -- Right-hand side limit as T → 0⁺
      have hg_cont : Continuous (fun s : ℝ => lagrangianOfHamiltonian H (x + s • e) e + c) :=
        (hL_cont.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
          continuous_const)).add continuous_const
      have hrhs_tend : Tendsto
          (fun T : ℝ => (1 / T) * ∫ s in (-T)..0, (lagrangianOfHamiltonian H (x + s • e) e + c))
          (𝓝[>] 0) (𝓝 (lagrangianOfHamiltonian H x e + c)) := by
        simpa only [zero_smul, add_zero] using tendsto_avg_integral_left hg_cont
      have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
        (eventually_nhdsWithin_of_forall fun T (hT : 0 < T) => hineq_T T hT)
      rw [real_inner_comm, inner_add_left]
      linarith
    -- Take supremum over e ∈ ℝⁿ using biconjugation
    rw [← lagrangianOfHamiltonian_biconjugate (hH_conv x) hsup_x (p + gradient v x),
      lagrangianOfHamiltonian_eq_iSup hL_conv hL_sup (p + gradient v x)]
    exact ciSup_le hpoint
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 → 3 := h13
  tfae_have 3 → 2 := h32
  tfae_finish

end PDEBase.HamiltonJacobi
