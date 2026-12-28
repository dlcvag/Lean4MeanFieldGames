/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.EffectiveHamiltonianFormulas
import PDEBase.HamiltonJacobi.EffectiveHamiltonian
import PDEBase.HamiltonJacobi.QuasiconvexSolutions
import AnalysisBase.Convex.SupergradientOperations
import PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex
import PDEBase.HamiltonJacobi.ConvexSolutions

/-!
# Comparison, Reflection, and Quasiconvex Symmetry for Cell Constants

This file develops basic comparison and symmetry lemmas for `IsCellConstant` and
`effectiveHamiltonian`, used in Section 4.6 (`chapter-periodic.tex`, lines 1445–2035) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*:

* **Reflection `v ↦ -v`**: `isCellConstant_neg_iff` (Tran's observation at `chapter2-HJ.tex`,
  lines 1243–1244).
* **Anti-coercive cell constants**: existence, uniqueness, and Lipschitz periodic cell solutions
  for `K(p) - V(y)` with `K → -∞` at infinity, via reflection and Theorem 4.3.
* **Rough bounds**: `⨅ y, K y p ≤ c ≤ ⨆ y, K y p` for any cell constant `c` (`chapter-periodic.tex`,
  Step 1 of Theorem 4.28, line 1520).
* **Constant shift, monotonicity, and sup-norm stability**: `isCellConstant_add_const_iff`,
  `effectiveHamiltonian_add_const`, `isCellConstant_le_effectiveHamiltonian`,
  `effectiveHamiltonian_mono`, `isCellConstant_le_of_antiCoercive`,
  `abs_effectiveHamiltonian_sub_le`, `abs_isCellConstant_sub_le_of_antiCoercive`.
* **Separable continuous lower bound**: `continuous_le_effectiveHamiltonian` (a continuous function
  below `H(y, ·)` everywhere bounds `H̄(p)` from below, used in Theorem 4.28 Step 1 and
  Corollaries 4.32–4.33).
* **Quasiconvex Barron–Jensen consequence for cell solutions and Corollary 4.19** (`cor: H bar even
  quasiconvex`, `chapter-periodic.tex`, lines 1186–1190): `eq_of_mem_frechetSubdiff_of_quasiconvex`,
  `effectiveHamiltonian_neg_of_quasiconvex` (proved by the packet's Barron–Jensen route rather than
  via the inf-max formula), `isCellConstant_neg_of_quasiconcave_even`, and
  `quasiconvexOn_effectiveHamiltonian` (via quasiconvex mollification and `Convex.integral_mem`).

## Main declarations

* `PDEBase.HamiltonJacobi.isCellConstant_neg_iff`
* `PDEBase.HamiltonJacobi.existsUnique_isCellConstant_of_antiCoercive`
* `PDEBase.HamiltonJacobi.exists_lipschitz_cell_solution_of_antiCoercive`
* `PDEBase.HamiltonJacobi.isCellConstant_rough_bounds`
* `PDEBase.HamiltonJacobi.isCellConstant_add_const_iff`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_add_const`
* `PDEBase.HamiltonJacobi.isCellConstant_le_effectiveHamiltonian`
* `PDEBase.HamiltonJacobi.effectiveHamiltonian_mono`
* `PDEBase.HamiltonJacobi.isCellConstant_le_of_antiCoercive`
* `PDEBase.HamiltonJacobi.abs_effectiveHamiltonian_sub_le`
* `PDEBase.HamiltonJacobi.abs_isCellConstant_sub_le_of_antiCoercive`
* `PDEBase.HamiltonJacobi.continuous_le_effectiveHamiltonian`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.eq_of_mem_frechetSubdiff_of_quasiconvex`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_neg_of_quasiconvex`
* `PDEBase.HamiltonJacobi.isCellConstant_neg_of_quasiconcave_even`
* `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.quasiconvexOn_effectiveHamiltonian`
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory AnalysisBase.Lp AnalysisBase.Sobolev
open AnalysisBase.Domains
open scoped NNReal RealInnerProductSpace Convolution

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Convex (frechetSubdiff_neg_iff)

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Private helpers -/

private lemma periodic_eq_shift {n : ℕ} {f : E n → ℝ} (hper : IsPeriodic f) (x : E n)
    (k : Fin n → ℤ) : f x = f (x - WithLp.toLp 2 (fun i => (k i : ℝ))) := by
  have := hper k (x - WithLp.toLp 2 (fun i => (k i : ℝ)))
  rwa [sub_add_cancel] at this

private lemma exists_isMax_isMin_of_periodic {n : ℕ} {v : E n → ℝ} (hv : Continuous v)
    (hper : IsPeriodic v) :
    (∃ x₀, ∀ x, v x ≤ v x₀) ∧ ∃ x₁, ∀ x, v x₁ ≤ v x := by
  have h0 : (0 : E n) ∈ cellCube n := fun i => by simp
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_cellCube n).exists_isMaxOn ⟨0, h0⟩ hv.continuousOn
  obtain ⟨x₁, -, hx₁⟩ := (isCompact_cellCube n).exists_isMinOn ⟨0, h0⟩ hv.continuousOn
  refine ⟨⟨x₀, fun x => ?_⟩, ⟨x₁, fun x => ?_⟩⟩
  · obtain ⟨k, hk⟩ := exists_cellCube_shift x
    rw [periodic_eq_shift hper x k]
    exact isMaxOn_iff.mp hx₀ _ hk
  · obtain ⟨k, hk⟩ := exists_cellCube_shift x
    rw [periodic_eq_shift hper x k]
    exact isMinOn_iff.mp hx₁ _ hk

private lemma frechetSuperdiff_neg_iff {n : ℕ} (u : E n → ℝ) (x p : E n) :
    -p ∈ AnalysisBase.Convex.frechetSubdiff (-u) x ↔
      p ∈ AnalysisBase.Convex.frechetSuperdiff u x := by
  have h := frechetSubdiff_neg_iff (-u) x (-p)
  simpa using h.symm

private lemma isPeriodicCoerciveHamiltonian_add_const {n : ℕ}
    {H : E n → E n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) (a : ℝ) :
    IsPeriodicCoerciveHamiltonian (fun y q => H y q + a) where
  continuous := hH.continuous.add continuous_const
  periodic k y q := by simp only [hH.periodic k y q]
  coercive M := by
    obtain ⟨R, hR⟩ := hH.coercive (M - a)
    exact ⟨R, fun y q hq => by have := hR y q hq; linarith⟩

private lemma isPeriodicCoerciveHamiltonian_reflect_sub {n : ℕ}
    {K V : E n → ℝ} (hK_cont : Continuous K)
    (hK_lim : Filter.Tendsto K (Filter.cocompact (E n)) Filter.atBot)
    (hV_cont : Continuous V) (hV_per : IsPeriodic V) :
    IsPeriodicCoerciveHamiltonian (fun y q => -K (-q) + V y) where
  continuous :=
    ((hK_cont.comp continuous_snd.neg).neg).add (hV_cont.comp continuous_fst)
  periodic k y q := by simp only [hV_per k y]
  coercive M := by
    obtain ⟨B, hB⟩ := (isBounded_range_of_periodic hV_cont hV_per).subset_closedBall (0 : ℝ)
    have hVB : ∀ y, -B ≤ V y := fun y => by
      have h1 := hB ⟨y, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
      exact (abs_le.mp h1).1
    have hlim : ∀ᶠ q in Bornology.cobounded (E n), K q ≤ -(M + B) := by
      rw [Metric.cobounded_eq_cocompact]
      exact hK_lim.eventually_le_atBot (-(M + B))
    rw [Filter.hasBasis_cobounded_norm.eventually_iff] at hlim
    obtain ⟨R, -, hR⟩ := hlim
    refine ⟨R, fun y q hq => ?_⟩
    have hq' : (-q) ∈ {x : E n | R ≤ ‖x‖} := by simpa using hq
    have hK_le := hR hq'
    linarith [hVB y]

private lemma isBounded_shift {n : ℕ}
    {H : E n → E n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (p : E n) (c : ℝ) :
    ∀ R > 0, ∃ M, ∀ y q, ‖q‖ < R → |H y (p + q) - c| ≤ M := by
  intro R _
  obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH (R + ‖p‖)
  refine ⟨B + |c|, fun y q hq => ?_⟩
  have hnorm : ‖p + q‖ ≤ R + ‖p‖ := by
    have := norm_add_le p q
    linarith [hq]
  calc
    |H y (p + q) - c| ≤ |H y (p + q)| + |c| := abs_sub _ _
    _ ≤ B + |c| := add_le_add (hB y (p + q) hnorm) le_rfl

private lemma uniformContinuousOn_shift {n : ℕ}
    {H : E n → E n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (p : E n) (c : ℝ) :
    ∀ R > 0, UniformContinuousOn (Function.uncurry fun y q => H y (p + q) - c)
      (Set.univ ×ˢ Metric.ball (0 : E n) R) := by
  intro R _
  have hshift : UniformContinuous (fun z : E n × E n => (z.1, p + z.2)) :=
    uniformContinuous_fst.prodMk (uniformContinuous_const.add uniformContinuous_snd)
  have hcomp : UniformContinuousOn (fun z : E n × E n => H z.1 (p + z.2))
      (Set.univ ×ˢ Metric.ball (0 : E n) R) := by
    refine (hH.uniformContinuousOn_ball (R + ‖p‖ + 1)).comp hshift.uniformContinuousOn ?_
    rintro ⟨y, q⟩ ⟨-, hq⟩
    refine ⟨Set.mem_univ _, ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hq ⊢
    have h := norm_add_le p q
    simp only at hq ⊢
    linarith
  exact (uniformContinuous_id.sub uniformContinuous_const).comp_uniformContinuousOn hcomp

private lemma quasiconvexOn_shift_const {n : ℕ} {f : E n → ℝ}
    (hf : QuasiconvexOn ℝ Set.univ f) (p : E n) (c : ℝ) :
    QuasiconvexOn ℝ Set.univ (fun q => f (p + q) - c) := by
  intro r a ha b hb s t hs ht hst
  refine ⟨Set.mem_univ _, ?_⟩
  have ha' : p + a ∈ {q ∈ Set.univ | f q ≤ r + c} :=
    ⟨Set.mem_univ _, by have := ha.2; dsimp only at this; linarith⟩
  have hb' : p + b ∈ {q ∈ Set.univ | f q ≤ r + c} :=
    ⟨Set.mem_univ _, by have := hb.2; dsimp only at this; linarith⟩
  have hmem := (hf (r + c)) ha' hb' hs ht hst
  have hp : p + (s • a + t • b) = s • (p + a) + t • (p + b) := by
    calc
      p + (s • a + t • b) = (1 : ℝ) • p + (s • a + t • b) := by rw [one_smul]
      _ = (s + t) • p + (s • a + t • b) := by rw [hst]
      _ = s • (p + a) + t • (p + b) := by module
  dsimp only
  rw [hp]
  have hf_le : f (s • (p + a) + t • (p + b)) ≤ r + c := hmem.2
  linarith

private lemma exists_modulus_shift {n : ℕ}
    {H : E n → E n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (p : E n) (K : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ y z q : E n, ‖z‖ ≤ r → ‖q‖ ≤ (K : ℝ) →
      |H (y - z) (p + q) - H y (p + q)| ≤ ε := by
  have huc := hH.uniformContinuousOn_ball (‖p‖ + K + 1)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  refine ⟨δ / 2, half_pos hδ_pos, fun y z q hz hq => ?_⟩
  have hpq : p + q ∈ Metric.ball (0 : E n) (‖p‖ + (K : ℝ) + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    have := norm_add_le p q
    linarith
  have hdist : dist (y - z, p + q) (y, p + q) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
    have hsub : y - z - y = -z := by abel
    rw [hsub, norm_neg]
    exact lt_of_le_of_lt hz (half_lt_self hδ_pos)
  exact (hδ (y - z, p + q) ⟨Set.mem_univ _, hpq⟩ (y, p + q) ⟨Set.mem_univ _, hpq⟩ hdist).le

private lemma effectiveHamiltonian_le_of_contDiff' {n : ℕ}
    {H : E n → E n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (p : E n) {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) (hφp : IsPeriodic φ) {c : ℝ}
    (hc : ∀ y, H y (p + gradient φ y) ≤ c) : effectiveHamiltonian hH p ≤ c :=
  (hH.isLeast_effectiveHamiltonian p).2
    ⟨φ, hφ.continuous, hφp,
      isStaticViscositySubsolution_of_contDiffOn isOpen_univ hφ.contDiffOn
        fun y _ => sub_nonpos.2 (hc y)⟩

private lemma exists_smooth_periodic_subsolution_of_quasiconvex {n : ℕ}
    {H : E n → E n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (hH_qconv : ∀ y, QuasiconvexOn ℝ Set.univ (H y))
    (p : E n) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ IsPeriodic w ∧
      ∀ y, H y (p + gradient w y) ≤ effectiveHamiltonian hH p + ε := by
  obtain ⟨c, v, K, hvL, hvP, -, hvSol⟩ := hH.exists_lipschitz_cell_solution p
  have hc_eq : effectiveHamiltonian hH p = c :=
    effectiveHamiltonian_eq_of_isCellConstant hH p ⟨v, hvL.continuous, hvP, hvSol⟩
  have hae : ∀ᵐ y ∂volume, H y (p + gradient v y) ≤ effectiveHamiltonian hH p := by
    filter_upwards [hvL.ae_differentiableAt] with y hy
    have heq := staticViscositySolution_eq_zero_of_differentiableAt hvSol trivial hy
    rw [hc_eq]
    linarith
  obtain ⟨r, hr_pos, hmod⟩ := exists_modulus_shift hH p K hε
  let ρ : E n → ℝ := bumpKernel volume r hr_pos
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ := bumpKernel_contDiff volume r hr_pos
  have hρ_1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by simp)
  have hρ_nn : ∀ z, 0 ≤ ρ z := bumpKernel_nonneg volume r hr_pos
  have hρ_supp : tsupport ρ ⊆ Metric.closedBall (0 : E n) r :=
    tsupport_bumpKernel volume r hr_pos
  have hρ_int : ∫ z, ρ z = 1 := integral_bumpKernel volume r hr_pos
  have hρ_comp : HasCompactSupport ρ := hasCompactSupport_bumpKernel volume r hr_pos
  let w : E n → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_mollify_lipschitz hvL hρ_cd hρ_supp
  have hw_per : IsPeriodic w := by
    intro k x
    have hconvol : ∀ z, w z = ∫ y, ρ y * v (z - y) := fun z => by simp [w, convolution_def]
    rw [hconvol, hconvol]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [add_sub_right_comm, hvP k (x - y)]
  obtain ⟨_, _, hgrad_loc, hgrad_ae, _⟩ := lipschitz_weak_gradient hvL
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
  refine ⟨w, hw_cd, hw_per, fun y => ?_⟩
  have hρ_int_fun : Integrable ρ volume := hρ_1.continuous.integrable_of_hasCompactSupport hρ_comp
  let μ : Measure (E n) := volume.withDensity (fun z => ENNReal.ofReal (ρ z))
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int_fun (Eventually.of_forall hρ_nn),
      hρ_int, ENNReal.ofReal_one]
  have hdens_meas : Measurable (fun z => ENNReal.ofReal (ρ z)) :=
    ENNReal.measurable_ofReal.comp hρ_1.continuous.measurable
  have hdens_lt_top : ∀ᵐ z ∂volume, ENNReal.ofReal (ρ z) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hmp : MeasurePreserving (fun z : E n => y - z) volume volume :=
    Measure.measurePreserving_sub_left volume y
  have hgrad_sub_asm : AEStronglyMeasurable (fun z => gradient v (y - z)) volume :=
    hgrad_asm.comp_measurePreserving hmp
  have hgrad_sub_norm : ∀ᵐ z ∂volume, ‖gradient v (y - z)‖ ≤ (K : ℝ) :=
    hmp.quasiMeasurePreserving.ae hgrad_norm
  have hae_sub : ∀ᵐ z ∂volume, H (y - z) (p + gradient v (y - z)) ≤ effectiveHamiltonian hH p :=
    hmp.quasiMeasurePreserving.ae hae
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous volume _
  have hgrad_int_μ : Integrable (fun z => gradient v (y - z)) μ :=
    Integrable.of_bound (hgrad_sub_asm.mono_ac hμ_ac) (K : ℝ) (hμ_ac.ae_le hgrad_sub_norm)
  let S : Set (E n) := {q : E n | H y (p + q) ≤ effectiveHamiltonian hH p + ε}
  have hS_conv : Convex ℝ S := by
    simpa [S] using quasiconvexOn_shift_const (hH_qconv y) p 0 (effectiveHamiltonian hH p + ε)
  have hS_closed : IsClosed S :=
    isClosed_le
      (hH.continuous.comp (continuous_const.prodMk (continuous_const.add continuous_id)))
      continuous_const
  have hS_ae : ∀ᵐ z ∂μ, gradient v (y - z) ∈ S := by
    rw [MeasureTheory.ae_withDensity_iff hdens_meas]
    filter_upwards [hgrad_sub_norm, hae_sub] with z hz_norm hz_sub hdens_ne
    have hρ_pos : 0 < ρ z := by
      by_contra hnot
      exact hdens_ne (ENNReal.ofReal_of_nonpos (not_lt.mp hnot))
    have hz_tsupp : z ∈ tsupport ρ := by
      by_contra hz_not
      exact hρ_pos.ne' (image_eq_zero_of_notMem_tsupport hz_not)
    have hz_ball : ‖z‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hρ_supp hz_tsupp
    have hdiff := (abs_le.mp (hmod y z (gradient v (y - z)) hz_ball hz_norm)).1
    change H y (p + gradient v (y - z)) ≤ effectiveHamiltonian hH p + ε
    linarith
  have hint_mem : (∫ z, gradient v (y - z) ∂μ) ∈ S :=
    hS_conv.integral_mem hS_closed hS_ae hgrad_int_μ
  have hint_eq : (∫ z, gradient v (y - z) ∂μ) = gradient w y := by
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt_top,
      gradient_mollify_eq_integral_sub hvL hρ_1 hρ_supp y]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hρ_nn z)]
  rw [hint_eq] at hint_mem
  exact hint_mem

/-! ### Reflection of the cell problem -/

/-- **Reflection of cell constants** (no printed source in `chapter-periodic.tex`; Tran's second
observation at `chapter2-HJ.tex`, lines 1243–1244, and Step 3 of Theorem 4.28 at
`chapter-periodic.tex`, lines 1579–1584):
`c` is a cell constant for `K` at `p` if and only if `-c` is a cell constant for the reflected
Hamiltonian `(y, q) ↦ -K y (-q)` at `-p`, via `v ↦ -v`. -/
theorem isCellConstant_neg_iff {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    IsCellConstant K p c ↔ IsCellConstant (fun y q => -K y (-q)) (-p) (-c) := by
  have forward : ∀ (M : E n → E n → ℝ) (q : E n) (d : ℝ),
      IsCellConstant M q d → IsCellConstant (fun y r => -M y (-r)) (-q) (-d) := by
    rintro M q d ⟨v, hvc, hvp, hv_sol⟩
    refine ⟨-v, hvc.neg, fun k y => ?_, ?_, ?_⟩
    · simp only [Pi.neg_apply, hvp k y]
    · intro y _ r hr
      have hr' : -r ∈ AnalysisBase.Convex.frechetSubdiff v y :=
        (frechetSubdiff_neg_iff v y (-r)).mp (by simpa using hr)
      have hge := hv_sol.2.nonneg trivial hr'
      have harg : -(-q + r) = q + -r := by abel
      dsimp only
      rw [harg]
      linarith
    · intro y _ r hr
      have hr' : -r ∈ AnalysisBase.Convex.frechetSuperdiff v y :=
        (frechetSuperdiff_neg_iff v y (-r)).mp (by simpa using hr)
      have hle := hv_sol.1.le_zero trivial hr'
      have harg : -(-q + r) = q + -r := by abel
      dsimp only
      rw [harg]
      linarith
  refine ⟨forward K p c, fun h => ?_⟩
  have h' := forward (fun y r => -K y (-r)) (-p) (-c) h
  simpa using h'

/-! ### Anti-coercive cell constants -/

/-- **Existence and uniqueness of the cell constant for anti-coercive Hamiltonians** (no printed
source; used throughout Section 4.6 of `chapter-periodic.tex`, starting at `thm:rep1`, line 1493):
if `K : ℝⁿ → ℝ` is continuous with `K(q) → -∞` as `|q| → ∞` and `V : ℝⁿ → ℝ` is continuous and
periodic, then `(y, q) ↦ K q - V y` has a unique cell constant at every `p ∈ ℝⁿ`. -/
theorem existsUnique_isCellConstant_of_antiCoercive {n : ℕ}
    {K V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK_cont : Continuous K)
    (hK_lim : Filter.Tendsto K (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atBot)
    (hV_cont : Continuous V) (hV_per : AnalysisBase.Domains.IsPeriodic V)
    (p : EuclideanSpace ℝ (Fin n)) :
    ∃! c : ℝ, IsCellConstant (fun y q => K q - V y) p c := by
  let K' : E n → E n → ℝ := fun y q => -K (-q) + V y
  have hK' : IsPeriodicCoerciveHamiltonian K' :=
    isPeriodicCoerciveHamiltonian_reflect_sub hK_cont hK_lim hV_cont hV_per
  obtain ⟨c', hc', huniq⟩ := hK'.existsUnique_isCellConstant (-p)
  have hK'_eq : (fun y q => -(K (-q) - V y)) = K' :=
    funext fun y => funext fun q => by dsimp only [K']; ring
  have hrefl : ∀ d : ℝ,
      IsCellConstant (fun y q => K q - V y) p d ↔ IsCellConstant K' (-p) (-d) := by
    intro d
    simpa only [hK'_eq] using isCellConstant_neg_iff (fun y q => K q - V y) p d
  refine ⟨-c', (hrefl (-c')).mpr (by simpa using hc'), fun d hd => ?_⟩
  have hd' := huniq (-d) ((hrefl d).mp hd)
  linarith

/-- **Lipschitz periodic cell solution for anti-coercive Hamiltonians** (no printed source; used in
Step 3 of Theorem 4.28 at `chapter-periodic.tex`, lines 1579–1584):
every cell constant `c` of an anti-coercive Hamiltonian `K(q) - V(y)` at `p` admits a globally
Lipschitz periodic viscosity solution vanishing at `0`. -/
theorem exists_lipschitz_cell_solution_of_antiCoercive {n : ℕ}
    {K V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK_cont : Continuous K)
    (hK_lim : Filter.Tendsto K (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atBot)
    (hV_cont : Continuous V) (hV_per : AnalysisBase.Domains.IsPeriodic V)
    (p : EuclideanSpace ℝ (Fin n)) {c : ℝ}
    (hc : IsCellConstant (fun y q => K q - V y) p c) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (L : NNReal),
      LipschitzWith L v ∧ AnalysisBase.Domains.IsPeriodic v ∧ v 0 = 0 ∧
        IsCellSolution (fun y q => K q - V y) p c v := by
  let K' : E n → E n → ℝ := fun y q => -K (-q) + V y
  have hK' : IsPeriodicCoerciveHamiltonian K' :=
    isPeriodicCoerciveHamiltonian_reflect_sub hK_cont hK_lim hV_cont hV_per
  obtain ⟨c', v', L, hv'L, hv'P, hv'0, hv'sol⟩ := hK'.exists_lipschitz_cell_solution (-p)
  have hc_refl : IsCellConstant K' (-p) (-c) := by
    have heq : (fun y q => -(K (-q) - V y)) = K' :=
      funext fun y => funext fun q => by dsimp only [K']; ring
    simpa only [heq] using (isCellConstant_neg_iff (fun y q => K q - V y) p c).mp hc
  have hc'_eq : c' = -c :=
    isCellConstant_unique hK' (-p) ⟨v', hv'L.continuous, hv'P, hv'sol⟩ hc_refl
  refine ⟨-v', L, ?_, fun k y => by simp only [Pi.neg_apply, hv'P k y], by simp [hv'0], ?_, ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    simpa [Real.dist_eq, abs_sub_comm] using hv'L.dist_le_mul a b
  · intro y _ q hq
    have hq' : -q ∈ AnalysisBase.Convex.frechetSubdiff v' y :=
      (frechetSubdiff_neg_iff v' y (-q)).mp (by simpa using hq)
    have hge := hv'sol.2.nonneg trivial hq'
    have harg : -p + -q = -(p + q) := by abel
    dsimp only [K'] at hge
    rw [hc'_eq, harg, neg_neg] at hge
    dsimp only
    linarith
  · intro y _ q hq
    have hq' : -q ∈ AnalysisBase.Convex.frechetSuperdiff v' y :=
      (frechetSuperdiff_neg_iff v' y (-q)).mp (by simpa using hq)
    have hle := hv'sol.1.le_zero trivial hq'
    have harg : -p + -q = -(p + q) := by abel
    dsimp only [K'] at hle
    rw [hc'_eq, harg, neg_neg] at hle
    dsimp only
    linarith

/-! ### Rough bounds for general cell constants -/

/-- **Rough bounds for any cell constant** (no printed general statement; used in Step 1 of
Theorem 4.28, `chapter-periodic.tex`, line 1520, generalizing `effectiveHamiltonian_rough_bounds`
without coercivity):
if `y ↦ K y p` is continuous and `ℤⁿ`-periodic and `IsCellConstant K p c`, then
`⨅ y, K y p ≤ c ≤ ⨆ y, K y p`. -/
theorem isCellConstant_rough_bounds {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hK_cont : Continuous (fun y => K y p))
    (hK_per : AnalysisBase.Domains.IsPeriodic (fun y => K y p))
    (hc : IsCellConstant K p c) :
    (⨅ y, K y p) ≤ c ∧ c ≤ ⨆ y, K y p := by
  obtain ⟨v, hvc, hvp, hvs⟩ := hc
  have hbdd := isBounded_range_of_periodic hK_cont hK_per
  obtain ⟨⟨x₀, hmax⟩, ⟨x₁, hmin⟩⟩ := exists_isMax_isMin_of_periodic hvc hvp
  have hsup : AnalysisBase.Convex.IsSupergradient v x₀ 0 := by
    intro ε hε
    refine Filter.Eventually.of_forall fun h => ?_
    have := hmax (x₀ + h)
    have := mul_nonneg hε.le (norm_nonneg h)
    simp only [inner_zero_left, add_zero]
    linarith
  have hsub : AnalysisBase.Convex.IsSubgradient v x₁ 0 := by
    intro ε hε
    refine Filter.Eventually.of_forall fun h => ?_
    have := hmin (x₁ + h)
    have := mul_nonneg hε.le (norm_nonneg h)
    simp only [inner_zero_left, add_zero]
    linarith
  have h1 : K x₀ (p + 0) - c ≤ 0 := hvs.1.le_zero trivial hsup
  have h2 : 0 ≤ K x₁ (p + 0) - c := hvs.2.nonneg trivial hsub
  rw [add_zero] at h1 h2
  exact ⟨(ciInf_le hbdd.bddBelow x₀).trans (by linarith),
    (by linarith : c ≤ K x₁ p).trans (le_ciSup hbdd.bddAbove x₁)⟩

/-! ### Constant shifts, monotonicity, and sup-norm bounds -/

/-- **Constant shift of cell constants** (no printed source; used to normalize `min V = 0` in
Corollary 4.33, `chapter-periodic.tex`, lines 1774–1778, and to prove
`abs_effectiveHamiltonian_sub_le`):
adding a constant `a` to the Hamiltonian shifts every cell constant by `a`. -/
theorem isCellConstant_add_const_iff {n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (c a : ℝ) :
    IsCellConstant (fun y q => K y q + a) p (c + a) ↔ IsCellConstant K p c := by
  have heq : (fun y (_ : ℝ) q => (K y (p + q) + a) - (c + a)) =
      fun y _ q => K y (p + q) - c := by
    ext y r q; ring
  simp only [IsCellConstant, IsCellSolution, heq]

/-- **Constant shift of the effective Hamiltonian** (no printed source; used in Corollary 4.33,
`chapter-periodic.tex`, lines 1774–1778): adding `a : ℝ` to a periodic coercive Hamiltonian `H`
shifts `H̄(p)` to `H̄(p) + a`. -/
theorem IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_add_const {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (a : ℝ)
    (hHa : IsPeriodicCoerciveHamiltonian (fun y q => H y q + a))
    (p : EuclideanSpace ℝ (Fin n)) :
    effectiveHamiltonian hHa p = effectiveHamiltonian hH p + a :=
  effectiveHamiltonian_eq_of_isCellConstant hHa p
    ((isCellConstant_add_const_iff H p _ a).mpr (isCellConstant_effectiveHamiltonian hH p))

/-- **Cell constant comparison against a coercive Hamiltonian** (Tran, `chapter-periodic.tex`,
line 1534, "as `H_i ≤ H`, `H̄_i ≤ H̄`"):
if `K ≤ H` everywhere and `IsCellConstant K p c`, then `c ≤ effectiveHamiltonian hH p`. -/
theorem isCellConstant_le_effectiveHamiltonian {n : ℕ}
    {H K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    (hKH : ∀ y q, K y q ≤ H y q)
    {p : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : IsCellConstant K p c) :
    c ≤ effectiveHamiltonian hH p := by
  obtain ⟨v, hvc, hvp, hv_sol⟩ := hc
  refine (hH.isGreatest_effectiveHamiltonian p).2 ⟨v, hvc, hvp, ?_⟩
  intro y _ q hq
  rw [frechetSubdiffWithin_univ] at hq
  have hge := hv_sol.2.nonneg trivial hq
  have hle := hKH y (p + q)
  dsimp only
  linarith

/-- **Monotonicity of the effective Hamiltonian** (Tran, `chapter-periodic.tex`, line 1534):
if `H ≤ K` everywhere for two periodic coercive Hamiltonians, then
`effectiveHamiltonian hH p ≤ effectiveHamiltonian hK p`. -/
theorem effectiveHamiltonian_mono {n : ℕ}
    {H K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hK : IsPeriodicCoerciveHamiltonian K)
    (hHK : ∀ y q, H y q ≤ K y q) (p : EuclideanSpace ℝ (Fin n)) :
    effectiveHamiltonian hH p ≤ effectiveHamiltonian hK p :=
  isCellConstant_le_effectiveHamiltonian hK hHK (isCellConstant_effectiveHamiltonian hH p)

/-- **Monotonicity for anti-coercive cell constants** (no printed source; used in Step 4 of Theorem
4.28, `chapter-periodic.tex`, line 1608, via `abs_isCellConstant_sub_le_of_antiCoercive`):
if `K₁(q) - V₁(y) ≤ K₂(q) - V₂(y)` everywhere for two anti-coercive separable Hamiltonians, then
their cell constants at `p` satisfy `c₁ ≤ c₂`. -/
theorem isCellConstant_le_of_antiCoercive {n : ℕ}
    {K₁ K₂ V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK₁_cont : Continuous K₁)
    (hK₁_lim : Filter.Tendsto K₁ (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atBot)
    (hK₂_cont : Continuous K₂)
    (hK₂_lim : Filter.Tendsto K₂ (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atBot)
    (hV₁_cont : Continuous V₁) (hV₁_per : AnalysisBase.Domains.IsPeriodic V₁)
    (hV₂_cont : Continuous V₂) (hV₂_per : AnalysisBase.Domains.IsPeriodic V₂)
    (hle : ∀ y q, K₁ q - V₁ y ≤ K₂ q - V₂ y)
    {p : EuclideanSpace ℝ (Fin n)} {c₁ c₂ : ℝ}
    (hc₁ : IsCellConstant (fun y q => K₁ q - V₁ y) p c₁)
    (hc₂ : IsCellConstant (fun y q => K₂ q - V₂ y) p c₂) :
    c₁ ≤ c₂ := by
  let K'₁ : E n → E n → ℝ := fun y q => -K₁ (-q) + V₁ y
  let K'₂ : E n → E n → ℝ := fun y q => -K₂ (-q) + V₂ y
  have hK'₁ := isPeriodicCoerciveHamiltonian_reflect_sub hK₁_cont hK₁_lim hV₁_cont hV₁_per
  have hK'₂ := isPeriodicCoerciveHamiltonian_reflect_sub hK₂_cont hK₂_lim hV₂_cont hV₂_per
  have hrefl₁ : IsCellConstant K'₁ (-p) (-c₁) := by
    have heq : (fun y q => -(K₁ (-q) - V₁ y)) = K'₁ :=
      funext fun y => funext fun q => by dsimp only [K'₁]; ring
    simpa only [heq] using (isCellConstant_neg_iff (fun y q => K₁ q - V₁ y) p c₁).mp hc₁
  have hrefl₂ : IsCellConstant K'₂ (-p) (-c₂) := by
    have heq : (fun y q => -(K₂ (-q) - V₂ y)) = K'₂ :=
      funext fun y => funext fun q => by dsimp only [K'₂]; ring
    simpa only [heq] using (isCellConstant_neg_iff (fun y q => K₂ q - V₂ y) p c₂).mp hc₂
  have heq₁ : effectiveHamiltonian hK'₁ (-p) = -c₁ :=
    effectiveHamiltonian_eq_of_isCellConstant hK'₁ (-p) hrefl₁
  have heq₂ : effectiveHamiltonian hK'₂ (-p) = -c₂ :=
    effectiveHamiltonian_eq_of_isCellConstant hK'₂ (-p) hrefl₂
  have hK'le : ∀ y q, K'₂ y q ≤ K'₁ y q := fun y q => by
    have h := hle y (-q)
    dsimp only [K'₁, K'₂]
    linarith
  have hmono := effectiveHamiltonian_mono hK'₂ hK'₁ hK'le (-p)
  linarith

/-- **Sup-norm stability of the effective Hamiltonian** (no printed source; used in Step 4 of
Theorem 4.28, `chapter-periodic.tex`, line 1608, and Corollary 4.32, line 1699):
if `|H y q - K y q| ≤ δ` everywhere, then `|H̄(p) - K̄(p)| ≤ δ`. -/
theorem abs_effectiveHamiltonian_sub_le {n : ℕ}
    {H K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hK : IsPeriodicCoerciveHamiltonian K)
    {δ : ℝ} (hHK : ∀ y q, |H y q - K y q| ≤ δ) (p : EuclideanSpace ℝ (Fin n)) :
    |effectiveHamiltonian hH p - effectiveHamiltonian hK p| ≤ δ := by
  have hK_neg := isPeriodicCoerciveHamiltonian_add_const hK (-δ)
  have hK_pos := isPeriodicCoerciveHamiltonian_add_const hK δ
  have h_low : ∀ y q, K y q + (-δ) ≤ H y q := fun y q => by
    have := (abs_le.mp (hHK y q)).1
    linarith
  have h_upp : ∀ y q, H y q ≤ K y q + δ := fun y q => by
    have := (abs_le.mp (hHK y q)).2
    linarith
  have hm₁ := effectiveHamiltonian_mono hK_neg hH h_low p
  have hm₂ := effectiveHamiltonian_mono hH hK_pos h_upp p
  rw [hK.effectiveHamiltonian_add_const (-δ) hK_neg p] at hm₁
  rw [hK.effectiveHamiltonian_add_const δ hK_pos p] at hm₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Sup-norm stability for anti-coercive cell constants** (no printed source; used in Step 4 of
Theorem 4.28, `chapter-periodic.tex`, line 1608, for continuity of `σ ↦ c₂(σ)`):
if `|(K₁ q - V₁ y) - (K₂ q - V₂ y)| ≤ δ` everywhere, then `|c₁ - c₂| ≤ δ`. -/
theorem abs_isCellConstant_sub_le_of_antiCoercive {n : ℕ}
    {K₁ K₂ V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK₁_cont : Continuous K₁)
    (hK₁_lim : Filter.Tendsto K₁ (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atBot)
    (hK₂_cont : Continuous K₂)
    (hK₂_lim : Filter.Tendsto K₂ (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atBot)
    (hV₁_cont : Continuous V₁) (hV₁_per : AnalysisBase.Domains.IsPeriodic V₁)
    (hV₂_cont : Continuous V₂) (hV₂_per : AnalysisBase.Domains.IsPeriodic V₂)
    {δ : ℝ} (h_dist : ∀ y q, |(K₁ q - V₁ y) - (K₂ q - V₂ y)| ≤ δ)
    {p : EuclideanSpace ℝ (Fin n)} {c₁ c₂ : ℝ}
    (hc₁ : IsCellConstant (fun y q => K₁ q - V₁ y) p c₁)
    (hc₂ : IsCellConstant (fun y q => K₂ q - V₂ y) p c₂) :
    |c₁ - c₂| ≤ δ := by
  let K'₁ : E n → E n → ℝ := fun y q => -K₁ (-q) + V₁ y
  let K'₂ : E n → E n → ℝ := fun y q => -K₂ (-q) + V₂ y
  have hK'₁ := isPeriodicCoerciveHamiltonian_reflect_sub hK₁_cont hK₁_lim hV₁_cont hV₁_per
  have hK'₂ := isPeriodicCoerciveHamiltonian_reflect_sub hK₂_cont hK₂_lim hV₂_cont hV₂_per
  have hrefl₁ : IsCellConstant K'₁ (-p) (-c₁) := by
    have heq : (fun y q => -(K₁ (-q) - V₁ y)) = K'₁ :=
      funext fun y => funext fun q => by dsimp only [K'₁]; ring
    simpa only [heq] using (isCellConstant_neg_iff (fun y q => K₁ q - V₁ y) p c₁).mp hc₁
  have hrefl₂ : IsCellConstant K'₂ (-p) (-c₂) := by
    have heq : (fun y q => -(K₂ (-q) - V₂ y)) = K'₂ :=
      funext fun y => funext fun q => by dsimp only [K'₂]; ring
    simpa only [heq] using (isCellConstant_neg_iff (fun y q => K₂ q - V₂ y) p c₂).mp hc₂
  have heq₁ : effectiveHamiltonian hK'₁ (-p) = -c₁ :=
    effectiveHamiltonian_eq_of_isCellConstant hK'₁ (-p) hrefl₁
  have heq₂ : effectiveHamiltonian hK'₂ (-p) = -c₂ :=
    effectiveHamiltonian_eq_of_isCellConstant hK'₂ (-p) hrefl₂
  have hdist' : ∀ y q, |K'₁ y q - K'₂ y q| ≤ δ := fun y q => by
    have h := h_dist y (-q)
    have heq : K'₁ y q - K'₂ y q = -((K₁ (-q) - V₁ y) - (K₂ (-q) - V₂ y)) := by
      dsimp only [K'₁, K'₂]
      ring
    rw [heq, abs_neg]
    exact h
  have habs := abs_effectiveHamiltonian_sub_le hK'₁ hK'₂ hdist' (-p)
  rw [heq₁, heq₂] at habs
  have hsub : |-c₁ - -c₂| = |c₁ - c₂| := by
    rw [← abs_neg (-c₁ - -c₂)]
    ring_nf
  rwa [hsub] at habs

/-! ### Continuous lower bound on the effective Hamiltonian -/

/-- **Continuous lower bound on the effective Hamiltonian** (no printed general statement; Tran,
`chapter-periodic.tex`, Step 1 of Theorem 4.28, lines 1524–1530, and Corollary 4.33, line 1806):
if `f : ℝⁿ → ℝ` is continuous and `f y ≤ H y q` for all `y, q`, then
`f y₀ ≤ effectiveHamiltonian hH p` for every `y₀, p ∈ ℝⁿ`. (We state `f` continuous with
`∀ y q, f y ≤ H y q` and pass from a.e. to all `y` by continuity, rather than requiring
continuity of `y ↦ ⨅ q, H y q`.) -/
theorem continuous_le_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f)
    (hf_le : ∀ y q, f y ≤ H y q)
    (p y₀ : EuclideanSpace ℝ (Fin n)) :
    f y₀ ≤ effectiveHamiltonian hH p := by
  obtain ⟨c, v, K, hvL, hvP, -, hvSol⟩ := hH.exists_lipschitz_cell_solution p
  have hc_eq : effectiveHamiltonian hH p = c :=
    effectiveHamiltonian_eq_of_isCellConstant hH p ⟨v, hvL.continuous, hvP, hvSol⟩
  have hae : ∀ᵐ y ∂volume, f y ≤ effectiveHamiltonian hH p := by
    filter_upwards [hvL.ae_differentiableAt] with y hy
    have heq := staticViscositySolution_eq_zero_of_differentiableAt hvSol trivial hy
    have hf := hf_le y (p + gradient v y)
    rw [hc_eq]
    linarith
  exact forall_le_of_ae_le_of_continuous hf_cont hae y₀

/-! ### Quasiconvex cell solutions and Corollary 4.19 -/

/-- **Subdifferential equation for quasiconvex cell solutions** (follows from Exercise
`exe: BJ for quasiconvex H`, `chapter2-HJ.tex`, lines 1354–1357; used in the packet's route for
Corollary 4.19 and Steps 2–3 of Theorem 4.28, `chapter-periodic.tex`, lines 1562–1584):
if `H` is periodic and coercive, `H(y, ·)` is quasiconvex for every `y`, and `v` is a Lipschitz
viscosity solution of `H(y, p + Dv) = c`, then `H(y, p + q) = c` for every `y` and every
`q ∈ D⁻v(y)`. -/
theorem IsPeriodicCoerciveHamiltonian.eq_of_mem_frechetSubdiff_of_quasiconvex {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    (hH_qconv : ∀ y, QuasiconvexOn ℝ Set.univ (H y))
    {p : EuclideanSpace ℝ (Fin n)} {c : ℝ} {L : NNReal}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv_lip : LipschitzWith L v)
    (hv_sol : IsCellSolution H p c v)
    {y q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ AnalysisBase.Convex.frechetSubdiff v y) :
    H y (p + q) = c := by
  let H' : E n → E n → ℝ := fun z r => H z (p + r) - c
  have hsol : IsStaticViscositySolution Set.univ (fun z r s => (0 : ℝ) * r + H' z s) v := by
    simpa [H', IsCellSolution] using hv_sol
  have heq := (isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_quasiconvex
    (isBounded_shift hH p c) (uniformContinuousOn_shift hH p c)
    (fun z => quasiconvexOn_shift_const (hH_qconv z) p c) hv_lip).mp hsol y q hq
  simp only [zero_mul, zero_add] at heq
  linarith

/-- **Evenness half of Corollary 4.19** (Tran, `cor: H bar even quasiconvex`,
`chapter-periodic.tex`, lines 1186–1190):
if `H(y, ·)` is quasiconvex and even for every `y`, then `effectiveHamiltonian hH` is even.
*Proof route choice:* the book derives this from the inf-max formula for quasiconvex `H`
(`exe:inf-sup formula for quasiconvex H`, lines 1151–1158); this formalization instead proves it
directly by Theorem 2.34 for quasiconvex `H` (Step 2 of Theorem 4.28, lines 1562–1574) and
`isLeast_effectiveHamiltonian`. -/
theorem IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_neg_of_quasiconvex {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    (hH_qconv : ∀ y, QuasiconvexOn ℝ Set.univ (H y))
    (hH_even : ∀ y q, H y (-q) = H y q)
    (p : EuclideanSpace ℝ (Fin n)) :
    effectiveHamiltonian hH (-p) = effectiveHamiltonian hH p := by
  have key : ∀ p₀ : E n, effectiveHamiltonian hH (-p₀) ≤ effectiveHamiltonian hH p₀ := by
    intro p₀
    obtain ⟨c, v, L, hvL, hvP, -, hvSol⟩ := hH.exists_lipschitz_cell_solution p₀
    have hc : effectiveHamiltonian hH p₀ = c :=
      effectiveHamiltonian_eq_of_isCellConstant hH p₀ ⟨v, hvL.continuous, hvP, hvSol⟩
    rw [hc]
    refine (hH.isLeast_effectiveHamiltonian (-p₀)).2
      ⟨-v, hvL.continuous.neg, fun k y => by simp only [Pi.neg_apply, hvP k y], ?_⟩
    intro y _ q hq
    have hq' : -q ∈ AnalysisBase.Convex.frechetSubdiff v y :=
      (frechetSubdiff_neg_iff v y (-q)).mp (by simpa using hq)
    have hval := hH.eq_of_mem_frechetSubdiff_of_quasiconvex hH_qconv hvL hvSol hq'
    have heven : H y (-p₀ + q) = H y (p₀ + -q) := by
      have harg : -p₀ + q = -(p₀ + -q) := by abel
      rw [harg, hH_even]
    dsimp only
    linarith
  exact le_antisymm (key p) (by simpa using key (-p))

/-- **Evenness of anti-coercive cell constants** (no printed source; used in Theorem 4.28,
`chapter-periodic.tex`, line 1506 / conclusion, for `H̄₂`):
if `K : ℝⁿ → ℝ` is continuous, quasiconcave, even, and tends to `-∞` at infinity, and `V` is
continuous and periodic, then a cell constant `c` of `K q - V y` at `p` is also a cell constant
at `-p`. -/
theorem isCellConstant_neg_of_quasiconcave_even {n : ℕ}
    {K V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hK_cont : Continuous K) (hK_qconc : QuasiconcaveOn ℝ Set.univ K)
    (hK_even : ∀ q, K (-q) = K q)
    (hK_lim : Filter.Tendsto K (Filter.cocompact (EuclideanSpace ℝ (Fin n))) Filter.atBot)
    (hV_cont : Continuous V) (hV_per : AnalysisBase.Domains.IsPeriodic V)
    {p : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : IsCellConstant (fun y q => K q - V y) p c) :
    IsCellConstant (fun y q => K q - V y) (-p) c := by
  let K' : E n → E n → ℝ := fun y q => -K (-q) + V y
  have hK' := isPeriodicCoerciveHamiltonian_reflect_sub hK_cont hK_lim hV_cont hV_per
  have hK'_qconv : ∀ y, QuasiconvexOn ℝ Set.univ (K' y) := by
    intro y r a ha b hb s t hs ht hst
    refine ⟨Set.mem_univ _, ?_⟩
    have ha' : -a ∈ {q ∈ Set.univ | V y - r ≤ K q} :=
      ⟨Set.mem_univ _, by have := ha.2; dsimp only [K'] at this; linarith⟩
    have hb' : -b ∈ {q ∈ Set.univ | V y - r ≤ K q} :=
      ⟨Set.mem_univ _, by have := hb.2; dsimp only [K'] at this; linarith⟩
    have hmem := (hK_qconc (V y - r)) ha' hb' hs ht hst
    have hneg : -(s • a + t • b) = s • (-a) + t • (-b) := by module
    dsimp only [K']
    rw [hneg]
    have hge : V y - r ≤ K (s • (-a) + t • (-b)) := hmem.2
    linarith
  have hK'_even : ∀ y q, K' y (-q) = K' y q := fun y q => by
    dsimp only [K']
    rw [neg_neg, hK_even]
  have hK'_eq : (fun y q => -(K (-q) - V y)) = K' :=
    funext fun y => funext fun q => by dsimp only [K']; ring
  have hrefl : IsCellConstant K' (-p) (-c) := by
    simpa only [hK'_eq] using (isCellConstant_neg_iff (fun y q => K q - V y) p c).mp hc
  have heq : effectiveHamiltonian hK' (-p) = -c :=
    effectiveHamiltonian_eq_of_isCellConstant hK' (-p) hrefl
  have hneg := hK'.effectiveHamiltonian_neg_of_quasiconvex hK'_qconv hK'_even p
  rw [heq] at hneg
  have hcell : IsCellConstant K' p (-c) := by
    rw [hneg]
    exact isCellConstant_effectiveHamiltonian hK' p
  have hK'_back : (fun y q => -K' y (-q)) = fun y q => K q - V y :=
    funext fun y => funext fun q => by dsimp only [K']; rw [neg_neg]; ring
  simpa only [hK'_back, neg_neg] using (isCellConstant_neg_iff K' p (-c)).mp hcell

/-- **Quasiconvexity half of Corollary 4.19** (Tran, `cor: H bar even quasiconvex`,
`chapter-periodic.tex`, lines 1186–1190, left as an exercise referencing `chapter-periodic.tex`,
lines 1160–1164):
if `H` is periodic and coercive and `H(y, ·)` is level-set quasiconvex for every `y`, then
`effectiveHamiltonian hH` is level-set quasiconvex on `ℝⁿ`.
Proved by mollifying Lipschitz cell solutions via `Convex.integral_mem` (extending
`exists_smooth_periodic_subsolution`) and passing convex combinations through quasiconvexity. -/
theorem IsPeriodicCoerciveHamiltonian.quasiconvexOn_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    (hH_qconv : ∀ y, QuasiconvexOn ℝ Set.univ (H y)) :
    QuasiconvexOn ℝ Set.univ (effectiveHamiltonian hH) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨φ₁, hφ₁, hφ₁p, hφ₁c⟩ :=
    exists_smooth_periodic_subsolution_of_quasiconvex hH hH_qconv p₁ hε
  obtain ⟨φ₂, hφ₂, hφ₂p, hφ₂c⟩ :=
    exists_smooth_periodic_subsolution_of_quasiconvex hH hH_qconv p₂ hε
  have hφ₁1 : ContDiff ℝ 1 φ₁ := hφ₁.of_le (by simp)
  have hφ₂1 : ContDiff ℝ 1 φ₂ := hφ₂.of_le (by simp)
  let φ : E n → ℝ := fun y => a * φ₁ y + b * φ₂ y
  have hφ1 : ContDiff ℝ 1 φ :=
    (contDiff_const.mul hφ₁1).add (contDiff_const.mul hφ₂1)
  have hφp : IsPeriodic φ := fun k x => by simp only [φ]; rw [hφ₁p k x, hφ₂p k x]
  refine effectiveHamiltonian_le_of_contDiff' hH (a • p₁ + b • p₂) hφ1 hφp fun y => ?_
  have hgrad : gradient φ y = a • gradient φ₁ y + b • gradient φ₂ y :=
    gradient_comb (hφ₁1.differentiable one_ne_zero) (hφ₂1.differentiable one_ne_zero) a b y
  rw [hgrad]
  have harg : a • p₁ + b • p₂ + (a • gradient φ₁ y + b • gradient φ₂ y) =
      a • (p₁ + gradient φ₁ y) + b • (p₂ + gradient φ₂ y) := by module
  rw [harg]
  have hqmax := (quasiconvexOn_iff_le_max.mp (hH_qconv y)).2
    (Set.mem_univ (p₁ + gradient φ₁ y)) (Set.mem_univ (p₂ + gradient φ₂ y)) ha hb hab
  have hmax_le : max (H y (p₁ + gradient φ₁ y)) (H y (p₂ + gradient φ₂ y)) ≤
      max (effectiveHamiltonian hH p₁) (effectiveHamiltonian hH p₂) + ε :=
    max_le
      ((hφ₁c y).trans (by gcongr; exact le_max_left _ _))
      ((hφ₂c y).trans (by gcongr; exact le_max_right _ _))
  exact hqmax.trans hmax_le

end PDEBase.HamiltonJacobi

end
