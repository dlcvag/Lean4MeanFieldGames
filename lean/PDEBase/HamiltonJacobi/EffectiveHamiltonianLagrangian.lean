/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.CauchyValueZeroDataLipschitz
import PDEBase.HamiltonJacobi.CauchyValueViscosity
import PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime
import PDEBase.HamiltonJacobi.HamiltonianBounds

/-!
# Large-Time Lagrangian Average Formula for the Effective Hamiltonian

This file formalizes Theorem 4.16 (`thm:H bar large time average via L`, `chapter-periodic.tex`,
statement lines 1023–1030, proof lines 1034–1047) of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, together with the two supporting lemmas left implicit in the book:

* `lagrangianOfHamiltonian_shift`: the Legendre transform of `q ↦ H y (p + q)` is
  `L(y, v) - ⟪p, v⟫` (used at `chapter-periodic.tex`, line 1040; no standalone printed source).
* `IsPeriodicCoerciveHamiltonian.uniform_superlinear_of_superlinear`: pointwise superlinearity of
  a continuous `ℤⁿ`-periodic convex-in-`p` Hamiltonian is uniform in `y` (no printed source; bridges
  Theorem 4.16's pointwise hypothesis to Theorem 2.25).
* `IsPeriodicCoerciveHamiltonian.tendstoUniformly_neg_cauchyValue_div`: Theorem 4.16 in value-
  function form, `-u_p(y, t) / t → H̄(p)` uniformly in `y`, proved as in the book by feeding the
  Cauchy value solution of Theorem 2.25 (`cauchyValue_isViscositySolution`) into Theorem 4.12
  (`tendstoUniformly_effectiveHamiltonian`).
* `IsPeriodicCoerciveHamiltonian.tendstoUniformly_sSup_lagrangian_average`: Theorem 4.16 in
  supremum-over-paths form. Inventory row 4.16 notes that the book leaves the admissible path class
  and endpoint unstated; following the book's proof and finding `TRAN-DEF-2-22-AC`, paths are
  absolutely continuous lifts in `ℝⁿ` ending at `y` at time `t`
  (`PDEBase.Control.CauchyAdmissible`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric intervalIntegral

open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-! ### Shifted Hamiltonian and its Legendre transform -/

private lemma convexOn_shift {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (p : EuclideanSpace ℝ (Fin n))
    (hconv : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (fun q => f (p + q)) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab => ?_⟩
  have hsum : p + (a • q₁ + b • q₂) = a • (p + q₁) + b • (p + q₂) := by
    have hp : p = (a + b) • p := by rw [hab, one_smul]
    conv_lhs => rw [hp, add_smul]
    simp only [smul_add]
    abel
  dsimp only
  rw [hsum]
  exact hconv.2 (mem_univ _) (mem_univ _) ha hb hab

private lemma superlinear_shift {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (p : EuclideanSpace ℝ (Fin n))
    (hsup : Superlinear f) :
    Superlinear (fun q => f (p + q)) := by
  rw [Superlinear, Filter.tendsto_atTop] at hsup ⊢
  intro K
  let K₀ : ℝ := 2 * max K 0
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hev := Filter.eventually_comap.mp (hsup K₀)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
  let R : ℝ := max 1 (max (2 * ‖p‖) (R₀ + ‖p‖))
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop R] with r hr q hq
  subst hq
  have hq1 : 1 ≤ ‖q‖ := (le_max_left _ _).trans hr
  have hq2p : 2 * ‖p‖ ≤ ‖q‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hqR0 : R₀ + ‖p‖ ≤ ‖q‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have htri : ‖q‖ - ‖p‖ ≤ ‖p + q‖ := by
    have h := norm_add_le (-p) (p + q)
    have heq : -p + (p + q) = q := by abel
    rw [heq, norm_neg] at h
    linarith
  have hhalf : ‖q‖ / 2 ≤ ‖p + q‖ := by linarith
  have hR0_le : R₀ ≤ ‖p + q‖ := by linarith
  have hpq_pos : 0 < ‖p + q‖ := by linarith
  have hq_pos : 0 < ‖q‖ := by linarith
  have hdiv := hR₀ ‖p + q‖ hR0_le (p + q) rfl
  have hmul : K₀ * ‖p + q‖ ≤ f (p + q) := (le_div_iff₀ hpq_pos).mp hdiv
  have hK0_half : max K 0 * ‖q‖ = K₀ * (‖q‖ / 2) := by
    dsimp only [K₀]
    ring
  have hstep1 : K * ‖q‖ ≤ max K 0 * ‖q‖ :=
    mul_le_mul_of_nonneg_right (le_max_left K 0) hq_pos.le
  have hstep2 : K₀ * (‖q‖ / 2) ≤ K₀ * ‖p + q‖ :=
    mul_le_mul_of_nonneg_left hhalf hK₀
  rw [le_div_iff₀ hq_pos]
  linarith

private lemma bddAbove_inner_sub_of_superlinear {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hsup : Superlinear f) (v : EuclideanSpace ℝ (Fin n)) :
    BddAbove (Set.range fun q : EuclideanSpace ℝ (Fin n) => inner ℝ q v - f q) := by
  obtain ⟨M, hM⟩ := Superlinear.exists_bound hconv hsup ‖v‖
  refine ⟨M, ?_⟩
  rintro _ ⟨q, rfl⟩
  have hcs : inner ℝ q v ≤ ‖q‖ * ‖v‖ := real_inner_le_norm q v
  have hfq := hM q
  nlinarith

/-- Shifting a convex superlinear Hamiltonian `H(y, ·)` by `p` shifts its Legendre transform
by `-⟪p, v⟫` (no standalone printed source; used in Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-periodic.tex`, line 1040, in the proof of Theorem 4.16). -/
theorem lagrangianOfHamiltonian_shift {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (H y)) (hsup : Superlinear (H y))
    (p v : EuclideanSpace ℝ (Fin n)) :
    lagrangianOfHamiltonian (fun z q => H z (p + q)) y v =
      lagrangianOfHamiltonian H y v - inner ℝ p v := by
  have hconv_s : ConvexOn ℝ Set.univ (fun q => H y (p + q)) := convexOn_shift p hconv
  have hsup_s : Superlinear (fun q => H y (p + q)) := superlinear_shift p hsup
  change lagrangianOfHamiltonian (fun z q => H z (p + q)) y v = _
  rw [lagrangianOfHamiltonian_eq_iSup (H := fun z q => H z (p + q)) hconv_s hsup_s v,
    lagrangianOfHamiltonian_eq_iSup hconv hsup v]
  have hbdd₁ := bddAbove_inner_sub_of_superlinear hconv hsup v
  have hbdd₂ := bddAbove_inner_sub_of_superlinear hconv_s hsup_s v
  apply le_antisymm
  · refine ciSup_le fun q => ?_
    have hle : inner ℝ (p + q) v - H y (p + q) ≤
        ⨆ w : EuclideanSpace ℝ (Fin n), (inner ℝ w v - H y w) :=
      le_ciSup hbdd₁ (p + q)
    rw [inner_add_left] at hle
    linarith
  · have hle : (⨆ w : EuclideanSpace ℝ (Fin n), (inner ℝ w v - H y w)) ≤
        (⨆ q : EuclideanSpace ℝ (Fin n), (inner ℝ q v - H y (p + q))) + inner ℝ p v := by
      refine ciSup_le fun w => ?_
      have hsup_le : inner ℝ (w - p) v - H y (p + (w - p)) ≤
          ⨆ q : EuclideanSpace ℝ (Fin n), (inner ℝ q v - H y (p + q)) :=
        le_ciSup hbdd₂ (w - p)
      rw [inner_sub_left, add_sub_cancel] at hsup_le
      linarith
    linarith

/-! ### Uniform superlinearity from pointwise superlinearity -/

/-- A continuous `ℤⁿ`-periodic Hamiltonian that is convex and superlinear in `p` at every
`y ∈ ℝⁿ` is uniformly superlinear in `p` (no printed source; bridges the pointwise hypotheses of
Theorem 4.16 in Tran, `chapter-periodic.tex`, lines 1023–1030, to the uniform superlinearity
hypothesis of Theorem 2.25). -/
theorem IsPeriodicCoerciveHamiltonian.uniform_superlinear_of_superlinear {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (hsup : ∀ y, Superlinear (H y)) :
    ∀ K : ℝ, ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → K * ‖p‖ ≤ H y p := by
  intro K
  let K₁ : ℝ := max K 0 + 1
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  obtain ⟨B₀, hB₀⟩ := bounded_of_periodic_fst hH 0
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hB_bound : ∀ z : EuclideanSpace ℝ (Fin n), |H z 0| ≤ B := fun z =>
    (hB₀ z 0 (by simp)).trans (le_max_left _ _)
  have hR_exists : ∀ y : EuclideanSpace ℝ (Fin n), ∃ R : ℝ, 1 ≤ R ∧
      ∀ q : EuclideanSpace ℝ (Fin n), R ≤ ‖q‖ → (K₁ + B + 1) * ‖q‖ ≤ H y q := by
    intro y
    have hev := Filter.eventually_comap.mp (Filter.tendsto_atTop.mp (hsup y) (K₁ + B + 1))
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨max R₀ 1, le_max_right _ _, fun q hq => ?_⟩
    have hq1 : 1 ≤ ‖q‖ := (le_max_right _ _).trans hq
    have hqR0 : R₀ ≤ ‖q‖ := (le_max_left _ _).trans hq
    exact (le_div_iff₀ (by linarith)).mp (hR₀ ‖q‖ hqR0 q rfl)
  let R : EuclideanSpace ℝ (Fin n) → ℝ := fun y => Classical.choose (hR_exists y)
  have hR_ge1 : ∀ y, 1 ≤ R y := fun y => (Classical.choose_spec (hR_exists y)).1
  have hR_bound : ∀ y q, R y ≤ ‖q‖ → (K₁ + B + 1) * ‖q‖ ≤ H y q := fun y =>
    (Classical.choose_spec (hR_exists y)).2
  let U : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) := fun y =>
    {z | ∀ q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) (R y), K₁ * R y < H z q - H z 0}
  have hy_mem : ∀ y, y ∈ U y := by
    intro y q hq
    rw [Metric.mem_sphere, dist_zero_right] at hq
    have hRy1 : 1 ≤ R y := hR_ge1 y
    have hHyq : (K₁ + B + 1) * R y ≤ H y q := by
      have := hR_bound y q hq.ge
      rwa [hq] at this
    have hHy0 : H y 0 ≤ B := (abs_le.mp (hB_bound y)).2
    nlinarith
  have hU_open : ∀ y, IsOpen (U y) := by
    intro y
    let S_open : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      (fun zq : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => H zq.1 zq.2 - H zq.1 0) ⁻¹'
        Set.Ioi (K₁ * R y)
    have hS_cont : Continuous
        (fun zq : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
          H zq.1 zq.2 - H zq.1 0) := by
      have h1 : Continuous
          (fun zq : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => H zq.1 zq.2) :=
        hH.continuous
      have h2 : Continuous
          (fun zq : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => H zq.1 0) :=
        hH.continuous.comp (continuous_fst.prodMk continuous_const)
      exact h1.sub h2
    have hS_open : IsOpen S_open := isOpen_Ioi.preimage hS_cont
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hsub : ({z} : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) (R y) ⊆ S_open := by
      rintro ⟨z', q⟩ ⟨hz', hq⟩
      rw [Set.mem_singleton_iff] at hz'
      subst hz'
      exact hz q hq
    obtain ⟨u, v, hu_open, _, hzu, hsv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_sphere _ (R y)) hS_open hsub
    refine Filter.mem_of_superset (hu_open.mem_nhds (hzu (Set.mem_singleton z))) ?_
    intro z' hz' q hq
    exact huv (Set.mk_mem_prod hz' (hsv hq))
  obtain ⟨s, hs⟩ := (isCompact_cellCube n).elim_finite_subcover U hU_open
    fun y _ => Set.mem_iUnion.mpr ⟨y, hy_mem y⟩
  let R_max : ℝ := 1 + ∑ y ∈ s, R y
  have hRmax_ge1 : 1 ≤ R_max := by
    have hsum_nn : 0 ≤ ∑ y ∈ s, R y := Finset.sum_nonneg fun y _ => by linarith [hR_ge1 y]
    dsimp only [R_max]
    linarith
  have hRy_le_Rmax : ∀ y ∈ s, R y ≤ R_max := fun y hy => by
    have hsingle := Finset.single_le_sum (f := R) (fun y' _ => zero_le_one.trans (hR_ge1 y')) hy
    dsimp only [R_max]
    linarith
  refine ⟨R_max + B, fun z q₀ hq₀ => ?_⟩
  have hq₀_pos : 0 < ‖q₀‖ := by linarith
  obtain ⟨k, hk⟩ := exists_cellCube_shift z
  let shift := WithLp.toLp 2 (fun i : Fin n => (k i : ℝ))
  let z' := z - shift
  have hz'_cube : z' ∈ cellCube n := hk
  have hz'_mem := hs hz'_cube
  simp only [Set.mem_iUnion, exists_prop] at hz'_mem
  obtain ⟨y, hys, hz'U⟩ := hz'_mem
  have hRy_pos : 0 < R y := by linarith [hR_ge1 y]
  have hRy_le_q₀ : R y ≤ ‖q₀‖ := (hRy_le_Rmax y hys).trans (by linarith)
  let t : ℝ := R y / ‖q₀‖
  have ht_pos : 0 < t := div_pos hRy_pos hq₀_pos
  have ht_le1 : t ≤ 1 := (div_le_one hq₀_pos).mpr hRy_le_q₀
  let q : EuclideanSpace ℝ (Fin n) := t • q₀
  have hq_norm : ‖q‖ = R y := by
    simp only [q, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact div_mul_cancel₀ (R y) hq₀_pos.ne'
  have hq_sphere : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) (R y) := by
    rw [Metric.mem_sphere, dist_zero_right, hq_norm]
  have hU_lt : K₁ * R y < H z' q - H z' 0 := hz'U q hq_sphere
  have hconv_z' := (hconv z').2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n))) (Set.mem_univ q₀)
    (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
  have hq_comb : (1 - t) • (0 : EuclideanSpace ℝ (Fin n)) + t • q₀ = q := by
    simp [q]
  rw [hq_comb, smul_eq_mul, smul_eq_mul] at hconv_z'
  have hslope_le : H z' q - H z' 0 ≤ t * (H z' q₀ - H z' 0) := by linarith
  have hslope_lt : K₁ * R y < t * (H z' q₀ - H z' 0) := lt_of_lt_of_le hU_lt hslope_le
  have hmul : K₁ * ‖q₀‖ < H z' q₀ - H z' 0 := by
    have hdiv := mul_lt_mul_of_pos_left hslope_lt (div_pos hq₀_pos hRy_pos)
    have hlhs : ‖q₀‖ / R y * (K₁ * R y) = K₁ * ‖q₀‖ := by
      field_simp [hRy_pos.ne']
    have hrhs : ‖q₀‖ / R y * (t * (H z' q₀ - H z' 0)) = H z' q₀ - H z' 0 := by
      dsimp only [t]
      field_simp [hq₀_pos.ne', hRy_pos.ne']
    rwa [hlhs, hrhs] at hdiv
  have hHz'0 : -B ≤ H z' 0 := (abs_le.mp (hB_bound z')).1
  have hHz_eq : H z q₀ = H z' q₀ := by
    have hp := hH.periodic k z' q₀
    simpa [z', shift, sub_add_cancel] using hp
  have hK_le : K * ‖q₀‖ ≤ max K 0 * ‖q₀‖ := mul_le_mul_of_nonneg_right (le_max_left K 0) hq₀_pos.le
  have hB_le_q₀ : B ≤ ‖q₀‖ := by linarith
  rw [hHz_eq]
  dsimp only [K₁] at hmul
  linarith

/-! ### Private bridge hypotheses for Theorem 4.16 -/

private lemma shifted_hamiltonian_bdd {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∀ R > 0, ∃ M, ∀ x q : EuclideanSpace ℝ (Fin n), ‖q‖ < R → |H x (p + q)| ≤ M := by
  intro R _
  obtain ⟨M, hM⟩ := bounded_of_periodic_fst hH (R + ‖p‖)
  refine ⟨M, fun x q hq => ?_⟩
  exact hM x (p + q) ((norm_add_le p q).trans (by linarith))

private lemma shifted_hamiltonian_uc {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∀ R > 0, UniformContinuousOn (Function.uncurry fun y q => H y (p + q))
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
  intro R _
  have hshift : UniformContinuous
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (z.1, p + z.2)) :=
    uniformContinuous_fst.prodMk (uniformContinuous_const.add uniformContinuous_snd)
  refine (hH.uniformContinuousOn_ball (R + ‖p‖)).comp hshift.uniformContinuousOn ?_
  rintro ⟨y, q⟩ ⟨-, hq⟩
  refine ⟨trivial, ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hq ⊢
  have := norm_add_le p q
  simp only at hq ⊢
  linarith

private lemma shifted_hamiltonian_uniform_superlinear {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (hsup : ∀ y, Superlinear (H y)) (p : EuclideanSpace ℝ (Fin n)) :
    ∀ K : ℝ, ∃ R : ℝ, ∀ y q : EuclideanSpace ℝ (Fin n), R ≤ ‖q‖ → K * ‖q‖ ≤ H y (p + q) := by
  have hunif := hH.uniform_superlinear_of_superlinear hconv hsup
  intro K
  let K₀ : ℝ := 2 * max K 0
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  obtain ⟨R₀, hR₀⟩ := hunif K₀
  refine ⟨max 1 (max (2 * ‖p‖) (R₀ + ‖p‖)), fun y q hq => ?_⟩
  have hq1 : 1 ≤ ‖q‖ := (le_max_left _ _).trans hq
  have hq2p : 2 * ‖p‖ ≤ ‖q‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hq
  have hqR0 : R₀ + ‖p‖ ≤ ‖q‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hq
  have htri : ‖q‖ - ‖p‖ ≤ ‖p + q‖ := by
    have h := norm_add_le (-p) (p + q)
    have heq : -p + (p + q) = q := by abel
    rw [heq, norm_neg] at h
    linarith
  have hhalf : ‖q‖ / 2 ≤ ‖p + q‖ := by linarith
  have hR0_le : R₀ ≤ ‖p + q‖ := by linarith
  have hmain := hR₀ y (p + q) hR0_le
  have hmul : K₀ * (‖q‖ / 2) ≤ K₀ * ‖p + q‖ := mul_le_mul_of_nonneg_left hhalf hK₀
  have hK_le : K * ‖q‖ ≤ max K 0 * ‖q‖ := mul_le_mul_of_nonneg_right (le_max_left K 0) (by linarith)
  have hK0_half : max K 0 * ‖q‖ = K₀ * (‖q‖ / 2) := by
    dsimp only [K₀]
    ring
  linarith

private lemma shifted_lagrangian_props {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (hsup : ∀ y, Superlinear (H y)) (p : EuclideanSpace ℝ (Fin n)) :
    Continuous (Function.uncurry
      (fun z v => lagrangianOfHamiltonian H z v - inner ℝ p v)) ∧
    (∃ cL : ℝ, ∀ z v, cL ≤ lagrangianOfHamiltonian H z v - inner ℝ p v) ∧
    (∃ M : ℝ, ∀ z v, ‖v‖ ≤ 1 → lagrangianOfHamiltonian H z v - inner ℝ p v ≤ M) := by
  let H' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun z q => H z (p + q)
  let L' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z v => lagrangianOfHamiltonian H z v - inner ℝ p v
  have hH'_bdd := shifted_hamiltonian_bdd hH p
  have hH'_uc := shifted_hamiltonian_uc hH p
  have hH'_conv : ∀ y, ConvexOn ℝ Set.univ (H' y) := fun y => convexOn_shift p (hconv y)
  have hH'_sup := shifted_hamiltonian_uniform_superlinear hH hconv hsup p
  have hL'_eq : lagrangianOfHamiltonian H' = L' := by
    funext z v
    exact lagrangianOfHamiltonian_shift (hconv z) (hsup z) p v
  have hL'_cont : Continuous (Function.uncurry L') := by
    rw [← hL'_eq]
    exact continuous_of_uniformContinuousOn_balls fun R hR =>
      lagrangianOfHamiltonian_uniformContinuousOn_ball hH'_bdd hH'_uc hH'_conv hH'_sup hR
  obtain ⟨M₀, hM₀⟩ := hH'_bdd 1 zero_lt_one
  have hL'_lb : ∃ cL : ℝ, ∀ z v, cL ≤ L' z v := by
    refine ⟨-M₀, fun z v => ?_⟩
    rw [← hL'_eq]
    have hsup_z : Superlinear (H' z) := superlinear_shift p (hsup z)
    rw [lagrangianOfHamiltonian_eq_iSup (hH'_conv z) hsup_z v]
    have hle : inner ℝ (0 : EuclideanSpace ℝ (Fin n)) v - H' z 0 ≤
        ⨆ q : EuclideanSpace ℝ (Fin n), (inner ℝ q v - H' z q) :=
      le_ciSup (bddAbove_inner_sub_of_superlinear (hH'_conv z) hsup_z v) 0
    simp only [inner_zero_left, zero_sub] at hle
    have hH0 : H' z 0 ≤ M₀ := (abs_le.mp (hM₀ z 0 (by simp))).2
    linarith
  obtain ⟨M₁, hM₁⟩ :=
    lagrangianOfHamiltonian_bounded_on_ball hH'_bdd hH'_conv hH'_sup (R := 2) (by norm_num)
  have hL'_ub : ∃ M : ℝ, ∀ z v, ‖v‖ ≤ 1 → L' z v ≤ M := by
    refine ⟨M₁, fun z v hv => ?_⟩
    rw [← hL'_eq]
    exact (abs_le.mp (hM₁ z v (by linarith))).2
  exact ⟨hL'_cont, hL'_lb, hL'_ub⟩

/-! ### Theorem 4.16: large-time Lagrangian average formulas -/

/-- **Theorem 4.16, value-function form** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `thm:H bar large time average via L`, `chapter-periodic.tex`, statement
lines 1023–1030, proof lines 1034–1047):

For a continuous `ℤⁿ`-periodic Hamiltonian `H` that is convex and superlinear in `p`, and any
`p ∈ ℝⁿ`, `-u_p(y, t) / t → H̄(p)` as `t → ∞`, uniformly in `y ∈ ℝⁿ`, where `u_p` is the zero-
initial-data Cauchy value function for `L(z, v) - ⟪p, v⟫`. The proof applies Theorem 4.12
(`tendstoUniformly_effectiveHamiltonian`) to the viscosity solution of Theorem 2.25
(`cauchyValue_isViscositySolution`) with `u₀ = 0`, using
`cauchyValue_zeroData_continuousOn_isBounded`
for the continuity and boundedness on `[0, T] × ℝⁿ` left implicit in the book. -/
theorem IsPeriodicCoerciveHamiltonian.tendstoUniformly_neg_cauchyValue_div {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (hsup : ∀ y, Superlinear (H y)) (p : EuclideanSpace ℝ (Fin n)) :
    TendstoUniformly
      (fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) =>
        -PDEBase.Control.cauchyValue
            (fun z v => lagrangianOfHamiltonian H z v - inner ℝ p v) (fun _ => 0) y t / t)
      (fun _ => effectiveHamiltonian hH p) Filter.atTop := by
  let H' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun z q => H z (p + q)
  let L' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z v => lagrangianOfHamiltonian H z v - inner ℝ p v
  let w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q => PDEBase.Control.cauchyValue L' (fun _ => 0) q.2 q.1
  have hL'_eq : lagrangianOfHamiltonian H' = L' := by
    funext z v
    exact lagrangianOfHamiltonian_shift (hconv z) (hsup z) p v
  have hvisc := cauchyValue_isViscositySolution (H := H') (u₀ := fun _ => 0)
    (shifted_hamiltonian_bdd hH p) (shifted_hamiltonian_uc hH p)
    (fun y => convexOn_shift p (hconv y))
    (shifted_hamiltonian_uniform_superlinear hH hconv hsup p) ⟨0, fun _ => by simp⟩
  have hw_visc : IsViscositySolution (Set.Ioi (0 : ℝ))
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w
          := by
    simpa only [H', hL'_eq] using hvisc.1
  have hw0 : ∀ y, w (0, y) = 0 := fun y => by
    simpa only [hL'_eq] using hvisc.2 y
  obtain ⟨hL'_cont, ⟨cL, hcL⟩, ⟨M, hM⟩⟩ := shifted_lagrangian_props hH hconv hsup p
  have hw_cont : ∀ T, ContinuousOn w (Set.Icc 0 T ×ˢ Set.univ) := fun T =>
    (PDEBase.Control.cauchyValue_zeroData_continuousOn_isBounded hL'_cont hcL hM T).1
  have hw_bdd : ∀ T, Bornology.IsBounded (w '' (Set.Icc 0 T ×ˢ Set.univ)) := fun T =>
    (PDEBase.Control.cauchyValue_zeroData_continuousOn_isBounded hL'_cont hcL hM T).2
  have htend := hH.tendstoUniformly_effectiveHamiltonian p hw_visc hw_cont hw_bdd hw0
  rw [Metric.tendstoUniformly_iff] at htend ⊢
  intro ε hε
  filter_upwards [htend ε hε] with t ht y
  have hdist : dist (effectiveHamiltonian hH p) (-w (t, y) / t) =
      dist (-effectiveHamiltonian hH p) (w (t, y) / t) := by
    simp only [Real.dist_eq, neg_div]
    rw [show effectiveHamiltonian hH p - -(w (t, y) / t) =
        -((-effectiveHamiltonian hH p) - w (t, y) / t) by ring, abs_neg]
  rw [hdist]
  exact ht y

private lemma cauchyAdmissible_shift_iff {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (p y : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ω : ℝ → EuclideanSpace ℝ (Fin n)) :
    PDEBase.Control.CauchyAdmissible L y t ω ↔
      PDEBase.Control.CauchyAdmissible (fun z v => L z v - inner ℝ p v) y t ω := by
  constructor <;> rintro ⟨hω1, hω2⟩ <;> refine ⟨hω1, ?_⟩
  · have hlin : IntervalIntegrable (fun r => inner ℝ p (ω r)) volume 0 t := by
      have h1 : IntervalIntegrable (fun r => (innerSL ℝ p) (ω r)) volume 0 t :=
        ⟨(innerSL ℝ p).integrable_comp hω1.1, (innerSL ℝ p).integrable_comp hω1.2⟩
      simpa only [innerSL_apply_apply] using h1
    exact hω2.sub hlin
  · have hlin : IntervalIntegrable (fun r => inner ℝ p (ω r)) volume 0 t := by
      have h1 : IntervalIntegrable (fun r => (innerSL ℝ p) (ω r)) volume 0 t :=
        ⟨(innerSL ℝ p).integrable_comp hω1.1, (innerSL ℝ p).integrable_comp hω1.2⟩
      simpa only [innerSL_apply_apply] using h1
    have hadd := hω2.add hlin
    simpa only [sub_add_cancel] using hadd

/-- **Theorem 4.16, supremum-over-paths form** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `thm:H bar large time average via L`, `chapter-periodic.tex`, statement
lines 1023–1030, proof lines 1034–1047):

For a continuous `ℤⁿ`-periodic Hamiltonian `H` that is convex and superlinear in `p`, and any
`p ∈ ℝⁿ`,
`H̄(p) = lim_{t → ∞} sup_ω (1 / t) ∫₀ᵗ (⟪p, ω(s)⟫ - L(γ(s), ω(s))) ds`,
uniformly in the endpoint `y = γ(t) ∈ ℝⁿ`.

Tran's statement omits the admissible path class and the endpoint `y` (inventory row 4.16);
following
the book's proof and finding `TRAN-DEF-2-22-AC`, the supremum runs over `L¹` admissible velocities
`PDEBase.Control.CauchyAdmissible (lagrangianOfHamiltonian H) y t` generating absolutely
continuous lifts `γ = PDEBase.Control.path y t ω` ending at `γ(t) = y`. -/
theorem IsPeriodicCoerciveHamiltonian.tendstoUniformly_sSup_lagrangian_average {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (hsup : ∀ y, Superlinear (H y)) (p : EuclideanSpace ℝ (Fin n)) :
    TendstoUniformly
      (fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) =>
        sSup {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
          PDEBase.Control.CauchyAdmissible (lagrangianOfHamiltonian H) y t ω ∧
          r = (1 / t) * ∫ s in (0 : ℝ)..t,
            (inner ℝ p (ω s) -
              lagrangianOfHamiltonian H (PDEBase.Control.path y t ω s) (ω s))})
      (fun _ => effectiveHamiltonian hH p) Filter.atTop := by
  let L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := lagrangianOfHamiltonian H
  let L' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun z v => L z v - inner ℝ p v
  obtain ⟨_, ⟨cL, hcL⟩, _⟩ := shifted_lagrangian_props hH hconv hsup p
  have hev : (fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) =>
      sSup {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
        PDEBase.Control.CauchyAdmissible L y t ω ∧
        r = (1 / t) * ∫ s in (0 : ℝ)..t,
          (inner ℝ p (ω s) - L (PDEBase.Control.path y t ω s) (ω s))}) =ᶠ[Filter.atTop]
      fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) =>
        -PDEBase.Control.cauchyValue L' (fun _ => 0) y t / t := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    ext y
    let S : Set ℝ := {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
      PDEBase.Control.CauchyAdmissible L y t ω ∧
      r = (1 / t) * ∫ s in (0 : ℝ)..t,
        (inner ℝ p (ω s) - L (PDEBase.Control.path y t ω s) (ω s))}
    let Tset : Set ℝ := {r : ℝ | ∃ ω : ℝ → EuclideanSpace ℝ (Fin n),
      PDEBase.Control.CauchyAdmissible L' y t ω ∧ r =
          PDEBase.Control.cauchyAction L' (fun _ => 0) y t ω}
    have hact_eq : ∀ ω : ℝ → EuclideanSpace ℝ (Fin n),
        -PDEBase.Control.cauchyAction L' (fun _ => 0) y t ω / t =
          (1 / t) * ∫ s in (0 : ℝ)..t,
            (inner ℝ p (ω s) - L (PDEBase.Control.path y t ω s) (ω s)) := by
      intro ω
      have hneg : (∫ s in (0 : ℝ)..t, (inner ℝ p (ω s) - L (PDEBase.Control.path y t ω s) (ω s))) =
          -∫ s in (0 : ℝ)..t, L' (PDEBase.Control.path y t ω s) (ω s) := by
        have hfn : (fun s => inner ℝ p (ω s) - L (PDEBase.Control.path y t ω s) (ω s)) =
            fun s => -(L' (PDEBase.Control.path y t ω s) (ω s)) := by
          ext s
          simp [L', neg_sub]
        rw [hfn, intervalIntegral.integral_neg]
      simp only [PDEBase.Control.cauchyAction, add_zero, hneg]
      ring
    have hS_ne : S.Nonempty := ⟨_, 0, PDEBase.Control.cauchyAdmissible_zero L y t, rfl⟩
    have hT_ne : Tset.Nonempty := ⟨_, 0, PDEBase.Control.cauchyAdmissible_zero L' y t, rfl⟩
    have hT_bdd : BddBelow Tset :=
      PDEBase.Control.cauchyValue_bddBelow hcL (fun _ => le_rfl) y ht.le
    change sSup S = -sInf Tset / t
    apply le_antisymm
    · refine csSup_le hS_ne ?_
      rintro r ⟨ω, hω, rfl⟩
      have hω' : PDEBase.Control.CauchyAdmissible L' y t ω :=
        (cauchyAdmissible_shift_iff p y t ω).mp hω
      have hinf : sInf Tset ≤ PDEBase.Control.cauchyAction L' (fun _ => 0) y t ω :=
        csInf_le hT_bdd ⟨ω, hω', rfl⟩
      rw [← hact_eq ω]
      exact div_le_div_of_nonneg_right (neg_le_neg hinf) ht.le
    · have hle : sInf Tset ≥ -(t * sSup S) := by
        refine le_csInf hT_ne ?_
        rintro a ⟨ω, hω', rfl⟩
        have hω : PDEBase.Control.CauchyAdmissible L y t ω :=
          (cauchyAdmissible_shift_iff p y t ω).mpr hω'
        have hS_bdd : BddAbove S := by
          refine ⟨-cL, ?_⟩
          rintro r' ⟨ω₀, hω₀, rfl⟩
          have hω₀' := (cauchyAdmissible_shift_iff p y t ω₀).mp hω₀
          have ha_lb : cL * t ≤ PDEBase.Control.cauchyAction L' (fun _ => 0) y t ω₀ :=
            hT_bdd.some_mem |> fun _ => by
              have hmono := intervalIntegral.integral_mono_on ht.le intervalIntegrable_const hω₀'.2
                fun s _ => hcL (PDEBase.Control.path y t ω₀ s) (ω₀ s)
              simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hmono
              simpa [PDEBase.Control.cauchyAction] using hmono
          rw [← hact_eq ω₀]
          have h1 : -PDEBase.Control.cauchyAction L' (fun _ => 0) y t ω₀ / t ≤ -(cL * t) / t :=
            div_le_div_of_nonneg_right (neg_le_neg ha_lb) ht.le
          have h2 : -(cL * t) / t = -cL := by field_simp [ht.ne']
          linarith
        have hsup_le : -PDEBase.Control.cauchyAction L' (fun _ => 0) y t ω / t ≤ sSup S := by
          rw [hact_eq ω]
          exact le_csSup hS_bdd ⟨ω, hω, rfl⟩
        have hmul := mul_le_mul_of_nonneg_left hsup_le ht.le
        have hlhs : t * (-PDEBase.Control.cauchyAction L' (fun _ => 0) y t ω / t) =
            -PDEBase.Control.cauchyAction L' (fun _ => 0) y t ω := by
          field_simp [ht.ne']
        rw [hlhs] at hmul
        linarith
      have hneg : -sInf Tset ≤ t * sSup S := by linarith
      exact (div_le_iff₀ ht).mpr (by linarith)
  exact (tendstoUniformly_congr hev).mpr
    (hH.tendstoUniformly_neg_cauchyValue_div hconv hsup p)

end PDEBase.HamiltonJacobi

end
