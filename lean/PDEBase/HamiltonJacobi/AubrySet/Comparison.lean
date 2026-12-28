/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.HamiltonJacobi.AubrySet.StrictOff
import PDEBase.HamiltonJacobi.StaticComparisonLipschitz

/-!
# Comparison principle from the projected Aubry set

Theorem 7.39 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-weakkam.tex`, lines 1697–1729). Given `δ > 0`, the set `{u₁ - u₂ ≥ δ/4}` is closed,
periodic and misses the projected Aubry set, so it is covered by the lattice translates of one
bounded open set whose closure misses the Aubry set. By periodicity the function `w` of
Proposition 7.38 is strict, with one margin `ε`, on all these translates, and so is
`s u₁ + (1 - s) w` with margin `(1 - s) ε` (the local Barron–Jensen theorem). The comparison
principle for the static equation `u + G(x, Du) = 0`, with the Hamiltonian
`G(x, p) = μ (H(x, p) - c) - u₂(x)` for `μ` large, then gives the bound.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A continuous periodic function is bounded in absolute value. -/
lemma exists_abs_le_of_isPeriodic {n : ℕ} {f : Eu n → ℝ} (hf : Continuous f)
    (hper : IsPeriodic f) : ∃ B : ℝ, ∀ z, |f z| ≤ B := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_periodic hf hper)
  exact ⟨B, fun z => by simpa using hB (f z) ⟨z, rfl⟩⟩

/-- A function that is strict on `V` and periodic is strict, with the same margin, on every
lattice translate of `V`, at the points of differentiability. -/
lemma strict_of_sub_lattice_mem {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {c ε : ℝ} {w : Eu n → ℝ} (hw : IsPeriodic w)
    {V : Set (Eu n)}
    (hV : IsStaticViscositySubsolution V (fun x _ p => H x p - (c - ε)) w) {z : Eu n}
    (k : Fin n → ℤ) (hz : z - latticeVec k ∈ V) (hd : DifferentiableAt ℝ w z) :
    H z (gradient w z) ≤ c - ε := by
  have e : z - latticeVec k + latticeVec k = z := sub_add_cancel _ _
  have hd' : DifferentiableAt ℝ w (z - latticeVec k) :=
    (differentiableAt_add_lattice_iff_of_isPeriodic hw (z - latticeVec k) k).1 (by rwa [e])
  have h1 := staticViscositySubsolution_le_zero_of_differentiableAt hV hz hd'
  have hg := gradient_add_lattice_of_isPeriodic hw (z - latticeVec k) k
  have hHp := hH.periodic k (z - latticeVec k) (gradient w (z - latticeVec k))
  rw [e] at hg
  have hHp' : H z (gradient w (z - latticeVec k)) = H (z - latticeVec k) (gradient w
      (z - latticeVec k)) := by
    have := hHp
    simpa [e] using this
  rw [hg, hHp']
  linarith

/-- The projected Aubry set is the complement of an open set, so a compact set that misses it has
nested bounded open neighbourhoods whose closures miss it. -/
lemma exists_nested_open_of_compact_disjoint {n : ℕ} {A K : Set (Eu n)} (hA : IsClosed A)
    (hK : IsCompact K) (hdis : Disjoint K A) :
    ∃ V₀ V₁ : Set (Eu n), IsOpen V₀ ∧ IsOpen V₁ ∧ Bornology.IsBounded V₀ ∧
      Bornology.IsBounded V₁ ∧ K ⊆ V₀ ∧ closure V₀ ⊆ V₁ ∧ Disjoint (closure V₁) A := by
  obtain ⟨r, hr, hsub⟩ := hK.exists_cthickening_subset_open hA.isOpen_compl
    hdis.subset_compl_right
  refine ⟨thickening (r / 2) K, thickening r K, isOpen_thickening, isOpen_thickening,
    (hK.isBounded.cthickening).subset (thickening_subset_cthickening _ _),
    (hK.isBounded.cthickening).subset (thickening_subset_cthickening _ _),
    self_subset_thickening (by positivity) K,
    ?_, ?_⟩
  · exact (closure_thickening_subset_cthickening _ _).trans
      (cthickening_subset_thickening' hr (by linarith) K)
  · refine Set.disjoint_left.2 fun x hx hxA => ?_
    exact hsub ((closure_thickening_subset_cthickening _ _) hx) hxA

/-- **Theorem 7.39** (Tran, `chapter-weakkam.tex`, lines 1697–1729): a Lipschitz periodic
subsolution `u₁` and a Lipschitz periodic supersolution `u₂` of `H(x, Du) = c`, with `u₁ ≤ u₂`
on the projected Aubry set, satisfy `u₁ ≤ u₂` everywhere. -/
theorem le_of_le_on_projectedAubrySet_aux {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x)) {c : ℝ}
    (hc : IsCellConstant H 0 c) {u₁ u₂ : Eu n → ℝ}
    (h₁ : u₁ ∈ periodicLipschitzSubsolutions H c)
    (h₂ : (∃ K : NNReal, LipschitzWith K u₂) ∧ IsPeriodic u₂ ∧
      IsStaticViscositySupersolution Set.univ (fun x _ p => H x p - c) u₂)
    (hle : ∀ y ∈ projectedAubrySet H c, u₁ y ≤ u₂ y) :
    ∀ x, u₁ x ≤ u₂ x := by
  obtain ⟨w, hw, hwstr⟩ := exists_strict_subsolution_off_aubry_aux hH hconv hc
  obtain ⟨K₁, hK₁⟩ := h₁.1
  obtain ⟨K₂, hK₂⟩ := h₂.1
  have hper₁ := h₁.2.1
  have hper₂ := h₂.2.1
  have hperw := hw.2.1
  obtain ⟨B₁, hB₁⟩ := exists_abs_le_of_isPeriodic hK₁.continuous hper₁
  obtain ⟨B₂, hB₂⟩ := exists_abs_le_of_isPeriodic hK₂.continuous hper₂
  obtain ⟨Bw, hBw⟩ := exists_abs_le_of_isPeriodic hw.1.choose_spec.continuous hperw
  have hB₁0 : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 0)
  have hB₂0 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  have hBw0 : 0 ≤ Bw := (abs_nonneg _).trans (hBw 0)
  have key : ∀ δ : ℝ, 0 < δ → ∀ x, u₁ x ≤ u₂ x + 3 * δ / 2 := by
    intro δ hδ x
    set B : ℝ := B₁ + B₂ + Bw with hBdef
    have hB0 : 0 ≤ B := by linarith
    have hu1B : ∀ z, |u₁ z| ≤ B := fun z => by linarith [hB₁ z]
    have hu2B : ∀ z, |u₂ z| ≤ B := fun z => by linarith [hB₂ z]
    have hwB : ∀ z, |w z| ≤ B := fun z => by linarith [hBw z]
    have hKclosed : IsClosed {z : Eu n | δ / 4 ≤ u₁ z - u₂ z} :=
      isClosed_le continuous_const (hK₁.continuous.sub hK₂.continuous)
    have hK₀ : IsCompact ({z : Eu n | δ / 4 ≤ u₁ z - u₂ z} ∩ cellCube n) :=
      (isCompact_cellCube n).inter_left hKclosed
    have hdis : Disjoint ({z : Eu n | δ / 4 ≤ u₁ z - u₂ z} ∩ cellCube n)
        (projectedAubrySet H c) := by
      refine Set.disjoint_left.2 fun z hz hzA => ?_
      have h1 := hle z hzA
      have h2 : δ / 4 ≤ u₁ z - u₂ z := hz.1
      linarith
    obtain ⟨V₀, V₁, hV₀o, hV₁o, hV₀b, hV₁b, hK₀V₀, hclV₀, hdisV₁⟩ :=
      exists_nested_open_of_compact_disjoint (isClosed_projectedAubrySet hH hc) hK₀ hdis
    obtain ⟨εw, hεw, hV₁sub⟩ := hwstr V₁ hV₁o hV₁b hdisV₁
    obtain ⟨t, ht0, ht1, htB⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 * B * t ≤ δ / 2 := by
      refine ⟨min (1 / 2) (δ / (4 * B + 4)), lt_min (by norm_num) (by positivity),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
      have h1 : min (1 / 2) (δ / (4 * B + 4)) ≤ δ / (4 * B + 4) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : 0 < min (1 / 2) (δ / (4 * B + 4)) := lt_min (by norm_num) (by positivity)
      nlinarith
    -- the translates
    have hUko : ∀ k : Fin n → ℤ, IsOpen ((fun z => z - latticeVec k) ⁻¹' V₀) := fun k =>
      hV₀o.preimage (continuous_sub_right _)
    have hW₁o : IsOpen (⋃ k : Fin n → ℤ, (fun z => z - latticeVec k) ⁻¹' V₁) :=
      isOpen_iUnion fun k => hV₁o.preimage (continuous_sub_right _)
    have hUkb : ∀ k : Fin n → ℤ, Bornology.IsBounded ((fun z => z - latticeVec k) ⁻¹' V₀) := by
      intro k
      obtain ⟨R, hR⟩ := hV₀b.subset_closedBall (0 : Eu n)
      refine (Metric.isBounded_closedBall (x := latticeVec k) (r := R)).subset fun z hz => ?_
      have := hR hz
      rw [mem_closedBall_zero_iff] at this
      rw [mem_closedBall, dist_eq_norm]
      exact this
    have hUkW : ∀ k : Fin n → ℤ, closure ((fun z => z - latticeVec k) ⁻¹' V₀) ⊆
        ⋃ k : Fin n → ℤ, (fun z => z - latticeVec k) ⁻¹' V₁ := fun k =>
      (((continuous_sub_right (latticeVec k)).closure_preimage_subset V₀).trans
        (preimage_mono hclV₀)).trans
        (subset_iUnion (fun k : Fin n → ℤ => (fun z => z - latticeVec k) ⁻¹' V₁) k)
    have hKW₀ : ∀ z, δ / 4 ≤ u₁ z - u₂ z →
        z ∈ ⋃ k : Fin n → ℤ, (fun z => z - latticeVec k) ⁻¹' V₀ := by
      intro z hz
      obtain ⟨k, hk⟩ := exists_cellCube_shift z
      refine mem_iUnion.2 ⟨k, hK₀V₀ ⟨?_, hk⟩⟩
      have e1 := hper₁ k (z - latticeVec k)
      have e2 := hper₂ k (z - latticeVec k)
      rw [sub_add_cancel] at e1 e2
      change δ / 4 ≤ u₁ (z - latticeVec k) - u₂ (z - latticeVec k)
      rw [← e1, ← e2]
      exact hz
    -- the convex combination
    have hsum := ae_finite_average hH hconv (Finset.univ : Finset (Fin 2))
      (![1 - t, t] : Fin 2 → ℝ) (![0, εw] : Fin 2 → ℝ) (![u₁, w] : Fin 2 → Eu n → ℝ) (t * εw)
      (⋃ k : Fin n → ℤ, (fun z => z - latticeVec k) ⁻¹' V₁)
      (by
        intro i _
        fin_cases i
        · simp; linarith
        · simp; linarith)
      (by simp [Fin.sum_univ_two])
      (by
        intro i _
        fin_cases i
        · exact h₁
        · exact hw)
      (by
        intro z hz
        refine ⟨1, Finset.mem_univ _, by simp, fun hd => ?_⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 hz
        simp only [Matrix.cons_val_one] at hd ⊢
        exact strict_of_sub_lattice_mem hH hperw hV₁sub k hk hd)
    set Φ : Eu n → ℝ := fun z => ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      (![1 - t, t] : Fin 2 → ℝ) i * (![u₁, w] : Fin 2 → Eu n → ℝ) i z with hΦ
    have hΦz : ∀ z, Φ z = (1 - t) * u₁ z + t * w z := by
      intro z
      simp [hΦ, Fin.sum_univ_two]
    obtain ⟨⟨KΦ, hKΦ⟩, hperΦ, hae⟩ := hsum
    have hglob : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - c) Φ :=
      (isStaticViscositySubsolution_iff_ae_periodic hH hconv c hKΦ).mpr
        (hae.mono fun z hz => by linarith [hz.1])
    have hεt : 0 < t * εw := mul_pos ht0 hεw
    have hUk : ∀ k : Fin n → ℤ, IsStaticViscositySubsolution
        ((fun z => z - latticeVec k) ⁻¹' V₀) (fun x _ p => H x p - (c - t * εw)) Φ :=
      fun k => isStaticViscositySubsolution_of_ae_strict hH hconv hεt hKΦ (hUko k) (hUkb k)
        hW₁o (hUkW k) hae
    obtain ⟨μ, hμpos, hμε⟩ : ∃ μ : ℝ, 0 < μ ∧ μ * (t * εw) = 2 * B + 1 :=
      ⟨(2 * B + 1) / (t * εw), div_pos (by linarith) hεt, div_mul_cancel₀ _ hεt.ne'⟩
    -- the comparison
    have hu_sub : IsStaticViscositySubsolution Set.univ
        (fun x r p => r + (μ * (H x p - c) - u₂ x)) (fun z => Φ z - δ) := by
      intro x _ p hp
      rw [frechetSuperdiffWithin_sub_const' Set.univ Φ δ x] at hp
      have hpa : p ∈ AnalysisBase.Convex.frechetSuperdiff Φ x := by
        rwa [frechetSuperdiffWithin_univ] at hp
      change Φ x - δ + (μ * (H x p - c) - u₂ x) ≤ 0
      have hu1 := abs_le.1 (hu1B x)
      have hu2 := abs_le.1 (hu2B x)
      have hw1 := abs_le.1 (hwB x)
      by_cases hx : x ∈ ⋃ k : Fin n → ℤ, (fun z => z - latticeVec k) ⁻¹' V₀
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        have h1 : H x p - (c - t * εw) ≤ 0 := (hUk k).le_zero hk hpa
        have h2 : μ * (H x p - c) ≤ μ * (-(t * εw)) :=
          mul_le_mul_of_nonneg_left (by linarith) hμpos.le
        have h3 : μ * (-(t * εw)) = -(2 * B + 1) := by rw [mul_neg, hμε]
        have h4 : Φ x ≤ B := by
          rw [hΦz]
          nlinarith [mul_nonneg (sub_nonneg.2 ht1.le) (sub_nonneg.2 hu1.2),
            mul_nonneg ht0.le (sub_nonneg.2 hw1.2)]
        linarith
      · have h1 : H x p - c ≤ 0 := hglob.le_zero (mem_univ x) hpa
        have h2 : μ * (H x p - c) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hμpos.le (by linarith)
        have hx' : u₁ x - u₂ x < δ / 4 := by
          by_contra hcon
          exact hx (hKW₀ x (not_lt.1 hcon))
        have h4 : Φ x ≤ u₁ x + 2 * B * t := by
          rw [hΦz]
          nlinarith [mul_le_mul_of_nonneg_left (show w x - u₁ x ≤ 2 * B by linarith) ht0.le]
        linarith
    have hv_sup : IsStaticViscositySupersolution Set.univ
        (fun x r p => r + (μ * (H x p - c) - u₂ x)) u₂ := by
      intro x _ p hp
      have h1 : 0 ≤ H x p - c := h₂.2.2 x (mem_univ x) p hp
      change 0 ≤ u₂ x + (μ * (H x p - c) - u₂ x)
      have := mul_nonneg hμpos.le h1
      linarith
    have hG_uc : ∀ R > 0, UniformContinuousOn
        (Function.uncurry fun (x p : Eu n) => μ * (H x p - c) - u₂ x)
        (Set.univ ×ˢ Metric.ball (0 : Eu n) R) := by
      intro R hR
      have h1 := hH.isCoerciveStaticHamiltonian.uc_ball R hR
      rw [uniformContinuousOn_iff_restrict] at h1 ⊢
      have h2 : UniformContinuous
          (fun q : ↥(Set.univ ×ˢ Metric.ball (0 : Eu n) R) => u₂ q.1.1) :=
        hK₂.uniformContinuous.comp (uniformContinuous_fst.comp uniformContinuous_subtype_val)
      have h3 := (h1.sub (uniformContinuous_const (b := c))).const_smul μ
      exact h3.sub h2
    have hΦcont : Continuous (fun z => Φ z - δ) := hKΦ.continuous.sub continuous_const
    have hcomp := staticViscosity_comparison_of_lipschitz_right (L := K₂) hG_uc
      (isBounded_range_of_periodic hΦcont (fun k z => by simp only [hperΦ k z]))
      hΦcont (isBounded_range_of_periodic hK₂.continuous hper₂) hK₂ hu_sub hv_sup x
    have hcomp' : Φ x - δ ≤ u₂ x := hcomp
    rw [hΦz] at hcomp'
    have hu1 := abs_le.1 (hu1B x)
    have hw1 := abs_le.1 (hwB x)
    nlinarith [mul_le_mul_of_nonneg_left (show u₁ x - w x ≤ 2 * B by linarith) ht0.le]
  intro x
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := key (ε / 2) (by positivity) x
  linarith

end PDEBase.HamiltonJacobi

end
