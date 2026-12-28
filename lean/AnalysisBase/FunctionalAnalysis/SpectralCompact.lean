/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Spectral Theory of Bounded and Compact Self-Adjoint Operators

This file establishes three classical results from Chapter 6 of Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`,
Section 6.4 and Comments on Chapter 6, printed pp. 165–169):

1. **Proposition 6.9** (`selfAdjoint_spectrum_bounds`, note `Self-Adjoint-Spectrum-Bounds`):
   For a bounded self-adjoint operator $T \in \mathcal{L}(H)$ on a nontrivial real Hilbert space
   $H$, setting $m = \inf_{\|u\|=1} \langle Tu, u\rangle$ and
   $M = \sup_{\|u\|=1} \langle Tu, u\rangle$, one has $\sigma(T) \subset [m, M]$,
   $m \in \sigma(T)$, $M \in \sigma(T)$, and $\|T\| = \max(|m|, |M|)$.
2. **Theorem 6.11** (`compact_selfAdjoint_has_hilbertBasis_of_eigenvectors`,
   note `Compact-Self-Adjoint-Eigenbasis`):
   Every separable real Hilbert space $H$ admits a countable Hilbert basis consisting of
   eigenvectors of any compact self-adjoint operator $T \in \mathcal{L}(H)$.
3. **Theorem 6.12** (`hilbertSchmidt_integralOperator_isCompactOperator`,
   note `Hilbert-Schmidt-Compact`):
   For a $\sigma$-finite measure space $(\Omega, \mu)$ and a square-integrable kernel
   $K \in L^2(\Omega \times \Omega, \mu \times \mu)$, the integral operator
   $(Tu)(x) = \int_\Omega K(x, y) u(y)\,d\mu(y)$ defines a bounded compact Hilbert–Schmidt
   operator on $L^2(\Omega, \mu)$ with $\|T\| \le \|K\|_{L^2(\Omega \times \Omega)}$.
-/

namespace AnalysisBase.FunctionalAnalysis

open scoped InnerProductSpace Topology ENNReal
open Set Filter MeasureTheory TopologicalSpace

/-! ### Proposition 6.9: Spectrum bounds for self-adjoint operators -/

section SelfAdjointSpectrumBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma nonempty_unit_sphere [Nontrivial H] :
    Nonempty (Metric.sphere (0 : H) 1) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ⟨⟨‖x‖⁻¹ • x, ?_⟩⟩
  simp [norm_smul, hx_norm]

private lemma rayleighQuotient_eq_inner_of_mem_sphere (T : H →L[ℝ] H)
    (u : Metric.sphere (0 : H) 1) :
    T.rayleighQuotient (u : H) = ⟪T u, (u : H)⟫_ℝ := by
  have hu : ‖(u : H)‖ = 1 := by simp
  simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, hu]

private lemma abs_inner_le_norm_of_mem_sphere (T : H →L[ℝ] H)
    (u : Metric.sphere (0 : H) 1) :
    |⟪T u, (u : H)⟫_ℝ| ≤ ‖T‖ := by
  rw [← rayleighQuotient_eq_inner_of_mem_sphere]
  exact T.rayleighQuotient_le_norm u

private lemma bddBelow_inner_sphere (T : H →L[ℝ] H) :
    BddBelow (Set.range fun u : Metric.sphere (0 : H) 1 => ⟪T u, (u : H)⟫_ℝ) := by
  refine ⟨-‖T‖, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact neg_le_of_abs_le (abs_inner_le_norm_of_mem_sphere T u)

private lemma bddAbove_inner_sphere (T : H →L[ℝ] H) :
    BddAbove (Set.range fun u : Metric.sphere (0 : H) 1 => ⟪T u, (u : H)⟫_ℝ) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact le_of_abs_le (abs_inner_le_norm_of_mem_sphere T u)

private lemma rayleighQuotient_mem_Icc_sphere [Nontrivial H] (T : H →L[ℝ] H) {x : H} (hx : x ≠ 0) :
    T.rayleighQuotient x ∈ Set.Icc
      (⨅ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ)
      (⨆ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ) := by
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let u : Metric.sphere (0 : H) 1 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx_norm]⟩
  have h_eq : T.rayleighQuotient x = ⟪T u, (u : H)⟫_ℝ := by
    rw [← rayleighQuotient_eq_inner_of_mem_sphere,
      T.rayleigh_smul x (inv_ne_zero hx_norm)]
  rw [h_eq]
  exact ⟨ciInf_le (bddBelow_inner_sphere T) u, le_ciSup (bddAbove_inner_sphere T) u⟩

private lemma ciInf_le_ciSup_sphere [Nontrivial H] (T : H →L[ℝ] H) :
    (⨅ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ) ≤
      ⨆ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ := by
  have := nonempty_unit_sphere (H := H)
  exact ciInf_le_ciSup (bddBelow_inner_sphere T) (bddAbove_inner_sphere T)

private lemma rayleighQuotient_sub_algebraMap (T : H →L[ℝ] H) (c : ℝ) {x : H} (hx : x ≠ 0) :
    (T - algebraMap ℝ (H →L[ℝ] H) c).rayleighQuotient x = T.rayleighQuotient x - c := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, inner_sub_left,
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, RCLike.re_to_real]
  rw [sub_div, mul_div_cancel_right₀ c hx2]

private lemma ciSup_neg_inner_sphere [Nontrivial H] (T : H →L[ℝ] H) :
    (⨆ u : Metric.sphere (0 : H) 1, ⟪(-T) u, (u : H)⟫_ℝ) =
      - (⨅ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ) := by
  have := nonempty_unit_sphere (H := H)
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun u => ?_
    simp only [neg_apply, inner_neg_left, neg_le_neg_iff]
    exact ciInf_le (bddBelow_inner_sphere T) u
  · rw [neg_le]
    refine le_ciInf fun u => ?_
    rw [neg_le]
    have h_le := le_ciSup (bddAbove_inner_sphere (-T)) u
    simpa only [neg_apply, inner_neg_left] using h_le

variable [CompleteSpace H]

private lemma isSymmetric_sub_algebraMap {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) (c : ℝ) :
    (T - algebraMap ℝ (H →L[ℝ] H) c).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
    Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [hT.isSymmetric.apply_clm x y]

private lemma norm_sub_ciInf_eq [Nontrivial H] {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    ‖T - algebraMap ℝ (H →L[ℝ] H) (⨅ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ)‖ =
      (⨆ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ) -
        (⨅ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ) := by
  have := nonempty_unit_sphere (H := H)
  set m := ⨅ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ
  set M := ⨆ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ
  set S := T - algebraMap ℝ (H →L[ℝ] H) m
  have hmM : 0 ≤ M - m := sub_nonneg.mpr (ciInf_le_ciSup_sphere T)
  rw [S.norm_eq_iSup_rayleighQuotient (isSymmetric_sub_algebraMap hT m)]
  refine le_antisymm (ciSup_le fun x => ?_) ?_
  · by_cases hx : x = 0
    · simpa [hx] using hmM
    · have hx_mem := rayleighQuotient_mem_Icc_sphere T hx
      have hS_eq := rayleighQuotient_sub_algebraMap T m hx
      have h_nonneg : 0 ≤ S.rayleighQuotient x := by
        rw [hS_eq]
        exact sub_nonneg.mpr hx_mem.1
      rw [abs_of_nonneg h_nonneg, hS_eq]
      exact sub_le_sub_right hx_mem.2 m
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun u => ?_
    have hu_ne : (u : H) ≠ 0 := by
      intro h0
      have : ‖(u : H)‖ = 1 := by simp
      simp [h0] at this
    have hS_u : S.rayleighQuotient (u : H) = ⟪T u, (u : H)⟫_ℝ - m := by
      rw [rayleighQuotient_sub_algebraMap T m hu_ne, rayleighQuotient_eq_inner_of_mem_sphere]
    have h_le : S.rayleighQuotient (u : H) ≤ ⨆ x : H, |S.rayleighQuotient x| :=
      (le_abs_self _).trans (le_ciSup S.bddAbove_rayleighQuotient (u : H))
    linarith

private lemma ciSup_sphere_mem_spectrum [Nontrivial H]
    {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    (⨆ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ) ∈ spectrum ℝ T := by
  have := nonempty_unit_sphere (H := H)
  set m := ⨅ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ
  set M := ⨆ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ
  set S := T - algebraMap ℝ (H →L[ℝ] H) m
  have hS_norm : ‖S‖ = M - m := norm_sub_ciInf_eq hT
  by_contra hM
  have h_res : algebraMap ℝ ℝ ‖S‖ ∈ resolventSet ℝ S := by
    rw [Algebra.algebraMap_self, RingHom.id_apply, hS_norm, spectrum.mem_resolventSet_iff]
    have h_eq : algebraMap ℝ (H →L[ℝ] H) (M - m) - S = algebraMap ℝ (H →L[ℝ] H) M - T := by
      simp only [S, map_sub]
      abel
    rw [h_eq]
    exact spectrum.notMem_iff.mp hM
  obtain ⟨ε, hε0, hε⟩ := S.rayleighQuotient_le_of_norm_mem_resolventSet h_res
  have hM_le : M ≤ M - ε := by
    refine ciSup_le fun u => ?_
    have hu_ne : (u : H) ≠ 0 := by
      intro h0
      have : ‖(u : H)‖ = 1 := by simp
      simp [h0] at this
    have h1 := hε (u : H)
    rw [rayleighQuotient_sub_algebraMap T m hu_ne, rayleighQuotient_eq_inner_of_mem_sphere,
      hS_norm] at h1
    linarith
  linarith

private lemma le_ciSup_sphere_of_mem_spectrum [Nontrivial H]
    {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) {μ : ℝ} (hμ : μ ∈ spectrum ℝ T) :
    μ ≤ ⨆ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ := by
  set m := ⨅ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ
  set M := ⨆ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ
  set S := T - algebraMap ℝ (H →L[ℝ] H) m
  have hS_norm : ‖S‖ = M - m := norm_sub_ciInf_eq hT
  have hμS : μ - m ∈ spectrum ℝ S := by
    rw [spectrum.mem_iff] at hμ ⊢
    have h_eq : algebraMap ℝ (H →L[ℝ] H) (μ - m) - S = algebraMap ℝ (H →L[ℝ] H) μ - T := by
      simp only [S, map_sub]
      abel
    rwa [h_eq]
  have h_norm := spectrum.norm_le_norm_of_mem hμS
  rw [Real.norm_eq_abs, hS_norm] at h_norm
  linarith [le_abs_self (μ - m)]

end SelfAdjointSpectrumBounds

/-- **Brezis Proposition 6.9** (`Self-Adjoint-Spectrum-Bounds`, printed p. 165):
Let $H$ be a nontrivial real Hilbert space and $T \in \mathcal{L}(H)$ be a bounded self-adjoint
operator. Set
$$m = \inf_{\|u\|=1} \langle Tu, u\rangle \quad \text{and} \quad
  M = \sup_{\|u\|=1} \langle Tu, u\rangle.$$
Then $\sigma(T) \subset [m, M]$, $m \in \sigma(T)$, $M \in \sigma(T)$, and
$\|T\| = \max(|m|, |M|)$. -/
theorem selfAdjoint_spectrum_bounds
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (T : H →L[ℝ] H) (hT : IsSelfAdjoint T) :
    let m := ⨅ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ
    let M := ⨆ u : Metric.sphere (0 : H) 1, ⟪T u, (u : H)⟫_ℝ
    spectrum ℝ T ⊆ Set.Icc m M ∧
      m ∈ spectrum ℝ T ∧
      M ∈ spectrum ℝ T ∧
      ‖T‖ = max |m| |M| := by
  have := nonempty_unit_sphere (H := H)
  intro m M
  have hT_neg : IsSelfAdjoint (-T) := hT.neg
  have hM_mem : M ∈ spectrum ℝ T := ciSup_sphere_mem_spectrum hT
  have hm_mem : m ∈ spectrum ℝ T := by
    have h_neg_mem := ciSup_sphere_mem_spectrum hT_neg
    rw [ciSup_neg_inner_sphere] at h_neg_mem
    rw [spectrum.mem_iff] at h_neg_mem ⊢
    intro h_unit
    apply h_neg_mem
    have h_eq : algebraMap ℝ (H →L[ℝ] H) (-m) - (-T) = -(algebraMap ℝ (H →L[ℝ] H) m - T) := by
      simp only [map_neg]
      abel
    rw [h_eq]
    exact h_unit.neg
  have h_sub : spectrum ℝ T ⊆ Set.Icc m M := by
    intro μ hμ
    refine ⟨?_, le_ciSup_sphere_of_mem_spectrum hT hμ⟩
    have h_neg_μ : -μ ∈ spectrum ℝ (-T) := by
      rw [spectrum.mem_iff] at hμ ⊢
      intro h_unit
      apply hμ
      have h_eq : algebraMap ℝ (H →L[ℝ] H) μ - T = -(algebraMap ℝ (H →L[ℝ] H) (-μ) - (-T)) := by
        simp only [map_neg]
        abel
      rw [h_eq]
      exact h_unit.neg
    have h_le := le_ciSup_sphere_of_mem_spectrum hT_neg h_neg_μ
    rw [ciSup_neg_inner_sphere, neg_le_neg_iff] at h_le
    exact h_le
  have h_norm : ‖T‖ = max |m| |M| := by
    rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun x => ?_
      by_cases hx : x = 0
      · simp [hx]
      · have hx_mem := rayleighQuotient_mem_Icc_sphere T hx
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · linarith [hx_mem.1, le_abs_self (-m), abs_neg m, le_max_left |m| |M|]
        · linarith [hx_mem.2, le_abs_self M, le_max_right |m| |M|]
    · have hmM : m ≤ M := ciInf_le_ciSup_sphere T
      have hM_le : M ≤ ⨆ x : H, |T.rayleighQuotient x| := by
        refine ciSup_le fun u => ?_
        rw [← rayleighQuotient_eq_inner_of_mem_sphere]
        exact (le_abs_self _).trans (le_ciSup T.bddAbove_rayleighQuotient (u : H))
      have h_neg_m_le : -m ≤ ⨆ x : H, |T.rayleighQuotient x| := by
        rw [← ciSup_neg_inner_sphere]
        refine ciSup_le fun u => ?_
        simp only [neg_apply, inner_neg_left]
        rw [← rayleighQuotient_eq_inner_of_mem_sphere]
        exact (neg_le_abs _).trans (le_ciSup T.bddAbove_rayleighQuotient (u : H))
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, hM_le⟩)
  exact ⟨h_sub, hm_mem, hM_mem, h_norm⟩

/-! ### Theorem 6.11: Hilbert basis of eigenvectors for compact self-adjoint operators -/

private lemma countable_of_orthonormal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [SeparableSpace H] {w : Set H}
    (hw : Orthonormal ℝ ((↑) : w → H)) : w.Countable := by
  rw [← Set.countable_coe_iff]
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun u : w => Metric.ball (u : H) (1 / 2)) ?_
    (fun _ => Metric.isOpen_ball)
    (fun u => ⟨(u : H), Metric.mem_ball_self (by norm_num)⟩)
  intro u v huv
  rw [Function.onFun, Set.disjoint_left]
  intro z hzu hzv
  rw [Metric.mem_ball] at hzu hzv
  have h_dist : dist (u : H) (v : H) < 1 := by
    calc
      dist (u : H) (v : H) ≤ dist (u : H) z + dist z (v : H) := dist_triangle _ _ _
      _ = dist z (u : H) + dist z (v : H) := by rw [dist_comm (u : H) z]
      _ < 1 / 2 + 1 / 2 := add_lt_add hzu hzv
      _ = 1 := by ring
  have h_sq : dist (u : H) (v : H) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hw.1 u, hw.1 v, hw.2 huv]
    ring
  have h_lt : dist (u : H) (v : H) ^ 2 < 1 ^ 2 :=
    sq_lt_sq.mpr (by simpa [abs_of_nonneg dist_nonneg] using h_dist)
  linarith

/-- **Brezis Theorem 6.11** (`Compact-Self-Adjoint-Eigenbasis`, printed p. 167):
Let $H$ be a separable real Hilbert space and $T \in \mathcal{L}(H)$ be a compact self-adjoint
operator. Then there exists a countable Hilbert basis of $H$ composed of eigenvectors of $T$. -/
theorem compact_selfAdjoint_has_hilbertBasis_of_eigenvectors
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    (T : H →L[ℝ] H) (hT_compact : IsCompactOperator T) (hT_sa : IsSelfAdjoint T) :
    ∃ (w : Set H) (b : HilbertBasis w ℝ H),
      w.Countable ∧ ⇑b = ((↑) : w → H) ∧
      ∀ u : w, ∃ μ : ℝ, Module.End.HasEigenvector (T : H →ₗ[ℝ] H) μ (b u) := by
  let E : ℝ → Submodule ℝ H := fun μ => Module.End.eigenspace (T : H →ₗ[ℝ] H) μ
  have h_exists : ∀ μ : ℝ, ∃ (w_μ : Set (E μ)) (b_μ : HilbertBasis w_μ ℝ (E μ)),
      ⇑b_μ = ((↑) : w_μ → E μ) := fun μ => exists_hilbertBasis ℝ (E μ)
  choose w_μ b_μ hb_μ using h_exists
  let w : Set H := ⋃ μ : ℝ, ((↑) : E μ → H) '' (w_μ μ)
  have hw_ortho_μ : ∀ μ : ℝ, Orthonormal ℝ ((↑) : w_μ μ → E μ) := by
    intro μ
    rw [← hb_μ μ]
    exact (b_μ μ).orthonormal
  have hw_ortho : Orthonormal ℝ ((↑) : w → H) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      rcases Set.mem_iUnion.mp hx with ⟨μ, y, hy, rfl⟩
      exact (hw_ortho_μ μ).1 ⟨y, hy⟩
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hne
      rcases Set.mem_iUnion.mp hx₁ with ⟨μ, y₁, hy₁, rfl⟩
      rcases Set.mem_iUnion.mp hx₂ with ⟨ν, y₂, hy₂, rfl⟩
      by_cases hμν : μ = ν
      · subst hμν
        have hy_ne : (⟨y₁, hy₁⟩ : w_μ μ) ≠ ⟨y₂, hy₂⟩ := by
          intro h_eq
          apply hne
          ext
          exact congrArg (fun z : w_μ μ => ((z : E μ) : H)) h_eq
        exact (hw_ortho_μ μ).2 hy_ne
      · exact hT_sa.isSymmetric.orthogonalFamily_eigenspaces hμν y₁ y₂
  have h_orth_bot : (Submodule.span ℝ (Set.range ((↑) : w → H)))ᗮ = ⊥ := by
    rw [Subtype.range_coe]
    have h_total :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT_compact hT_sa.isSymmetric
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hz_all : z ∈ (⨆ μ : ℝ, E μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ v hv
      let v' : E μ := ⟨v, hv⟩
      have h_sum := (b_μ μ).hasSum_repr v'
      have h_map := ((innerSL ℝ z).comp (E μ).subtypeL).hasSum h_sum
      have h_zero : (fun i : w_μ μ =>
          ((innerSL ℝ z).comp (E μ).subtypeL) ((b_μ μ).repr v' i • b_μ μ i)) = fun _ => 0 := by
        ext i
        simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, map_smul,
          innerSL_apply_apply, smul_eq_mul]
        have hi_w : ((b_μ μ i : E μ) : H) ∈ w := by
          rw [hb_μ μ]
          exact Set.mem_iUnion.mpr ⟨μ, (i : E μ), i.2, rfl⟩
        have hi_span : ((b_μ μ i : E μ) : H) ∈ Submodule.span ℝ w := Submodule.subset_span hi_w
        have hz_i : ⟪((b_μ μ i : E μ) : H), z⟫_ℝ = 0 := hz _ hi_span
        rw [real_inner_comm, hz_i, mul_zero]
      rw [h_zero] at h_map
      have h_z_v : ⟪z, v⟫_ℝ = 0 := h_map.unique hasSum_zero
      rwa [real_inner_comm]
    rw [h_total] at hz_all
    exact hz_all
  let b : HilbertBasis w ℝ H := HilbertBasis.mkOfOrthogonalEqBot hw_ortho h_orth_bot
  have hb_coe : ⇑b = ((↑) : w → H) := HilbertBasis.coe_mkOfOrthogonalEqBot hw_ortho h_orth_bot
  refine ⟨w, b, countable_of_orthonormal hw_ortho, hb_coe, ?_⟩
  intro u
  rw [hb_coe]
  rcases Set.mem_iUnion.mp u.2 with ⟨μ, y, hy, hy_eq⟩
  refine ⟨μ, ?_, hw_ortho.ne_zero u⟩
  rw [← hy_eq]
  exact y.2

/-! ### Theorem 6.12: Hilbert–Schmidt integral operators are compact -/

section HilbertSchmidtCompact

/-- Every Hilbert–Schmidt operator on a real Hilbert space (a bounded linear operator $T$ such
that $\sum_i \|T(b_i)\|^2 < \infty$ for some Hilbert basis $b$) is a compact operator. -/
theorem isCompactOperator_of_summable_norm_sq_hilbertBasis
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (b : HilbertBasis ι ℝ H) (h_sum : Summable fun i : ι => ‖T (b i)‖ ^ 2) :
    IsCompactOperator T := by
  classical
  let R : ι → H →L[ℝ] H := fun i => (innerSL ℝ (b i)).smulRight (T (b i))
  let T_s : Finset ι → H →L[ℝ] H := fun s => ∑ i ∈ s, R i
  have hR_compact : ∀ i : ι, IsCompactOperator (R i) := by
    intro i
    have h_dom : IsCompactOperator (innerSL ℝ (b i)) :=
      isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (b i))
    exact h_dom.clm_comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (T (b i)))
  have hTs_compact : ∀ s : Finset ι, IsCompactOperator (T_s s) := by
    intro s
    exact (compactOperator (RingHom.id ℝ) H H).sum_mem fun i _ => hR_compact i
  refine isCompactOperator_of_tendsto (l := atTop) (F := T_s) ?_ (Eventually.of_forall hTs_compact)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let rem : Finset ι → ℝ := fun s => Real.sqrt ((∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2)
  have h_rem_tendsto : Tendsto rem atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : Finset ι => (∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2)
        atTop (𝓝 ((∑' i : ι, ‖T (b i)‖ ^ 2) - ∑' i : ι, ‖T (b i)‖ ^ 2)) :=
      tendsto_const_nhds.sub h_sum.hasSum
    rw [sub_self] at h1
    simpa [rem, Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
  refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) h_rem_tendsto
  rw [norm_sub_rev]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
  have h_hasSum_u : HasSum (fun i : ι => R i u) (T u) := by
    have h_repr := T.hasSum (b.hasSum_repr u)
    convert h_repr using 1
    ext i
    simp [R, b.repr_apply_apply]
  have h_tendsto_u : Tendsto (fun t : Finset ι => ‖(∑ i ∈ t, R i u) - T_s s u‖)
      atTop (𝓝 ‖(T - T_s s) u‖) := by
    simpa [sub_apply] using (Tendsto.sub h_hasSum_u tendsto_const_nhds).norm
  refine le_of_tendsto h_tendsto_u ?_
  filter_upwards [eventually_ge_atTop s] with t hst
  have h_sdiff : (∑ i ∈ t, R i u) - T_s s u = ∑ i ∈ t \ s, R i u := by
    simp only [T_s, sum_apply]
    exact (Finset.sum_sdiff_eq_sub hst).symm
  rw [h_sdiff]
  have h_tri : ‖∑ i ∈ t \ s, R i u‖ ≤ ∑ i ∈ t \ s, |⟪b i, u⟫_ℝ| * ‖T (b i)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp [R, norm_smul]
  have h_cs : (∑ i ∈ t \ s, |⟪b i, u⟫_ℝ| * ‖T (b i)‖) ≤
      Real.sqrt (∑ i ∈ t \ s, |⟪b i, u⟫_ℝ| ^ 2) * Real.sqrt (∑ i ∈ t \ s, ‖T (b i)‖ ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt (t \ s) (fun i => |⟪b i, u⟫_ℝ|) (fun i => ‖T (b i)‖)
  have h_bessel : Real.sqrt (∑ i ∈ t \ s, |⟪b i, u⟫_ℝ| ^ 2) ≤ ‖u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg u)]
    refine Real.sqrt_le_sqrt ?_
    simpa [Real.norm_eq_abs] using b.orthonormal.sum_inner_products_le (s := t \ s) u
  have h_tail : Real.sqrt (∑ i ∈ t \ s, ‖T (b i)‖ ^ 2) ≤ rem s := by
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.sum_sdiff_eq_sub hst]
    exact sub_le_sub_right (h_sum.sum_le_tsum t fun _ _ => sq_nonneg _) _
  calc
    ‖∑ i ∈ t \ s, R i u‖ ≤
        Real.sqrt (∑ i ∈ t \ s, |⟪b i, u⟫_ℝ| ^ 2) * Real.sqrt (∑ i ∈ t \ s, ‖T (b i)‖ ^ 2) :=
      h_tri.trans h_cs
    _ ≤ ‖u‖ * rem s :=
      mul_le_mul h_bessel h_tail (Real.sqrt_nonneg _) (norm_nonneg u)
    _ = rem s * ‖u‖ := mul_comm _ _

/-- **Brezis Theorem 6.12 / Comment 2 on Chapter 6** (`Hilbert-Schmidt-Compact`, printed p. 169):
Let $(\Omega, \mu)$ be a $\sigma$-finite measure space and let
$K \in L^2(\Omega \times \Omega, \mu \times \mu)$ be a square-integrable kernel. Then the integral
operator
$$(Tu)(x) = \int_\Omega K(x, y) u(y)\,d\mu(y)$$
defines a bounded linear operator $T : L^2(\Omega, \mu) \to L^2(\Omega, \mu)$ such that
$\|T\| \le \|K\|_{L^2(\Omega \times \Omega)}$, $T$ is a Hilbert–Schmidt operator
($\sum_i \|T(b_i)\|^2 < \infty$ for every Hilbert basis $b$ of $L^2(\Omega, \mu)$), and $T$ is a
compact operator. -/
theorem hilbertSchmidt_integralOperator_isCompactOperator
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (K : Ω × Ω → ℝ) (hK : MemLp K 2 (μ.prod μ)) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      (∀ u : Lp ℝ 2 μ, (T u : Ω → ℝ) =ᵐ[μ] fun x => ∫ y, K (x, y) * (u : Ω → ℝ) y ∂μ) ∧
      ‖T‖ ≤ ‖hK.toLp K‖ ∧
      IsCompactOperator T ∧
      ∀ (w : Set (Lp ℝ 2 μ)) (b : HilbertBasis w ℝ (Lp ℝ 2 μ)),
        Summable fun i : w => ‖T (b i)‖ ^ 2 := by
  have hK_sq : Integrable (fun z : Ω × Ω => K z ^ 2) (μ.prod μ) := hK.integrable_sq
  have hK_slice : ∀ᵐ x ∂μ, MemLp (fun y => K (x, y)) 2 μ := by
    filter_upwards [hK.aestronglyMeasurable.prodMk_left, hK_sq.prod_right_ae] with x hx_meas hx_int
    exact (memLp_two_iff_integrable_sq hx_meas).mpr hx_int
  have hK_int_x : Integrable (fun x => ∫ y, K (x, y) ^ 2 ∂μ) μ := hK_sq.integral_prod_left
  have hK_norm_sq : ∫ x, (∫ y, K (x, y) ^ 2 ∂μ) ∂μ = ‖hK.toLp K‖ ^ 2 := by
    rw [← integral_prod _ hK_sq, ← real_inner_self_eq_norm_sq (hK.toLp K), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hK.coeFn_toLp] with z hz
    simp [hz, sq]
  let F : Lp ℝ 2 μ → Ω → ℝ := fun u x => ∫ y, K (x, y) * (u : Ω → ℝ) y ∂μ
  have hF_meas : ∀ u : Lp ℝ 2 μ, AEStronglyMeasurable (F u) μ := by
    intro u
    have hu_snd : AEStronglyMeasurable (fun z : Ω × Ω => (u : Ω → ℝ) z.2) (μ.prod μ) :=
      (Lp.aestronglyMeasurable u).comp_snd
    exact (hK.aestronglyMeasurable.mul hu_snd).integral_prod_right'
  have hF_ae : ∀ u : Lp ℝ 2 μ, ∀ᵐ x ∂μ,
      ∃ hx : MemLp (fun y => K (x, y)) 2 μ,
        F u x = ⟪u, hx.toLp (fun y => K (x, y))⟫_ℝ ∧
        ‖hx.toLp (fun y => K (x, y))‖ ^ 2 = ∫ y, K (x, y) ^ 2 ∂μ := by
    intro u
    filter_upwards [hK_slice] with x hx
    refine ⟨hx, ?_, ?_⟩
    · rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hx.coeFn_toLp] with y hy
      simp [hy]
    · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hx.coeFn_toLp] with y hy
      simp [hy, sq]
  have hF_sq_bound : ∀ u : Lp ℝ 2 μ, ∀ᵐ x ∂μ,
      (F u x) ^ 2 ≤ ‖u‖ ^ 2 * ∫ y, K (x, y) ^ 2 ∂μ := by
    intro u
    filter_upwards [hF_ae u] with x ⟨hx, h_inner, h_kx_sq⟩
    have h_cs : |F u x| ≤ ‖u‖ * ‖hx.toLp (fun y => K (x, y))‖ := by
      rw [h_inner]
      exact abs_real_inner_le_norm u _
    calc
      (F u x) ^ 2 = |F u x| ^ 2 := (sq_abs _).symm
      _ ≤ (‖u‖ * ‖hx.toLp (fun y => K (x, y))‖) ^ 2 :=
         pow_le_pow_left₀ (abs_nonneg _) h_cs 2
      _ = ‖u‖ ^ 2 * ‖hx.toLp (fun y => K (x, y))‖ ^ 2 := mul_pow _ _ 2
      _ = ‖u‖ ^ 2 * ∫ y, K (x, y) ^ 2 ∂μ := by rw [h_kx_sq]
  have hF_memLp : ∀ u : Lp ℝ 2 μ, MemLp (F u) 2 μ := by
    intro u
    rw [memLp_two_iff_integrable_sq (hF_meas u)]
    refine (hK_int_x.const_mul (‖u‖ ^ 2)).mono' ((hF_meas u).pow 2) ?_
    filter_upwards [hF_sq_bound u] with x hx
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hx
  have hF_norm_le : ∀ u : Lp ℝ 2 μ,
      ‖(hF_memLp u).toLp (F u)‖ ≤ ‖hK.toLp K‖ * ‖u‖ := by
    intro u
    have h_sq : ‖(hF_memLp u).toLp (F u)‖ ^ 2 ≤ (‖hK.toLp K‖ * ‖u‖) ^ 2 := by
      have h_lhs : ‖(hF_memLp u).toLp (F u)‖ ^ 2 = ∫ x, (F u x) ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hF_memLp u).coeFn_toLp] with x hx
        simp [hx, sq]
      rw [h_lhs, mul_pow, mul_comm (‖hK.toLp K‖ ^ 2), ← hK_norm_sq, ← integral_const_mul]
      exact integral_mono_ae (hF_memLp u).integrable_sq
        (hK_int_x.const_mul (‖u‖ ^ 2)) (hF_sq_bound u)
    exact (abs_le_of_sq_le_sq' h_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  let T_lin : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun u => (hF_memLp u).toLp (F u)
      map_add' := fun u v => by
        rw [Lp.ext_iff]
        filter_upwards [(hF_memLp (u + v)).coeFn_toLp,
          Lp.coeFn_add ((hF_memLp u).toLp (F u)) ((hF_memLp v).toLp (F v)),
          (hF_memLp u).coeFn_toLp, (hF_memLp v).coeFn_toLp,
          hF_ae (u + v), hF_ae u, hF_ae v] with x h_uv h_add hu hv
          ⟨hx, huv_in, _⟩ ⟨_, hu_in, _⟩ ⟨_, hv_in, _⟩
        rw [h_uv, h_add, Pi.add_apply, hu, hv, huv_in, hu_in, hv_in, inner_add_left]
      map_smul' := fun c u => by
        rw [Lp.ext_iff]
        filter_upwards [(hF_memLp (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((hF_memLp u).toLp (F u)),
          (hF_memLp u).coeFn_toLp,
          hF_ae (c • u), hF_ae u] with x h_cu h_smul hu
          ⟨hx, hcu_in, _⟩ ⟨_, hu_in, _⟩
        simp only [RingHom.id_apply]
        rw [h_cu, h_smul, Pi.smul_apply, hu, smul_eq_mul, hcu_in, hu_in, real_inner_smul_left] }
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    T_lin.mkContinuous ‖hK.toLp K‖ hF_norm_le
  have hT_ae : ∀ u : Lp ℝ 2 μ, (T u : Ω → ℝ) =ᵐ[μ] F u :=
    fun u => (hF_memLp u).coeFn_toLp
  have hT_norm : ‖T‖ ≤ ‖hK.toLp K‖ :=
    LinearMap.mkContinuous_norm_le T_lin (norm_nonneg _) hF_norm_le
  have hT_hs : ∀ (w : Set (Lp ℝ 2 μ)) (b : HilbertBasis w ℝ (Lp ℝ 2 μ)),
      Summable fun i : w => ‖T (b i)‖ ^ 2 := by
    intro w b
    refine summable_of_sum_le (c := ‖hK.toLp K‖ ^ 2) (fun _ => sq_nonneg _) fun s => ?_
    have h_sum_int : (∑ i ∈ s, ‖T (b i)‖ ^ 2) = ∫ x, (∑ i ∈ s, (F (b i) x) ^ 2) ∂μ := by
      rw [integral_finsetSum s fun i _ => (hF_memLp (b i)).integrable_sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hT_ae (b i)] with x hx
      simp [hx, sq]
    rw [h_sum_int, ← hK_norm_sq]
    refine integral_mono_ae
      (integrable_finsetSum s fun i _ => (hF_memLp (b i)).integrable_sq) hK_int_x ?_
    filter_upwards [hK_slice] with x hx
    have h_kx_sq : ‖hx.toLp (fun y => K (x, y))‖ ^ 2 = ∫ y, K (x, y) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hx.coeFn_toLp] with y hy
      simp [hy, sq]
    rw [← h_kx_sq]
    have h_eq_sum : (∑ i ∈ s, (F (b i) x) ^ 2) =
        ∑ i ∈ s, ‖⟪b i, hx.toLp (fun y => K (x, y))⟫_ℝ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h_eq : F (b i) x = ⟪b i, hx.toLp (fun y => K (x, y))⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hx.coeFn_toLp] with y hy
        simp [hy]
      rw [h_eq, Real.norm_eq_abs, sq_abs]
    rw [h_eq_sum]
    exact b.orthonormal.sum_inner_products_le (hx.toLp (fun y => K (x, y)))
  have hT_compact : IsCompactOperator T := by
    obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 μ)
    exact isCompactOperator_of_summable_norm_sq_hilbertBasis T b (hT_hs w b)
  exact ⟨T, hT_ae, hT_norm, hT_compact, hT_hs⟩

end HilbertSchmidtCompact

end AnalysisBase.FunctionalAnalysis
