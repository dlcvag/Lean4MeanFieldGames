/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Compact normal operators on a complex Hilbert space

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011),
Section 11.4, Proposition 11.36 (p. 369):

* `exists_countable_hilbertBasis_eigenvectors`: a compact normal operator `T` (`T* T = T T*`) on a
  separable complex Hilbert space has a Hilbert basis of eigenvectors; the index type is
  countable.
* `exists_hilbertBasis_eigenvectors_of_isCompactOperator_of_normal`: the same without
  separability (an arbitrary index type), which is what the proof gives.

The proof follows the book. The eigenspaces of a normal operator are orthogonal, since
`T x = μ x` implies `T* x = μ̄ x`. The orthogonal complement `F^⊥` of their sum is invariant under
`T` and `T*`, so `T|_{F^⊥}` is compact and normal with no nonzero eigenvalue. By Fredholm theory
its spectrum is `⊆ {0}`, and for a normal operator in a C*-algebra the spectral radius equals the
norm (Mathlib's `IsStarNormal.spectralRadius_eq_nnnorm`, Brezis's Proposition 11.35), so
`T|_{F^⊥} = 0`; then `F^⊥ ⊆ ker T ⊆ F`, hence `F^⊥ = 0`. Mathlib's compact self-adjoint
spectral theorem is not used: the normal case is proved directly.
-/

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

universe u

namespace AnalysisBase.FunctionalAnalysis

section CompactNormal

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Normality in Brezis's form `T* T = T T*` is `IsStarNormal`. -/
private lemma isStarNormal_of_comm {T : H →L[ℂ] H}
    (hn : adjoint T * T = T * adjoint T) : IsStarNormal T :=
  ⟨hn⟩

/-- For a normal `T`, an eigenvector of `T` for `μ` is an eigenvector of `T*` for `μ̄`. -/
private lemma adjoint_apply_of_eigen {T : H →L[ℂ] H} (hn : IsStarNormal T) {μ : ℂ} {x : H}
    (hx : T x = μ • x) : adjoint T x = conj μ • x := by
  have hS : IsStarNormal (T - μ • (1 : H →L[ℂ] H)) := by
    have hc : star T * T = T * star T := by simpa [star_eq_adjoint] using hn.1.eq
    rw [isStarNormal_iff]
    show star (T - μ • (1 : H →L[ℂ] H)) * (T - μ • (1 : H →L[ℂ] H)) =
      (T - μ • (1 : H →L[ℂ] H)) * star (T - μ • (1 : H →L[ℂ] H))
    simp only [star_sub, star_smul, star_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hc]
    simp only [smul_sub, smul_smul, mul_comm μ]
    abel
  have h0 : (T - μ • (1 : H →L[ℂ] H)) x = 0 := by simp [hx]
  have := isStarNormal_iff_norm_eq_adjoint.1 hS x
  rw [h0, norm_zero, eq_comm, norm_eq_zero] at this
  have e : adjoint (μ • (1 : H →L[ℂ] H)) = conj μ • 1 := by
    rw [← star_eq_adjoint]; simp
  rw [map_sub, e, sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at this
  exact this

open Module End

/-- Eigenvectors of a normal operator for distinct eigenvalues are orthogonal. -/
private lemma inner_eq_zero_of_eigen {T : H →L[ℂ] H} (hn : IsStarNormal T) {μ ν : ℂ}
    (hμν : μ ≠ ν) {x y : H} (hx : T x = μ • x) (hy : T y = ν • y) : ⟪x, y⟫_ℂ = 0 := by
  have h1 : ⟪adjoint T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := adjoint_inner_left T y x
  rw [adjoint_apply_of_eigen hn hx, hy, inner_smul_left, inner_smul_right,
    Complex.conj_conj] at h1
  have : (μ - ν) * ⟪x, y⟫_ℂ = 0 := by rw [sub_mul, h1]; ring
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hμν)

/-- The orthogonal complement of the span of invariant-under-`A†` subspaces is `A`-invariant. -/
private lemma invariant_orthogonal_iSup {ι : Type*} (K : ι → Submodule ℂ H) (A : H →L[ℂ] H)
    (hK : ∀ i, ∀ y ∈ K i, adjoint A y ∈ K i) ⦃x : H⦄ (hx : x ∈ (⨆ i, K i)ᗮ) :
    A x ∈ (⨆ i, K i)ᗮ := by
  rw [← Submodule.iInf_orthogonal] at hx ⊢
  rw [Submodule.mem_iInf] at hx ⊢
  intro i
  have hxi := hx i
  rw [Submodule.mem_orthogonal] at hxi ⊢
  intro y hy
  rw [← adjoint_inner_left]
  exact hxi _ (hK i y hy)

/-- The mutual orthogonal complement of the eigenspaces of a compact normal operator on a complex
Hilbert space is trivial (the key step of Brezis, Proposition 11.36). -/
private lemma orthogonal_iSup_eigenspaces_eq_bot {T : H →L[ℂ] H} (hT : IsCompactOperator T)
    (hn : IsStarNormal T) :
    (⨆ μ, eigenspace (T : End ℂ H) μ)ᗮ = ⊥ := by
  set F : Submodule ℂ H := ⨆ μ, eigenspace (T : End ℂ H) μ with hF
  have hKT : ∀ μ : ℂ, ∀ y ∈ eigenspace (T : End ℂ H) μ,
      adjoint T y ∈ eigenspace (T : End ℂ H) μ := by
    intro μ y hy
    have hy' : T y = μ • y := mem_eigenspace_iff.1 hy
    rw [adjoint_apply_of_eigen hn hy']
    exact Submodule.smul_mem _ _ (mem_eigenspace_iff.2 hy')
  have hKT' : ∀ μ : ℂ, ∀ y ∈ eigenspace (T : End ℂ H) μ,
      adjoint (adjoint T) y ∈ eigenspace (T : End ℂ H) μ := by
    intro μ y hy
    rw [adjoint_adjoint]
    have hy' : T y = μ • y := mem_eigenspace_iff.1 hy
    rw [mem_eigenspace_iff]
    show T (T y) = μ • T y
    rw [hy', map_smul, hy']
  have hinv : ∀ ⦃x : H⦄, x ∈ Fᗮ → T x ∈ Fᗮ := fun x hx =>
    invariant_orthogonal_iSup (fun μ : ℂ => eigenspace (T : End ℂ H) μ) T hKT hx
  have hinv' : ∀ ⦃x : H⦄, x ∈ Fᗮ → adjoint T x ∈ Fᗮ := fun x hx =>
    invariant_orthogonal_iSup (fun μ : ℂ => eigenspace (T : End ℂ H) μ) (adjoint T) hKT' hx
  let T0 : Fᗮ →L[ℂ] Fᗮ := T.restrict hinv
  let T1 : Fᗮ →L[ℂ] Fᗮ := (adjoint T).restrict hinv'
  have hT1 : adjoint T0 = T1 := by
    symm
    rw [eq_adjoint_iff]
    intro x y
    show ⟪adjoint T (x : H), (y : H)⟫_ℂ = ⟪(x : H), T (y : H)⟫_ℂ
    exact adjoint_inner_left T _ _
  have hn0 : IsStarNormal T0 := by
    rw [isStarNormal_iff_norm_eq_adjoint]
    intro v
    rw [hT1]
    show ‖T (v : H)‖ = ‖adjoint T (v : H)‖
    exact isStarNormal_iff_norm_eq_adjoint.1 hn v
  have hc0 : IsCompactOperator T0 := hT.restrict' hinv
  -- an element of `F ∩ Fᗮ` is zero
  have hFF : ∀ v : H, v ∈ F → v ∈ Fᗮ → v = 0 := fun v h1 h2 => by
    have : v ∈ F ⊓ Fᗮ := ⟨h1, h2⟩
    rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at this
  have hsp : spectrum ℂ T0 ⊆ {0} := by
    intro μ hμ
    by_contra hμ0
    have hev := (hc0.hasEigenvalue_iff_mem_spectrum hμ0).2 hμ
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    have hv1 : T0 v = μ • v := mem_eigenspace_iff.1 hv.1
    have hv2 : (v : H) ∈ eigenspace (T : End ℂ H) μ :=
      mem_eigenspace_iff.2 (by exact congrArg Subtype.val hv1)
    exact hv.2 (Subtype.ext (hFF _ (Submodule.mem_iSup_of_mem μ hv2) v.2))
  have hrad : spectralRadius ℂ T0 = 0 :=
    le_antisymm (iSup₂_le fun k hk => by
      rw [quasispectrum_eq_spectrum_union_zero] at hk
      rcases hk with hk | hk
      · simp [Set.mem_singleton_iff.1 (hsp hk)]
      · simp [Set.mem_singleton_iff.1 hk]) bot_le
  have hT0 : T0 = 0 := by
    have := IsStarNormal.spectralRadius_eq_nnnorm T0
    rw [hrad] at this
    have h : ‖T0‖₊ = 0 := ENNReal.coe_eq_zero.1 this.symm
    have h2 : ‖T0‖ = 0 := by
      have := congrArg ((↑) : NNReal → ℝ) h
      simpa using this
    exact (opNorm_zero_iff T0).1 h2
  rw [Submodule.eq_bot_iff]
  intro v hv
  have h0 : T v = 0 := congrArg Subtype.val (ContinuousLinearMap.ext_iff.1 hT0 ⟨v, hv⟩)
  have hv2 : v ∈ eigenspace (T : End ℂ H) 0 := mem_eigenspace_iff.2 (by simpa using h0)
  exact hFF v (Submodule.mem_iSup_of_mem 0 hv2) hv

/-- Brezis, Proposition 11.36 (p. 369), without the separability hypothesis: for a compact normal
operator `T` on a complex Hilbert space `H` (`T* T = T T*`) there is a Hilbert basis `b` of `H`
consisting of eigenvectors of `T` (`T (b i) = μ • b i` for some `μ : ℂ`, which need not be real).
The index type is a sigma type over the eigenvalues, built from Hilbert bases of the
eigenspaces; it is countable when `H` is separable (`exists_countable_hilbertBasis_eigenvectors`).
Rests on `orthogonal_iSup_eigenspaces_eq_bot`, Mathlib's `exists_hilbertBasis`, and
`HilbertBasis.mkOfOrthogonalEqBot`. -/
theorem exists_hilbertBasis_eigenvectors_of_isCompactOperator_of_normal {T : H →L[ℂ] H}
    (hT : IsCompactOperator T) (hn : adjoint T * T = T * adjoint T) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H), ∀ i, ∃ μ : ℂ, T (b i) = μ • b i := by
  have hN : IsStarNormal T := isStarNormal_of_comm hn
  have hcl : ∀ μ : ℂ, IsClosed ((eigenspace (T : End ℂ H) μ : Submodule ℂ H) : Set H) := by
    intro μ
    have : ((eigenspace (T : End ℂ H) μ : Submodule ℂ H) : Set H) = {x | T x = μ • x} := by
      ext x; exact mem_eigenspace_iff
    rw [this]
    exact isClosed_eq T.continuous (continuous_const_smul μ)
  have hex : ∀ μ : ℂ, ∃ (w : Set (eigenspace (T : End ℂ H) μ))
      (b : HilbertBasis w ℂ (eigenspace (T : End ℂ H) μ)), ⇑b = ((↑) : w → _) := fun μ => by
    have : CompleteSpace (eigenspace (T : End ℂ H) μ) := (hcl μ).completeSpace_coe
    exact exists_hilbertBasis ℂ _
  choose w b hb using hex
  have hortho : OrthogonalFamily ℂ (fun μ : ℂ => eigenspace (T : End ℂ H) μ)
      fun μ => (eigenspace (T : End ℂ H) μ).subtypeₗᵢ := by
    rintro μ ν hμν ⟨x, hx⟩ ⟨y, hy⟩
    exact inner_eq_zero_of_eigen hN hμν (mem_eigenspace_iff.1 hx) (mem_eigenspace_iff.1 hy)
  have hfam : ∀ μ : ℂ, Orthonormal ℂ (fun i : w μ => ((i : eigenspace (T : End ℂ H) μ))) :=
    fun μ => by simpa [hb μ] using (b μ).orthonormal
  have hon := hortho.orthonormal_sigma_orthonormal hfam
  set v : (Σ μ : ℂ, w μ) → H := fun a => ((a.2 : eigenspace (T : End ℂ H) a.1) : H) with hv
  have hon' : Orthonormal ℂ v := hon
  have hspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' := (Submodule.mem_orthogonal' _ _).1 hx
    have hxF : x ∈ (⨆ μ, eigenspace (T : End ℂ H) μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ
      rw [Submodule.mem_orthogonal']
      intro y hy
      have hsum := (b μ).hasSum_repr ⟨y, hy⟩
      have hsum2 := hsum.mapL ((innerSL ℂ x).comp (eigenspace (T : End ℂ H) μ).subtypeL)
      have hzero : ∀ i : w μ, ((innerSL ℂ x).comp (eigenspace (T : End ℂ H) μ).subtypeL)
          ((b μ).repr ⟨y, hy⟩ i • (b μ) i) = 0 := by
        intro i
        have h0 : ⟪x, v ⟨μ, i⟩⟫_ℂ = 0 := hx' _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
        simp only [ContinuousLinearMap.comp_apply, map_smul, hb μ]
        simp only [Submodule.subtypeL_apply, innerSL_apply_apply, smul_eq_mul]
        rw [show ((i : eigenspace (T : End ℂ H) μ) : H) = v ⟨μ, i⟩ from rfl, h0, mul_zero]
      simp only [hzero] at hsum2
      have := hsum2.unique hasSum_zero
      simpa using this
    rw [orthogonal_iSup_eigenspaces_eq_bot hT hN] at hxF
    exact hxF
  refine ⟨Σ μ : ℂ, w μ, HilbertBasis.mkOfOrthogonalEqBot hon' hspan, fun a => ⟨a.1, ?_⟩⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact mem_eigenspace_iff.1 (a.2 : eigenspace (T : End ℂ H) a.1).2

omit [CompleteSpace H] in
/-- An orthonormal family in a separable inner product space has countable index type. -/
private lemma countable_of_orthonormal [TopologicalSpace.SeparableSpace H] {ι : Type*}
    {v : ι → H} (hv : Orthonormal ℂ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (v i) (1 / 2))
    ?_ (fun i => Metric.isOpen_ball) (fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  have h0 : ⟪v i, v j⟫_ℂ = 0 := hv.2 hij
  have h2 : ‖v i - v j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), h0, hv.1 i, hv.1 j]; norm_num
  have h3 : dist (v i) (v j) < 1 :=
    calc dist (v i) (v j) ≤ dist (v i) x + dist x (v j) := dist_triangle _ _ _
      _ < 1 / 2 + 1 / 2 := by
        rw [dist_comm (v i) x]
        exact add_lt_add (Metric.mem_ball.1 hxi) (Metric.mem_ball.1 hxj)
      _ = 1 := by norm_num
  rw [dist_eq_norm] at h3
  nlinarith [norm_nonneg (v i - v j)]

/-- Brezis, Proposition 11.36 (p. 369): let `H` be a separable Hilbert space over `ℂ` and `T` a
compact normal operator (`T* T = T T*`). Then there is a Hilbert basis, indexed by a countable
type, composed of eigenvectors of `T`; the eigenvalues need not be real. -/
theorem exists_countable_hilbertBasis_eigenvectors [TopologicalSpace.SeparableSpace H]
    {T : H →L[ℂ] H} (hT : IsCompactOperator T) (hn : adjoint T * T = T * adjoint T) :
    ∃ (ι : Type u) (_ : Countable ι) (b : HilbertBasis ι ℂ H), ∀ i, ∃ μ : ℂ, T (b i) = μ • b i := by
  obtain ⟨ι, b, hb⟩ := exists_hilbertBasis_eigenvectors_of_isCompactOperator_of_normal hT hn
  exact ⟨ι, countable_of_orthonormal b.orthonormal, b, hb⟩

end CompactNormal

end AnalysisBase.FunctionalAnalysis
