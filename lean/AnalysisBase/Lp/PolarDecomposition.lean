/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Polar decomposition of linear maps

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 3.5 (p. 109). For a linear map `L : ℝⁿ → ℝᵐ`:

* (i) if `n ≤ m` there are a symmetric `S : ℝⁿ → ℝⁿ` and an orthogonal `O : ℝⁿ → ℝᵐ`
  (`O* ∘ O = I`) with `L = O ∘ S`;
* (ii) if `n ≥ m` there are a symmetric `S : ℝᵐ → ℝᵐ` and an orthogonal `O : ℝᵐ → ℝⁿ` with
  `L = S ∘ O*`.

The statements are for arbitrary finite-dimensional real inner product spaces `E`, `F`, and
have exactly the shape of the hypotheses of `abs_det_sq_eq_det_adjoint_comp` and
`abs_det_sq_eq_det_comp_adjoint` (Theorem 3.6, `Lp/JacobianAdjoint.lean`), so they compose.

The proof is the book's: diagonalize `L* ∘ L` in an orthonormal basis `b`, put `λᵢ = ‖L bᵢ‖`
(which is `√μᵢ` for the eigenvalue `μᵢ`), note that the `L bᵢ` are pairwise orthogonal, choose an
orthonormal family `zᵢ` in `F` with `L bᵢ = λᵢ zᵢ` (this uses `dim E ≤ dim F` for the indices
with `λᵢ = 0`), and take `S bᵢ = λᵢ bᵢ`, `O bᵢ = zᵢ`.
-/

namespace AnalysisBase.Lp

open Module LinearMap
open scoped InnerProductSpace RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- An orthonormal family on a subset `s` of a finite index type extends to an orthonormal
family on the whole index type, provided the ambient space has large enough dimension. -/
private lemma exists_orthonormal_extension {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι ≤ finrank ℝ F) (u : ι → F) (s : Set ι)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ⟪u i, u j⟫ = if i = j then (1 : ℝ) else 0) :
    ∃ z : ι → F, Orthonormal ℝ z ∧ ∀ i ∈ s, z i = u i := by
  classical
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin (finrank ℝ F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hι)
  set v : Fin (finrank ℝ F) → F := Function.extend f u (fun _ => 0) with hvdef
  have hv : ∀ i, v (f i) = u i := fun i => f.injective.extend_apply u _ i
  have hon : Orthonormal ℝ ((f '' s).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, hi, rfl⟩ ⟨_, j, hj, rfl⟩
    simp only [Set.domRestrict_apply, hv]
    have := hu i hi j hj
    rw [this]
    have e : (⟨f i, ⟨i, hi, rfl⟩⟩ : (f '' s)) = ⟨f j, ⟨j, hj, rfl⟩⟩ ↔ i = j := by
      simp [Subtype.ext_iff]
    simp only [e]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) hon
  refine ⟨fun i => b (f i), b.orthonormal.comp _ f.injective, fun i hi => ?_⟩
  change b (f i) = u i
  rw [hb (f i) ⟨i, hi, rfl⟩, hv]

/-- **Polar decomposition, case `n ≤ m`** (Evans–Gariepy, Theorem 3.5(i), p. 109).
If `dim E ≤ dim F`, every linear `L : E → F` factors as `L = O ∘ S` with `S` symmetric and `O`
orthogonal, i.e. `O* ∘ O = I`. -/
theorem exists_polar_decomposition_of_finrank_le (L : E →ₗ[ℝ] F)
    (h : finrank ℝ E ≤ finrank ℝ F) :
    ∃ (S : E →ₗ[ℝ] E) (O : E →ₗ[ℝ] F),
      S.IsSymmetric ∧ adjoint O ∘ₗ O = LinearMap.id ∧ L = O ∘ₗ S := by
  classical
  set C : E →ₗ[ℝ] E := adjoint L ∘ₗ L with hCdef
  have hC : C.IsSymmetric := by
    intro x y
    simp [hCdef, adjoint_inner_left, adjoint_inner_right]
  set b := hC.eigenvectorBasis rfl with hb
  -- the vectors `L (b i)` are pairwise orthogonal
  have horth : ∀ i j, i ≠ j → ⟪L (b i), L (b j)⟫ = 0 := by
    intro i j hij
    have h1 := (hC.hasEigenvector_eigenvectorBasis rfl i).apply_eq_smul
    have : ⟪L (b i), L (b j)⟫ = ⟪C (b i), b j⟫ := by
      simp [hCdef, adjoint_inner_left]
    rw [this, h1]
    simp [← hb, inner_smul_left, b.orthonormal.inner_eq_zero hij]
  set lam : Fin (finrank ℝ E) → ℝ := fun i => ‖L (b i)‖ with hlam
  set u : Fin (finrank ℝ E) → F := fun i => (lam i)⁻¹ • L (b i) with hu
  have huu : ∀ i ∈ {i | lam i ≠ 0}, ∀ j ∈ {i | lam i ≠ 0},
      ⟪u i, u j⟫ = if i = j then (1 : ℝ) else 0 := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, hu, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
        conj_trivial]
      have : lam i ≠ 0 := hi
      simp only [hlam] at this ⊢
      have h2 : ‖L (b i)‖ ≠ 0 := this
      field_simp
    · simp [hu, inner_smul_left, inner_smul_right, horth i j hij, hij]
  obtain ⟨z, hz, hzu⟩ := exists_orthonormal_extension (F := F) (by simpa using h) u _ huu
  have hLz : ∀ i, L (b i) = lam i • z i := by
    intro i
    by_cases hi : lam i = 0
    · have : L (b i) = 0 := by simpa [hlam] using hi
      simp [this, hi]
    · rw [hzu i hi, hu]
      simp [smul_smul, mul_inv_cancel₀ hi]
  -- the symmetric map `S` and the orthogonal map `O`
  set S : E →ₗ[ℝ] E := b.toBasis.constr ℝ (fun i => lam i • b i) with hS
  set O : E →ₗ[ℝ] F := b.toBasis.constr ℝ z with hO
  have hSb : ∀ i, S (b i) = lam i • b i := fun i => by
    simp [hS]
  have hOb : ∀ i, O (b i) = z i := fun i => by
    simp [hO]
  have hSx : ∀ x, S x = ∑ i, ⟪b i, x⟫ • (lam i • b i) := by
    intro x
    conv_lhs => rw [← b.sum_repr' x]
    simp [map_sum, hSb, smul_smul]
  have hsymm : S.IsSymmetric := by
    intro x y
    have hxy : ∀ x y : E, ⟪S x, y⟫ = ∑ i, ⟪b i, x⟫ * (lam i * ⟪b i, y⟫) := by
      intro x y
      rw [hSx, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [inner_smul_left, real_inner_comm]
    rw [hxy, real_inner_comm, hxy y x]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hOon : Orthonormal ℝ (O ∘ b.toBasis) := by
    have : O ∘ b.toBasis = z := funext fun i => by simp [hOb]
    rw [this]; exact hz
  have hOinner : ∀ x y, ⟪O x, O y⟫ = ⟪x, y⟫ := fun x y =>
    (O.isometryOfOrthonormal (by simp) hOon).inner_map_map x y
  refine ⟨S, O, hsymm, ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    refine ext_inner_right ℝ fun y => ?_
    simp [adjoint_inner_left, hOinner]
  · refine b.toBasis.ext fun i => ?_
    simp [OrthonormalBasis.coe_toBasis, hSb, hOb, hLz]

/-- **Polar decomposition, case `n ≥ m`** (Evans–Gariepy, Theorem 3.5(ii), p. 109).
If `dim F ≤ dim E`, every linear `L : E → F` factors as `L = S ∘ O*` with `S : F → F` symmetric
and `O : F → E` orthogonal, i.e. `O* ∘ O = I`. -/
theorem exists_polar_decomposition_of_finrank_ge (L : E →ₗ[ℝ] F)
    (h : finrank ℝ F ≤ finrank ℝ E) :
    ∃ (S : F →ₗ[ℝ] F) (O : F →ₗ[ℝ] E),
      S.IsSymmetric ∧ adjoint O ∘ₗ O = LinearMap.id ∧ L = S ∘ₗ adjoint O := by
  obtain ⟨S, O, hS, hO, hL⟩ := exists_polar_decomposition_of_finrank_le (adjoint L) h
  refine ⟨S, O, hS, hO, ?_⟩
  have := congrArg adjoint hL
  rw [adjoint_adjoint, adjoint_comp, hS.adjoint_eq] at this
  exact this

end AnalysisBase.Lp
