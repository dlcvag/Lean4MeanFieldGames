/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.InjectiveDerivativeCover

/-!
# Decomposition of the set where the derivative is injective

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Lemma 3.3 (p. 117) with the proof of pp. 117–119.

The proof is the book's. Fix `ε` with `t⁻¹ + ε < 1 < t - ε`, a countable dense set of centres `c`
and a countable dense set of symmetric automorphisms `T`. The sets `E(c, T, i)` of
`AnalysisBase.GeometricMeasure.derivPiece` are Borel, they cover `B = {Df exists, Jf > 0}`
(`exists_mem_derivPiece`), and on each of them `f` is injective with the two Lipschitz bounds and
the Jacobian bounds (`(⋆⋆⋆)` and the Claim). They are relabelled as `E_k`, and `E_k` is replaced
by `E_k \ ⋃_{j<k} E_j`, which is what the book does when it first needs disjoint sets
("we may assume the sets are disjoint", Theorem 3.8): every property below passes to subsets.

Two small differences from the printed text, neither affecting the statement. The book's
`E(c, T, i)` has `c` in a countable dense subset of `B`; here `c` is in a countable dense subset
of `ℝⁿ`, which serves the same purpose (`E(c, T, i) ⊆ B(c, 1/i)`, and there are countably many).
The book writes `f|E_k ∘ T_k⁻¹` and `T_k ∘ (f|E_k)⁻¹`, and here `(f|E_k)⁻¹` is
`Function.invFunOn f (E_k)` on `f(E_k)`. -/

open MeasureTheory Metric Set Module
open scoped NNReal

namespace AnalysisBase.GeometricMeasure

variable {n m : ℕ}

local notation "𝔼ⁿ" => EuclideanSpace ℝ (Fin n)
local notation "𝔼ᵐ" => EuclideanSpace ℝ (Fin m)

/-- The conclusions (ii) and (iii) of Lemma 3.3 for one piece `E` and one automorphism `T`, together
with the measurability of `E`. They pass to measurable subsets of `E` (`IsGoodPiece.mono`). -/
def IsGoodPiece (f : 𝔼ⁿ → 𝔼ᵐ) (t : ℝ≥0) (E : Set 𝔼ⁿ) (T : 𝔼ⁿ ≃L[ℝ] 𝔼ⁿ) : Prop :=
  MeasurableSet E ∧ Set.InjOn f E ∧
    LinearMap.IsSymmetric ((T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ) ∧
    LipschitzOnWith t (f ∘ T.symm) (T '' E) ∧
    LipschitzOnWith t (T ∘ Function.invFunOn f E) (f '' E) ∧
    ∀ x ∈ E,
      ((t : ℝ) ^ n)⁻¹ * |LinearMap.det ((T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ)| ≤
          (fderiv ℝ f x : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ).normDet ∧
        (fderiv ℝ f x : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ).normDet ≤
          (t : ℝ) ^ n * |LinearMap.det ((T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ)|

/-- Properties of a piece pass to a measurable subset (with the same `T`). -/
theorem IsGoodPiece.mono {f : 𝔼ⁿ → 𝔼ᵐ} {t : ℝ≥0} {E E' : Set 𝔼ⁿ} {T : 𝔼ⁿ ≃L[ℝ] 𝔼ⁿ}
    (h : IsGoodPiece f t E T) (hE' : E' ⊆ E) (hm : MeasurableSet E') : IsGoodPiece f t E' T := by
  obtain ⟨-, hinj, hsym, hl1, hl2, hJ⟩ := h
  refine ⟨hm, hinj.mono hE', hsym, hl1.mono (image_mono hE'), ?_, fun x hx => hJ x (hE' hx)⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  obtain ⟨u, hu, rfl⟩ := hy
  obtain ⟨w, hw, rfl⟩ := hz
  have e1 : ∀ u ∈ E', Function.invFunOn f E (f u) = u := fun u hu =>
    hinj.leftInvOn_invFunOn (hE' hu)
  have e2 : ∀ u ∈ E', Function.invFunOn f E' (f u) = u := fun u hu =>
    (hinj.mono hE').leftInvOn_invFunOn hu
  have := hl2.dist_le_mul (f u) ⟨u, hE' hu, rfl⟩ (f w) ⟨w, hE' hw, rfl⟩
  simpa only [Function.comp, e1 u hu, e1 w hw, e2 u hu, e2 w hw] using this

/-- `E(c, T, i)` has all the properties of Lemma 3.3 (book's steps 2, 3 and 5). -/
theorem isGoodPiece_derivPiece {f : 𝔼ⁿ → 𝔼ᵐ} (hfc : Continuous f) {t : ℝ≥0} {a b ε r : ℝ}
    {c : 𝔼ⁿ} (T : 𝔼ⁿ ≃L[ℝ] 𝔼ⁿ)
    (hsym : LinearMap.IsSymmetric ((T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ)) (ht : 1 < t) (hε : 0 < ε)
    (ha : 0 < a) (hb : 0 ≤ b) (hat : (t : ℝ)⁻¹ + ε ≤ a) (hbt : b + ε ≤ t) :
    IsGoodPiece f t (derivPiece f a b ε r c (T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ)) T := by
  have ht1 : (1 : ℝ) < t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  generalize hP : derivPiece f a b ε r c (T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) = P
  have hbd' : ∀ x ∈ P, ∀ y ∈ P, (t : ℝ)⁻¹ * ‖(T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) (y - x)‖ ≤ ‖f y - f x‖ ∧
      ‖f y - f x‖ ≤ t * ‖(T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) (y - x)‖ := by
    subst hP
    exact fun x hx y hy => norm_sub_bounds_of_mem_derivPiece hat hbt hx hy
  have hbd : ∀ x ∈ P, ∀ y ∈ P, (t : ℝ)⁻¹ * ‖T (y - x)‖ ≤ ‖f y - f x‖ ∧
      ‖f y - f x‖ ≤ t * ‖T (y - x)‖ := hbd'
  have hinj : Set.InjOn f P := by
    intro x hx y hy hxy
    have h := (hbd x hx y hy).1
    rw [hxy, sub_self, norm_zero] at h
    have h2 : ‖T (y - x)‖ ≤ 0 := by
      by_contra hcon
      push Not at hcon
      exact absurd h (not_le.2 (mul_pos (inv_pos.2 ht0) hcon))
    have : T (y - x) = 0 := norm_le_zero_iff.1 h2
    have := T.injective (this.trans (map_zero T).symm)
    exact (sub_eq_zero.1 this).symm
  refine ⟨hP ▸ measurableSet_derivPiece hfc a b ε r c _, hinj, hsym, ?_, ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨w, hw, rfl⟩ := hq
    have h := (hbd w hw u hu).2
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa only [Function.comp, ContinuousLinearEquiv.symm_apply_apply] using h
  · have : Nonempty 𝔼ⁿ := ⟨0⟩
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
    obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨w, hw, rfl⟩ := hq
    have h := (hbd w hw u hu).1
    have e1 : Function.invFunOn f P (f u) = u := hinj.leftInvOn_invFunOn hu
    have e2 : Function.invFunOn f P (f w) = w := hinj.leftInvOn_invFunOn hw
    rw [dist_eq_norm, dist_eq_norm]
    simp only [Function.comp, e1, e2]
    calc ‖T u - T w‖ = t * ((t : ℝ)⁻¹ * ‖T (u - w)‖) := by
          rw [← map_sub]; field_simp
      _ ≤ t * ‖f u - f w‖ := by gcongr
  · intro x hx
    subst hP
    obtain ⟨h1, h2⟩ := normDet_bounds_of_mem_derivPiece T ha hb hx
    have h0 := abs_nonneg (LinearMap.det ((T : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ))
    have hti : (t : ℝ)⁻¹ ≤ a := by linarith
    refine ⟨le_trans ?_ h1, le_trans h2 ?_⟩
    · rw [← inv_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 ht0.le) hti n) h0
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (by linarith) n) h0

/-- The decomposition of Lemma 3.3, with the properties of each piece collected in
`IsGoodPiece`. -/
theorem exists_goodPieces {f : 𝔼ⁿ → 𝔼ᵐ} (hnm : n ≤ m) (hfc : Continuous f) {t : ℝ≥0}
    (ht : 1 < t) :
    ∃ (E : ℕ → Set 𝔼ⁿ) (T : ℕ → 𝔼ⁿ ≃L[ℝ] 𝔼ⁿ),
      (∀ k, MeasurableSet (E k)) ∧ Pairwise (fun i j => Disjoint (E i) (E j)) ∧
      {x | DifferentiableAt ℝ f x ∧ 0 < (fderiv ℝ f x : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ).normDet} = ⋃ k, E k ∧
      ∀ k, IsGoodPiece f t (E k) (T k) := by
  classical
  obtain ⟨a, b, ε, hε, ha, ha1, hb, hat, hbt⟩ := exists_pieceConstants ht
  obtain ⟨C, hCc, hC⟩ := TopologicalSpace.exists_countable_dense (𝔼ⁿ)
  obtain ⟨𝒞, h𝒞c, h𝒞⟩ := TopologicalSpace.exists_countable_dense (symInj n)
  choose Tf hTf using fun A : symInj n => exists_equiv_of_injective A.1 A.2.2
  have : Countable C := hCc.to_subtype
  have : Countable 𝒞 := h𝒞c.to_subtype
  have hTfc : ∀ A : symInj n, ((Tf A : 𝔼ⁿ →L[ℝ] 𝔼ⁿ)) = A.1 := fun A =>
    ContinuousLinearMap.ext (hTf A)
  -- the countable family of pieces, with an empty piece to make the index set nonempty
  let P : Option (C × 𝒞 × ℕ) → Set 𝔼ⁿ := fun j =>
    match j with
    | none => ∅
    | some (c, A, i) => derivPiece f a b ε (1 / ((i : ℝ) + 1)) c.1 (Tf A.1 : 𝔼ⁿ →L[ℝ] 𝔼ⁿ)
  let Tq : Option (C × 𝒞 × ℕ) → (𝔼ⁿ ≃L[ℝ] 𝔼ⁿ) := fun j =>
    match j with
    | none => ContinuousLinearEquiv.refl ℝ _
    | some (_, A, _) => Tf A.1
  have hgood : ∀ j, IsGoodPiece f t (P j) (Tq j) := by
    rintro (_ | ⟨c, A, i⟩)
    · refine ⟨MeasurableSet.empty, Set.injOn_empty f, fun x y => rfl, ?_, ?_, fun x hx => ?_⟩
      · simp [P, Tq]
      · simp [P, Tq]
      · exact absurd hx (Set.notMem_empty x)
    · have hsym : LinearMap.IsSymmetric ((Tf A.1 : 𝔼ⁿ →L[ℝ] 𝔼ⁿ) : 𝔼ⁿ →ₗ[ℝ] 𝔼ⁿ) := by
        rw [hTfc]; exact A.1.2.1
      exact isGoodPiece_derivPiece hfc (Tf A.1) hsym ht hε ha (by linarith) hat hbt
  -- the pieces cover `B`
  have hcover : {x | DifferentiableAt ℝ f x ∧
        0 < (fderiv ℝ f x : 𝔼ⁿ →ₗ[ℝ] 𝔼ᵐ).normDet} =
      ⋃ j, P j := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hx, hJ⟩
      obtain ⟨c, hc, A, hA, i, hxi⟩ := exists_mem_derivPiece f hnm hε ha ha1 hb hC h𝒞 hx hJ
      refine ⟨some (⟨c, hc⟩, ⟨A, hA⟩, i), ?_⟩
      change x ∈ derivPiece f a b ε (1 / ((i : ℝ) + 1)) c (Tf A : 𝔼ⁿ →L[ℝ] 𝔼ⁿ)
      rw [hTfc]; exact hxi
    · rintro ⟨_ | ⟨c, A, i⟩, hx⟩
      · exact absurd hx (Set.notMem_empty x)
      · exact ⟨hx.1, hx.2.1⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (Option (C × 𝒞 × ℕ))
  have hmeas : ∀ k, MeasurableSet (P (g k)) := fun k => (hgood (g k)).1
  set E : ℕ → Set 𝔼ⁿ := fun k => disjointed (fun k => P (g k)) k with hE
  have hG : ∀ k, IsGoodPiece f t (E k) (Tq (g k)) := fun k =>
    (hgood (g k)).mono (disjointed_subset _ k) (MeasurableSet.disjointed hmeas k)
  refine ⟨E, fun k => Tq (g k), fun k => (hG k).1, fun i j hij => disjoint_disjointed _ hij, ?_,
    hG⟩
  rw [hcover, hE, iUnion_disjointed]
  exact (hg.iUnion_comp P).symm

/-- **Borel decomposition where `Df` is injective** (Evans–Gariepy, Lemma 3.3, p. 117, under the
standing assumptions of Section 3.3: `f : ℝ^n → ℝ^m` Lipschitz, `n ≤ m`). The set
`B := {x | Df(x) exists, Jf(x) > 0}` is a countable union of Borel sets `E k` such that `f` is
injective on each `E k` and, for a symmetric automorphism `T k`, the maps `f ∘ (T k)⁻¹` and
`T k ∘ (f|E k)⁻¹` are `t`-Lipschitz and `t⁻ⁿ |det T k| ≤ Jf ≤ tⁿ |det T k|` on `E k`.
The Jacobian is `Jf x = (fderiv ℝ f x).normDet` (`LinearMap.normDet`), which is `|det S|` for
`Df(x) = O ∘ S` and is `0` when `Df(x)` is not injective. The pieces are also pairwise disjoint,
which the book arranges at its first use ("we may assume the sets are disjoint"). -/
theorem exists_borel_decomposition_injective_deriv {n m : ℕ} (hnm : n ≤ m)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (hf : LipschitzWith K f) {t : ℝ≥0} (ht : 1 < t) :
    ∃ (E : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (T : ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ k, MeasurableSet (E k)) ∧
      Pairwise (fun i j => Disjoint (E i) (E j)) ∧
      {x | DifferentiableAt ℝ f x ∧
          0 < (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).normDet} =
        (⋃ k, E k) ∧
      (∀ k, Set.InjOn f (E k)) ∧
      (∀ k, LinearMap.IsSymmetric
        ((T k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) ∧
      (∀ k, LipschitzOnWith t (f ∘ (T k).symm) (T k '' E k)) ∧
      (∀ k, LipschitzOnWith t (T k ∘ Function.invFunOn f (E k)) (f '' E k)) ∧
      (∀ k, ∀ x ∈ E k,
        ((t : ℝ) ^ n)⁻¹ * |LinearMap.det
            ((T k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
              EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| ≤
          (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).normDet ∧
        (fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).normDet ≤
          (t : ℝ) ^ n * |LinearMap.det
            ((T k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
              EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))|) := by
  obtain ⟨E, T, h1, h2, h3, h4⟩ := exists_goodPieces hnm hf.continuous ht
  exact ⟨E, T, h1, h2, h3, fun k => (h4 k).2.1, fun k => (h4 k).2.2.1,
    fun k => (h4 k).2.2.2.1, fun k => (h4 k).2.2.2.2.1, fun k => (h4 k).2.2.2.2.2⟩

end AnalysisBase.GeometricMeasure
