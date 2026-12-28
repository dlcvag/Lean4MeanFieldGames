/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaTransport

/-!
# Coordinate maps for the proof of the coarea formula

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
proof of Theorem 3.10, Case 1 (p. 135). For `f : ℝ^{m+k} → ℝ^m`, the book writes `f = q ∘ h_λ`
with `h_λ = (f, P_λ) : ℝ^n → ℝ^m × ℝ^{n-m}` and `P_λ` a coordinate projection. To apply
Lemma 3.6, which is about self-maps of `ℝ^n`, this development identifies `ℝ^m × ℝ^k` with
`ℝ^{m+k}` by `Fin.append`: `appendL` is the (linear, not isometric for the product norm) map
`(a, b) ↦ (a, b)`, `fstCoords` the projection `q` on the first `m` coordinates, and `sndCoords σ`
the coordinate projection `P_σ x = (x_{σ j})_j` for an embedding `σ : Fin k ↪ Fin (m + k)`
(the book's `λ ∈ Λ(n, n-m)`, strictly increasing; arbitrary embeddings are also finitely many and
suffice). We prove that on the kernel of a surjective linear map some `P_σ` is injective (the
fact behind `A = ⋃_λ A_λ`).
-/

set_option linter.unusedSectionVars false

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Module
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- The projection `q` of `ℝ^{m+k}` onto its first `m` coordinates. -/
noncomputable def fstCoords (m k : ℕ) : 𝔼(m + k) →ₗ[ℝ] 𝔼 m where
  toFun x := WithLp.toLp 2 fun i => x (Fin.castAdd k i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- The coordinate projection `P_σ x = (x_{σ j})_j` of `ℝ^{m+k}` onto `ℝ^k`. -/
noncomputable def sndCoords {m k : ℕ} (σ : Fin k ↪ Fin (m + k)) : 𝔼(m + k) →ₗ[ℝ] 𝔼 k where
  toFun x := WithLp.toLp 2 fun j => x (σ j)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- The identification `ℝ^m × ℝ^k → ℝ^{m+k}`, `(a, b) ↦ (a, b)`. -/
noncomputable def appendLin (m k : ℕ) : 𝔼 m × 𝔼 k →ₗ[ℝ] 𝔼(m + k) where
  toFun p := WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)
  map_add' x y := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' c x := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem fstCoords_appendLin {m k : ℕ} (a : 𝔼 m) (b : 𝔼 k) :
    fstCoords m k (appendLin m k (a, b)) = a := by
  ext i; simp [fstCoords, appendLin]

theorem appendLin_apply {m k : ℕ} (a : 𝔼 m) (b : 𝔼 k) (i : Fin (m + k)) :
    appendLin m k (a, b) i = Fin.append a.ofLp b.ofLp i := rfl

theorem norm_appendLin_sq {m k : ℕ} (a : 𝔼 m) (b : 𝔼 k) :
    ‖appendLin m k (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, appendLin_apply, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, Real.norm_eq_abs, sq_abs]

theorem norm_appendLin_le {m k : ℕ} (a : 𝔼 m) (b : 𝔼 k) :
    ‖appendLin m k (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_appendLin_sq]
  nlinarith [norm_nonneg a, norm_nonneg b]

theorem appendLin_injective (m k : ℕ) : Function.Injective (appendLin m k) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 : ∀ i, a i = a' i := fun i => by
    have := congrArg (fun x : 𝔼(m + k) => x (Fin.castAdd k i)) h
    simpa [appendLin_apply] using this
  have h2 : ∀ j, b j = b' j := fun j => by
    have := congrArg (fun x : 𝔼(m + k) => x (Fin.natAdd m j)) h
    simpa [appendLin_apply] using this
  exact Prod.ext (by ext i; exact h1 i) (by ext j; exact h2 j)

theorem norm_sndCoords_le {m k : ℕ} (σ : Fin k ↪ Fin (m + k)) (x : 𝔼(m + k)) :
    ‖sndCoords σ x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have : ∑ j : Fin k, ‖(sndCoords σ x) j‖ ^ 2 = ∑ i ∈ Finset.univ.map σ, ‖x i‖ ^ 2 := by
    rw [Finset.sum_map]; rfl
  rw [this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)

/-- The map `h_σ = (f, P_σ) : ℝ^{m+k} → ℝ^{m+k}` of the proof of Theorem 3.10. -/
noncomputable def hmap {m k : ℕ} (σ : Fin k ↪ Fin (m + k)) (f : 𝔼(m + k) → 𝔼 m)
    (x : 𝔼(m + k)) : 𝔼(m + k) :=
  appendLin m k (f x, sndCoords σ x)

theorem fstCoords_hmap {m k : ℕ} (σ : Fin k ↪ Fin (m + k)) (f : 𝔼(m + k) → 𝔼 m) :
    (fun x => fstCoords m k (hmap σ f x)) = f := by
  funext x; exact fstCoords_appendLin _ _

theorem lipschitzWith_hmap {m k : ℕ} (σ : Fin k ↪ Fin (m + k)) {f : 𝔼(m + k) → 𝔼 m} {K : ℝ≥0}
    (hf : LipschitzWith K f) : LipschitzWith (K + 1) (hmap σ f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [hmap, dist_eq_norm]
  have : appendLin m k (f x, sndCoords σ x) - appendLin m k (f y, sndCoords σ y) =
      appendLin m k (f x - f y, sndCoords σ (x - y)) := by
    rw [← map_sub]; simp
  rw [this]
  refine (norm_appendLin_le _ _).trans ?_
  have h1 : ‖f x - f y‖ ≤ K * ‖x - y‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul x y
  have h2 := norm_sndCoords_le σ (x - y)
  push_cast
  nlinarith

set_option synthInstance.maxHeartbeats 200000 in
-- the instance search for `ContinuousSMul ℝ (𝔼 m × 𝔼 k)` needs more than the default 20000
/-- `appendLin` as a continuous linear map. -/
noncomputable def appendL (m k : ℕ) : 𝔼 m × 𝔼 k →L[ℝ] 𝔼(m + k) :=
  LinearMap.toContinuousLinearMap (appendLin m k)

/-- `fstCoords` as a continuous linear map. -/
noncomputable def fstL (m k : ℕ) : 𝔼(m + k) →L[ℝ] 𝔼 m :=
  LinearMap.toContinuousLinearMap (fstCoords m k)

/-- `sndCoords σ` as a continuous linear map. -/
noncomputable def sndL {m k : ℕ} (σ : Fin k ↪ Fin (m + k)) : 𝔼(m + k) →L[ℝ] 𝔼 k :=
  LinearMap.toContinuousLinearMap (sndCoords σ)

theorem appendL_apply {m k : ℕ} (p : 𝔼 m × 𝔼 k) : appendL m k p = appendLin m k p := rfl

theorem fstL_apply {m k : ℕ} (x : 𝔼(m + k)) : fstL m k x = fstCoords m k x := rfl

theorem sndL_apply {m k : ℕ} (σ : Fin k ↪ Fin (m + k)) (x : 𝔼(m + k)) :
    sndL σ x = sndCoords σ x := rfl

theorem hmap_eq {m k : ℕ} (σ : Fin k ↪ Fin (m + k)) (f : 𝔼(m + k) → 𝔼 m) :
    hmap σ f = fun x => appendL m k (f x, sndL σ x) := rfl

theorem hasFDerivAt_hmap {m k : ℕ} (σ : Fin k ↪ Fin (m + k)) {f : 𝔼(m + k) → 𝔼 m}
    {x : 𝔼(m + k)} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (hmap σ f) ((appendL m k).comp ((fderiv ℝ f x).prod (sndL σ))) x := by
  rw [hmap_eq]
  exact (appendL m k).hasFDerivAt.comp x (hf.hasFDerivAt.prodMk (sndL σ).hasFDerivAt)

theorem differentiableAt_hmap {m k : ℕ} (σ : Fin k ↪ Fin (m + k)) {f : 𝔼(m + k) → 𝔼 m}
    {x : 𝔼(m + k)} (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (hmap σ f) x :=
  (hasFDerivAt_hmap σ hf).differentiableAt

theorem fderiv_hmap_apply {m k : ℕ} (σ : Fin k ↪ Fin (m + k)) {f : 𝔼(m + k) → 𝔼 m}
    {x : 𝔼(m + k)} (hf : DifferentiableAt ℝ f x) (v : 𝔼(m + k)) :
    fderiv ℝ (hmap σ f) x v = appendLin m k (fderiv ℝ f x v, sndCoords σ v) := by
  rw [(hasFDerivAt_hmap σ hf).fderiv]; rfl

/-- `Df = q ∘ Dh_σ`: the book's `Df = q ∘ Dh`. -/
theorem fderiv_eq_fstL_comp_fderiv_hmap {m k : ℕ} (σ : Fin k ↪ Fin (m + k))
    {f : 𝔼(m + k) → 𝔼 m} {x : 𝔼(m + k)} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x = (fstL m k).comp (fderiv ℝ (hmap σ f) x) := by
  ext1 v
  simp only [ContinuousLinearMap.comp_apply, fderiv_hmap_apply σ hf, fstL_apply]
  exact (fstCoords_appendLin _ _).symm

/-- `Dh_σ(x)` is injective iff `P_σ` is injective on `ker Df(x)`. -/
theorem injective_fderiv_hmap_iff {m k : ℕ} (σ : Fin k ↪ Fin (m + k)) {f : 𝔼(m + k) → 𝔼 m}
    {x : 𝔼(m + k)} (hf : DifferentiableAt ℝ f x) :
    Function.Injective (fderiv ℝ (hmap σ f) x) ↔
      ∀ v, fderiv ℝ f x v = 0 → sndCoords σ v = 0 → v = 0 := by
  rw [injective_iff_map_eq_zero]
  refine forall_congr' fun v => ?_
  rw [fderiv_hmap_apply σ hf]
  constructor
  · intro H h1 h2
    exact H (by rw [h1, h2]; exact map_zero (appendLin m k))
  · intro H h0
    have := appendLin_injective m k (h0.trans (map_zero (appendLin m k)).symm)
    exact H (congrArg Prod.fst this) (congrArg Prod.snd this)

/-- A linear map with positive Jacobian `[[L]]` is surjective. -/
theorem surjective_of_jacGE_pos {m k : ℕ} {L : 𝔼(m + k) →ₗ[ℝ] 𝔼 m} (hL : 0 < jacGE L) :
    Function.Surjective L := by
  rw [jacGE_eq_normDet_adjoint] at hL
  have hinj : Function.Injective (LinearMap.adjoint L) :=
    ((LinearMap.normDet_ne_zero_tfae _).out 1 5).1 hL.ne'
  rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  rw [eq_bot_iff]
  intro u hu
  have : LinearMap.adjoint L u = 0 := by
    refine ext_inner_right ℝ fun x => ?_
    rw [LinearMap.adjoint_inner_left, inner_zero_left]
    simpa [real_inner_comm] using (Submodule.mem_orthogonal _ _).1 hu (L x) ⟨x, rfl⟩
  have := hinj (this.trans (map_zero _).symm)
  simp [this]

/-- **Some coordinate projection is injective on the kernel** (the fact behind
`A = ⋃_λ A_λ` in Case 1, p. 135): if `L : ℝ^{m+k} → ℝ^m` is surjective, there is an embedding
`σ : Fin k ↪ Fin (m + k)` such that `P_σ` is injective on `ker L`. The proof: the coordinate
functionals restricted to the `k`-dimensional space `ker L` span its dual, so `k` of them form a
basis. -/
theorem exists_embedding_injOn_ker {m k : ℕ} {L : 𝔼(m + k) →ₗ[ℝ] 𝔼 m}
    (hL : Function.Surjective L) :
    ∃ σ : Fin k ↪ Fin (m + k), ∀ v ∈ LinearMap.ker L, sndCoords σ v = 0 → v = 0 := by
  classical
  set V := LinearMap.ker L with hV
  have hdim : finrank ℝ V = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hL, finrank_top] at h1
    simp only [finrank_euclideanSpace_fin] at h1
    rw [← hV] at h1
    omega
  let φ : Fin (m + k) → Module.Dual ℝ V := fun i =>
    (EuclideanSpace.proj i : 𝔼(m + k) →L[ℝ] ℝ).toLinearMap ∘ₗ V.subtype
  have hspan : Submodule.span ℝ (Set.range φ) = ⊤ := by
    have hbot : (Submodule.span ℝ (Set.range φ)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv
      have h0 : ∀ i, (v : 𝔼(m + k)) i = 0 := fun i => by
        simpa [φ] using hv (φ i) (Submodule.subset_span ⟨i, rfl⟩)
      have : (v : 𝔼(m + k)) = 0 := by ext i; simpa using h0 i
      simp [Submodule.mem_bot, Subtype.ext_iff, this]
    have := Subspace.dualCoannihilator_dualAnnihilator_eq
      (W := Submodule.span ℝ (Set.range φ))
    rw [hbot, Submodule.dualAnnihilator_bot] at this
    exact this.symm
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ (Set.range φ)
  have hbfin : b.Finite := (Set.finite_range φ).subset hbsub
  have : Fintype b := hbfin.fintype
  have hcard : Fintype.card b = k := by
    have h1 := finrank_span_set_eq_card (R := ℝ) (s := b) hbli
    rw [hbspan, hspan, finrank_top, Subspace.dual_finrank_eq, hdim] at h1
    rw [Set.toFinset_card] at h1
    exact h1.symm
  choose g hg using fun β : b => hbsub β.2
  have ginj : Function.Injective g := fun β β' h => Subtype.ext (by rw [← hg β, ← hg β', h])
  let e : Fin k ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨fun j => g (e j), ginj.comp e.injective⟩, fun v hv hv0 => ?_⟩
  let v' : V := ⟨v, hv⟩
  have hb0 : ∀ β ∈ b, β v' = 0 := by
    intro β hβ
    have h3 : φ (g ⟨β, hβ⟩) = β := hg ⟨β, hβ⟩
    rw [← h3]
    have h2 : (sndCoords ⟨fun j => g (e j), ginj.comp e.injective⟩ v) (e.symm ⟨β, hβ⟩) = 0 := by
      rw [hv0]; rfl
    simpa [φ, sndCoords] using h2
  have hall : ∀ ℓ : Module.Dual ℝ V, ℓ v' = 0 := by
    intro ℓ
    have hℓ : ℓ ∈ Submodule.span ℝ b := by rw [hbspan, hspan]; trivial
    refine Submodule.span_induction (p := fun ℓ _ => ℓ v' = 0) hb0 (by simp) ?_ ?_ hℓ
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]
  have : v' = 0 := (Module.forall_dual_apply_eq_zero_iff ℝ v').1 hall
  simpa [v'] using congrArg Subtype.val this

end AnalysisBase.GeometricMeasure
