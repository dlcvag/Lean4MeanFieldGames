/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Spec.Convex.LegendreCharacterization
import AnalysisBase.Convex.ExtendedRealConvexity
import AnalysisBase.Convex.Biconjugation
import AnalysisBase.Convex.AffineCollineation

/-!
# Definitions, helper lemmas, Lemmas C.2 and C.6

First part of `AnalysisBase.Convex.LegendreCharacterizationLemmas`: the core definitions
(`CvxClass`, `IsOrderReversingInvolution`), matrix and class helper lemmas, the lattice identities
of Lemma C.2 and the delta-type and affine functions of Lemma C.6 and Remark C.7. The helper
lemmas used by the later parts are public.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology Matrix
open scoped Affine

namespace AnalysisBase.Convex

/-! ### Basic matrix and `CvxClass` helper lemmas -/

private lemma matMulVec_add {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matMulVec B (x + y) = matMulVec B x + matMulVec B y := by
  simp [matMulVec, Matrix.mulVec_add]

/-- `matMulVec` is additive in the vector (subtraction). -/
lemma matMulVec_sub {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    matMulVec B (x - y) = matMulVec B x - matMulVec B y := by
  simp [matMulVec, Matrix.mulVec_sub]

/-- `matMulVec` commutes with scalar multiplication of the vector. -/
lemma matMulVec_smul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec B (c • x) = c • matMulVec B x := by
  simp [matMulVec, Matrix.mulVec_smul]

/-- `matMulVec` commutes with scalar multiplication of the matrix. -/
lemma smul_matMulVec {n : ℕ} (c : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec (c • B) x = c • matMulVec B x := by
  simp [matMulVec, Matrix.smul_mulVec]

/-- `matMulVec` of a product of matrices is the composite of the `matMulVec`s. -/
lemma matMulVec_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec (A * B) x = matMulVec A (matMulVec B x) := by
  unfold matMulVec
  rw [ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec]

/-- `matMulVec` of the identity matrix is the identity. -/
lemma matMulVec_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  simp [matMulVec]

/-- Moving a matrix across the inner product replaces it by its transpose. -/
lemma inner_matMulVec_left {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (z x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (matMulVec B z) x = inner ℝ z (matMulVec Bᵀ x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [matMulVec]
  change dotProduct (EuclideanSpace.equiv (Fin n) ℝ x)
      (B.mulVec (EuclideanSpace.equiv (Fin n) ℝ z)) =
    dotProduct (Bᵀ.mulVec (EuclideanSpace.equiv (Fin n) ℝ x))
      (EuclideanSpace.equiv (Fin n) ℝ z)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma constTop_mem_cvxClass (n : ℕ) :
    (fun _ : EuclideanSpace ℝ (Fin n) => (⊤ : EReal)) ∈ CvxClass n := by
  refine ⟨?_, continuous_const.lowerSemicontinuous, Or.inl (fun _ => top_ne_bot)⟩
  rw [erealConvex_iff_convex_realEpigraph]
  have hemp : {z : EuclideanSpace ℝ (Fin n) × ℝ | (⊤ : EReal) ≤ (z.2 : EReal)} = ∅ := by
    ext ⟨x, r⟩; simp
  rw [hemp]
  exact convex_empty

private lemma constBot_mem_cvxClass (n : ℕ) :
    (fun _ : EuclideanSpace ℝ (Fin n) => (⊥ : EReal)) ∈ CvxClass n := by
  refine ⟨?_, continuous_const.lowerSemicontinuous, Or.inr rfl⟩
  rw [erealConvex_iff_convex_realEpigraph]
  have huniv : {z : EuclideanSpace ℝ (Fin n) × ℝ | (⊥ : EReal) ≤ (z.2 : EReal)} = Set.univ := by
    ext ⟨x, r⟩; simp
  rw [huniv]
  exact convex_univ

/-- A delta-type function takes its finite value `c` at its base point `z`. -/
lemma deltaFn_self {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    deltaFn z c z = (c : EReal) := by
  classical simp [deltaFn]

/-- A delta-type function is `⊤` away from its base point. -/
lemma deltaFn_ne {n : ℕ} {z x : EuclideanSpace ℝ (Fin n)} (hxz : x ≠ z) (c : ℝ) :
    deltaFn z c x = ⊤ := by
  classical simp [deltaFn, hxz]

/-- Delta-type functions belong to `CvxClass n`. -/
lemma deltaFn_mem_cvxClass {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    deltaFn z c ∈ CvxClass n := by
  have hepi : {q : EuclideanSpace ℝ (Fin n) × ℝ | deltaFn z c q.1 ≤ (q.2 : EReal)} =
      ({z} : Set (EuclideanSpace ℝ (Fin n))) ×ˢ Set.Ici c := by
    ext ⟨x, r⟩
    simp only [mem_ofPred_eq, mem_prod, mem_singleton_iff, mem_Ici]
    by_cases hx : x = z
    · subst hx; simp [deltaFn_self]
    · simp [deltaFn_ne hx, hx]
  refine ⟨?_, ?_, Or.inl fun x => ?_⟩
  · rw [erealConvex_iff_convex_realEpigraph, hepi]
    exact (convex_singleton z).prod (convex_Ici c)
  · rw [lowerSemicontinuous_iff_isClosed_realEpigraph, hepi]
    exact isClosed_singleton.prod isClosed_Ici
  · by_cases hx : x = z
    · rw [hx, deltaFn_self]; exact EReal.coe_ne_bot c
    · rw [deltaFn_ne hx]; exact top_ne_bot

/-- Affine functions belong to `CvxClass n`. -/
lemma affineFn_mem_cvxClass {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    affineFn a s ∈ CvxClass n := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => inner ℝ a x + s) :=
    (continuous_const.inner continuous_id).add continuous_const
  refine ⟨?_, (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous,
    Or.inl (fun _ => EReal.coe_ne_bot _)⟩
  rw [erealConvex_iff_convex_realEpigraph]
  rintro ⟨x, r₁⟩ hr₁ ⟨y, r₂⟩ hr₂ u v hu hv huv
  simp only [mem_ofPred_eq, affineFn, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] at hr₁ hr₂ ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have h1 : u * (inner ℝ a x + s) ≤ u * r₁ := mul_le_mul_of_nonneg_left hr₁ hu
  have h2 : v * (inner ℝ a y + s) ≤ v * r₂ := mul_le_mul_of_nonneg_left hr₂ hv
  have hs : u * inner ℝ a x + v * inner ℝ a y + s =
      u * (inner ℝ a x + s) + v * (inner ℝ a y + s) := by linear_combination -s * huv
  linarith

private lemma iSup_mem_cvxClass {n : ℕ} {ι : Type*}
    {f : ι → EuclideanSpace ℝ (Fin n) → EReal} (hf : ∀ α, f α ∈ CvxClass n) :
    (fun x => ⨆ α, f α x) ∈ CvxClass n := by
  refine ⟨erealConvex_iSup fun α => (hf α).1, lowerSemicontinuous_iSup fun α => (hf α).2.1, ?_⟩
  by_cases h : ∃ α, ∀ x, f α x ≠ ⊥
  · left
    obtain ⟨α, hα⟩ := h
    intro x
    exact ne_bot_of_le_ne_bot (hα x) (le_iSup (fun β => f β x) α)
  · right
    push Not at h
    ext x
    rw [iSup_eq_bot]
    intro α
    rcases (hf α).2.2 with hnb | hbot
    · obtain ⟨y, hy⟩ := h α
      exact absurd hy (hnb y)
    · rw [hbot]

private lemma convexEnvelopeInf_mem_cvxClass {n : ℕ} {ι : Type*}
    (f : ι → EuclideanSpace ℝ (Fin n) → EReal) :
    convexEnvelopeInf f ∈ CvxClass n :=
  iSup_mem_cvxClass fun g => g.2.1

/-- The convex envelope of an infimum lies below each member of the family. -/
lemma convexEnvelopeInf_le {n : ℕ} {ι : Type*}
    (f : ι → EuclideanSpace ℝ (Fin n) → EReal) (α : ι) :
    convexEnvelopeInf f ≤ f α := fun x => iSup_le fun g => g.2.2 α x

/-- A function of `CvxClass n` lying below every member of a family lies below its convex envelope.
-/
lemma le_convexEnvelopeInf {n : ℕ} {ι : Type*}
    {f : ι → EuclideanSpace ℝ (Fin n) → EReal}
    {g : EuclideanSpace ℝ (Fin n) → EReal} (hg : g ∈ CvxClass n) (hle : ∀ α, g ≤ f α) :
    g ≤ convexEnvelopeInf f :=
  fun x => le_iSup (fun h : {h // h ∈ CvxClass n ∧ ∀ α, h ≤ f α} => h.1 x) ⟨g, hg, hle⟩

/-- An order-reversing involution reverses the order on `CvxClass n` in both directions. -/
lemma orderReversingInvolution_le_iff {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    {φ ψ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : φ ∈ CvxClass n) (hψ : ψ ∈ CvxClass n) :
    φ ≤ ψ ↔ T ψ ≤ T φ :=
  ⟨hT.2.2 hφ hψ, fun h => by
    have := hT.2.2 (hT.1 hψ) (hT.1 hφ) h
    rwa [hT.2.1 hφ, hT.2.1 hψ] at this⟩

private lemma orderReversingInvolution_inj {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    {φ ψ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : φ ∈ CvxClass n) (hψ : ψ ∈ CvxClass n)
    (heq : T φ = T ψ) : φ = ψ := by
  have := congrArg T heq
  rwa [hT.2.1 hφ, hT.2.1 hψ] at this

/-- An order-reversing involution maps the constant `⊤` to the constant `⊥`. -/
lemma orderReversingInvolution_constTop {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) :
    T (fun _ => ⊤) = fun _ => ⊥ := by
  have hle : T (fun _ => ⊤) ≤ T (T (fun _ => ⊥)) :=
    hT.2.2 (hT.1 (constBot_mem_cvxClass n)) (constTop_mem_cvxClass n) (fun _ => le_top)
  rw [hT.2.1 (constBot_mem_cvxClass n)] at hle
  exact le_antisymm hle (fun _ => bot_le)

/-- An order-reversing involution maps the constant `⊥` to the constant `⊤`. -/
lemma orderReversingInvolution_constBot {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) :
    T (fun _ => ⊥) = fun _ => ⊤ := by
  rw [← orderReversingInvolution_constTop hT, hT.2.1 (constTop_mem_cvxClass n)]

/-- If one affine function lies below another, they have the same slope and ordered offsets. -/
lemma eq_of_affineFn_le_affineFn {n : ℕ}
    {a₁ a₂ : EuclideanSpace ℝ (Fin n)} {s₁ s₂ : ℝ}
    (hle : affineFn a₁ s₁ ≤ affineFn a₂ s₂) : a₁ = a₂ ∧ s₁ ≤ s₂ := by
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin n), inner ℝ (a₁ - a₂) x ≤ s₂ - s₁ := by
    intro x
    have hx := EReal.coe_le_coe_iff.mp (hle x)
    rw [inner_sub_left]
    linarith
  have ha : a₁ = a₂ := by
    by_contra hne
    have hpos : 0 < ‖a₁ - a₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    let t : ℝ := (|s₂ - s₁| + 1) / ‖a₁ - a₂‖ ^ 2
    have ht : 0 < t := div_pos (by positivity) hpos
    have h := hpoint (t • (a₁ - a₂))
    rw [inner_smul_right, real_inner_self_eq_norm_sq] at h
    have hval : t * ‖a₁ - a₂‖ ^ 2 = |s₂ - s₁| + 1 := div_mul_cancel₀ _ hpos.ne'
    have habs : s₂ - s₁ ≤ |s₂ - s₁| := le_abs_self _
    linarith
  subst ha
  have hs : s₁ ≤ s₂ := by
    have h0 := hpoint 0
    simp only [sub_self, inner_zero_left] at h0
    linarith
  exact ⟨rfl, hs⟩

/-- Equal affine functions have the same slope and the same offset. -/
lemma eq_of_affineFn_eq_affineFn {n : ℕ}
    {a₁ a₂ : EuclideanSpace ℝ (Fin n)} {s₁ s₂ : ℝ}
    (heq : affineFn a₁ s₁ = affineFn a₂ s₂) : a₁ = a₂ ∧ s₁ = s₂ := by
  have h1 := eq_of_affineFn_le_affineFn heq.le
  have h2 := eq_of_affineFn_le_affineFn heq.symm.le
  exact ⟨h1.1, le_antisymm h1.2 h2.2⟩

/-- If one delta-type function lies below another, they have the same base point and ordered values.
-/
lemma eq_of_deltaFn_le_deltaFn {n : ℕ}
    {z₁ z₂ : EuclideanSpace ℝ (Fin n)} {c₁ c₂ : ℝ}
    (hle : deltaFn z₁ c₁ ≤ deltaFn z₂ c₂) : z₁ = z₂ ∧ c₁ ≤ c₂ := by
  have hz : z₁ = z₂ := by
    by_contra hne
    have h := hle z₂
    rw [deltaFn_ne (Ne.symm hne), deltaFn_self] at h
    exact not_le.mpr (EReal.coe_lt_top c₂) h
  subst hz
  have hc := hle z₁
  rw [deltaFn_self, deltaFn_self, EReal.coe_le_coe_iff] at hc
  exact ⟨rfl, hc⟩

/-- Equal delta-type functions have the same base point and the same value. -/
lemma eq_of_deltaFn_eq_deltaFn {n : ℕ}
    {z₁ z₂ : EuclideanSpace ℝ (Fin n)} {c₁ c₂ : ℝ}
    (heq : deltaFn z₁ c₁ = deltaFn z₂ c₂) : z₁ = z₂ ∧ c₁ = c₂ := by
  have h1 := eq_of_deltaFn_le_deltaFn heq.le
  have h2 := eq_of_deltaFn_le_deltaFn heq.symm.le
  exact ⟨h1.1, le_antisymm h1.2 h2.2⟩

/-- A function of `CvxClass n` that is neither constant `⊤` nor constant `⊥` is proper. -/
lemma cvxClass_isProper_of_ne_const {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : φ ∈ CvxClass n)
    (htop : φ ≠ fun _ => ⊤) (hbot : φ ≠ fun _ => ⊥) : IsProper φ := by
  refine ⟨?_, ?_⟩
  · rcases hφ.2.2 with h | h
    · exact h
    · exact absurd h hbot
  · by_contra hall
    push Not at hall
    exact htop (funext hall)

private lemma convexOn_of_cvxClass_proper {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : φ ∈ CvxClass n) (hprop : IsProper φ) :
    ConvexOn ℝ {x | φ x < ⊤} (fun x => (φ x).toReal) := by
  have hepi := (erealConvex_iff_convex_realEpigraph φ).mp hφ.1
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    have hx_mem : (x, (φ x).toReal) ∈
        {q : EuclideanSpace ℝ (Fin n) × ℝ | φ q.1 ≤ (q.2 : EReal)} := by
      simp [EReal.coe_toReal hx.ne (hprop.1 x)]
    have hy_mem : (y, (φ y).toReal) ∈
        {q : EuclideanSpace ℝ (Fin n) × ℝ | φ q.1 ≤ (q.2 : EReal)} := by
      simp [EReal.coe_toReal hy.ne (hprop.1 y)]
    have hcomb := hepi hx_mem hy_mem ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    exact lt_of_le_of_lt hcomb (EReal.coe_lt_top _)
  · intro x hx y hy a b ha hb hab
    have hx_mem : (x, (φ x).toReal) ∈
        {q : EuclideanSpace ℝ (Fin n) × ℝ | φ q.1 ≤ (q.2 : EReal)} := by
      simp [EReal.coe_toReal hx.ne (hprop.1 x)]
    have hy_mem : (y, (φ y).toReal) ∈
        {q : EuclideanSpace ℝ (Fin n) × ℝ | φ q.1 ≤ (q.2 : EReal)} := by
      simp [EReal.coe_toReal hy.ne (hprop.1 y)]
    have hcomb := hepi hx_mem hy_mem ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
    have htop : φ (a • x + b • y) < ⊤ := lt_of_le_of_lt hcomb (EReal.coe_lt_top _)
    rw [← EReal.coe_toReal htop.ne (hprop.1 _), EReal.coe_le_coe_iff] at hcomb
    simpa [smul_eq_mul] using hcomb

/-! ### Lemma C.2: Lattice identities for `T` -/

/-- **Lemma C.2 (first identity)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 61–68):
For any family `{f_α}` in `CvxClass n`, `T (ˇinf_α f_α) = sup_α T(f_α)`. -/
theorem orderReversingInvolution_convexEnvelopeInf {n : ℕ} {ι : Type*}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    {f : ι → EuclideanSpace ℝ (Fin n) → EReal} (hf : ∀ α, f α ∈ CvxClass n) :
    T (convexEnvelopeInf f) = fun x => ⨆ α, T (f α) x := by
  have hsup_mem : (fun x => ⨆ α, T (f α) x) ∈ CvxClass n :=
    iSup_mem_cvxClass fun α => hT.1 (hf α)
  apply le_antisymm
  · let g := T (fun x => ⨆ α, T (f α) x)
    have hg_mem : g ∈ CvxClass n := hT.1 hsup_mem
    have hTg : T g = fun x => ⨆ α, T (f α) x := hT.2.1 hsup_mem
    have hg_le : ∀ α, g ≤ f α := fun α => by
      rw [orderReversingInvolution_le_iff hT hg_mem (hf α), hTg]
      exact fun x => le_iSup (fun β => T (f β) x) α
    have hg_env : g ≤ convexEnvelopeInf f := le_convexEnvelopeInf hg_mem hg_le
    have hge := hT.2.2 hg_mem (convexEnvelopeInf_mem_cvxClass f) hg_env
    rwa [hTg] at hge
  · intro x
    refine iSup_le fun α => ?_
    exact hT.2.2 (convexEnvelopeInf_mem_cvxClass f) (hf α) (convexEnvelopeInf_le f α) x

/-- **Lemma C.2 (second identity)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 61–68):
For any family `{f_α}` in `CvxClass n`, `ˇinf_α T(f_α) = T (sup_α f_α)`. -/
theorem orderReversingInvolution_iSup {n : ℕ} {ι : Type*}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    {f : ι → EuclideanSpace ℝ (Fin n) → EReal} (hf : ∀ α, f α ∈ CvxClass n) :
    convexEnvelopeInf (fun α => T (f α)) = T (fun x => ⨆ α, f α x) := by
  have h1 := orderReversingInvolution_convexEnvelopeInf hT (f := fun α => T (f α))
    (fun α => hT.1 (hf α))
  have h2 : (fun x => ⨆ α, T (T (f α)) x) = fun x => ⨆ α, f α x := by
    ext x; congr 1 with α; rw [hT.2.1 (hf α)]
  rw [h2] at h1
  have := congrArg T h1
  rwa [hT.2.1 (convexEnvelopeInf_mem_cvxClass _)] at this

/-! ### Lemma C.6 and Remark C.7: Delta-type and affine functions -/

private lemma exists_two_affine_minorants_of_not_affine {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : φ ∈ CvxClass n) (hprop : IsProper φ)
    (hnaff : ¬ ∃ a : EuclideanSpace ℝ (Fin n), ∃ s : ℝ, φ = affineFn a s) :
    ∃ a₁ a₂ : EuclideanSpace ℝ (Fin n), ∃ s₁ s₂ : ℝ,
      a₁ ≠ a₂ ∧ affineFn a₁ s₁ ≤ φ ∧ affineFn a₂ s₂ ≤ φ := by
  have hc := convexOn_of_cvxClass_proper hφ hprop
  obtain ⟨p₀, c₀, hmin₀⟩ := exists_affine_minorant φ hprop hc hφ.2.1
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  let a₀ : EuclideanSpace ℝ (Fin n) := e.symm p₀
  have hmin₀' : affineFn a₀ (-c₀) ≤ φ := by
    intro y
    have h := hmin₀ y
    have hp : p₀ y = inner ℝ a₀ y := by
      change p₀ y = e a₀ y
      simp [a₀]
    simpa [affineFn, hp, sub_eq_add_neg] using h
  by_contra hall
  push Not at hall
  -- Every affine minorant has slope a₀
  have hall_p : ∀ (p : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (c : ℝ),
      (∀ y, ((p y - c : ℝ) : EReal) ≤ φ y) → p = p₀ := by
    intro p c hmin
    let a := e.symm p
    have hmin' : affineFn a (-c) ≤ φ := by
      intro y
      have h := hmin y
      have hp : p y = inner ℝ a y := by change p y = e a y; simp [a]
      simpa [affineFn, hp, sub_eq_add_neg] using h
    by_contra hne
    have hane : a ≠ a₀ := fun h => hne (by simpa [a, a₀] using congrArg e h)
    exact hall a a₀ (-c) (-c₀) hane hmin' hmin₀'
  -- Then φ(x) = ⟪a₀, x⟫ + sup_c (-c) over minorants of slope a₀
  let S : Set ℝ := {s : ℝ | affineFn a₀ s ≤ φ}
  have hS_ne : S.Nonempty := ⟨-c₀, hmin₀'⟩
  obtain ⟨x₀, hx₀_top⟩ := hprop.2
  have hx₀_bot : φ x₀ ≠ ⊥ := hprop.1 x₀
  lift φ x₀ to ℝ using ⟨hx₀_top, hx₀_bot⟩ with r₀ hr₀
  have hS_bdd : BddAbove S := by
    refine ⟨r₀ - inner ℝ a₀ x₀, fun s hs => ?_⟩
    have h := hs x₀
    rw [← hr₀] at h
    have hle := EReal.coe_le_coe_iff.mp h
    linarith
  let s₀ : ℝ := sSup S
  have hφ_eq : φ = affineFn a₀ s₀ := by
    ext x
    rw [affine_minorant_representation φ hprop hc hφ.2.1 x]
    apply le_antisymm
    · refine iSup_le fun p => iSup_le fun c => iSup_le fun hmin => ?_
      have hp : p = p₀ := hall_p p c hmin
      subst p
      have hmem : -c ∈ S := by
        intro y
        have h := hmin y
        have hp₀ : p₀ y = inner ℝ a₀ y := by change p₀ y = e a₀ y; simp [a₀]
        simpa [affineFn, hp₀, sub_eq_add_neg] using h
      have hle : -c ≤ s₀ := le_csSup hS_bdd hmem
      have hp₀x : p₀ x = inner ℝ a₀ x := by change p₀ x = e a₀ x; simp [a₀]
      rw [affineFn, hp₀x, EReal.coe_le_coe_iff]
      linarith
    · rw [affineFn]
      -- Show (⟪a₀, x⟫ + s₀ : EReal) ≤ iSup
      by_contra hlt
      push Not at hlt
      let L : EReal := ⨆ (p : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (c : ℝ)
        (_ : ∀ y, ((p y - c : ℝ) : EReal) ≤ φ y), ((p x - c : ℝ) : EReal)
      have hL_lt : L < ((inner ℝ a₀ x + s₀ : ℝ) : EReal) := hlt
      have hL_ge : ((inner ℝ a₀ x + (-c₀) : ℝ) : EReal) ≤ L := by
        have hp₀x : p₀ x = inner ℝ a₀ x := by change p₀ x = e a₀ x; simp [a₀]
        have : ((p₀ x - c₀ : ℝ) : EReal) ≤ L :=
          le_iSup_of_le p₀ (le_iSup_of_le c₀ (le_iSup_of_le hmin₀ le_rfl))
        simpa [hp₀x, sub_eq_add_neg] using this
      have hL_bot : L ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hL_ge
      have hL_top : L ≠ ⊤ := ne_top_of_lt hL_lt
      lift L to ℝ using ⟨hL_top, hL_bot⟩ with rL hrL
      have hrL_lt : rL < inner ℝ a₀ x + s₀ := EReal.coe_lt_coe_iff.mp (hrL ▸ hL_lt)
      have hε : rL - inner ℝ a₀ x < s₀ := by linarith
      obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup hS_ne hε
      have hmin_s : ∀ y, ((p₀ y - (-s) : ℝ) : EReal) ≤ φ y := by
        intro y
        have h := hs_mem y
        have hp₀y : p₀ y = inner ℝ a₀ y := by change p₀ y = e a₀ y; simp [a₀]
        simpa [affineFn, hp₀y, sub_neg_eq_add] using h
      have hle_L : ((p₀ x - (-s) : ℝ) : EReal) ≤ (rL : EReal) := by
        rw [hrL]
        exact le_iSup_of_le p₀ (le_iSup_of_le (-s) (le_iSup_of_le hmin_s le_rfl))
      have hp₀x : p₀ x = inner ℝ a₀ x := by change p₀ x = e a₀ x; simp [a₀]
      rw [hp₀x, sub_neg_eq_add, EReal.coe_le_coe_iff] at hle_L
      linarith
  exact hnaff ⟨a₀, s₀, hφ_eq⟩

private lemma deltaFn_of_le_cvxClass {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    {ψ : EuclideanSpace ℝ (Fin n) → EReal} (_hψ : ψ ∈ CvxClass n)
    (hle : deltaFn z c ≤ ψ) (htop : ψ ≠ fun _ => ⊤) :
    ∃ c' : ℝ, ψ = deltaFn z c' := by
  have hne_z : ∀ x ≠ z, ψ x = ⊤ := fun x hx =>
    top_unique (by have := hle x; rwa [deltaFn_ne hx] at this)
  have hz_top : ψ z ≠ ⊤ := by
    intro hzt
    apply htop
    ext x
    by_cases hx : x = z
    · exact hx ▸ hzt
    · exact hne_z x hx
  have hz_bot : ψ z ≠ ⊥ := by
    have := hle z
    rw [deltaFn_self] at this
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) this
  lift ψ z to ℝ using ⟨hz_top, hz_bot⟩ with c' hc'
  refine ⟨c', ?_⟩
  ext x
  by_cases hx : x = z
  · subst hx; rw [deltaFn_self, hc']
  · rw [deltaFn_ne hx, hne_z x hx]

private lemma affine_of_T_eq_deltaFn {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T)
    {φ : EuclideanSpace ℝ (Fin n) → EReal} (hφ : φ ∈ CvxClass n)
    {z : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hTφ : T φ = deltaFn z c) :
    ∃ a : EuclideanSpace ℝ (Fin n), ∃ s : ℝ, φ = affineFn a s := by
  have hφ_top : φ ≠ fun _ => ⊤ := by
    intro h
    rw [h, orderReversingInvolution_constTop hT] at hTφ
    have h0 := congrFun hTφ z
    rw [deltaFn_self] at h0
    exact EReal.coe_ne_bot c h0.symm
  have hφ_bot : φ ≠ fun _ => ⊥ := by
    intro h
    rw [h, orderReversingInvolution_constBot hT] at hTφ
    have h0 := congrFun hTφ z
    rw [deltaFn_self] at h0
    exact EReal.coe_ne_top c h0.symm
  have hprop : IsProper φ := cvxClass_isProper_of_ne_const hφ hφ_top hφ_bot
  by_contra hnaff
  obtain ⟨a₁, a₂, s₁, s₂, hane, hle₁, hle₂⟩ :=
    exists_two_affine_minorants_of_not_affine hφ hprop hnaff
  have hge₁ : deltaFn z c ≤ T (affineFn a₁ s₁) := by
    rw [← hTφ]; exact hT.2.2 (affineFn_mem_cvxClass a₁ s₁) hφ hle₁
  have hge₂ : deltaFn z c ≤ T (affineFn a₂ s₂) := by
    rw [← hTφ]; exact hT.2.2 (affineFn_mem_cvxClass a₂ s₂) hφ hle₂
  have hne_top₁ : T (affineFn a₁ s₁) ≠ fun _ => ⊤ := by
    intro h
    have hbot := orderReversingInvolution_inj hT (affineFn_mem_cvxClass a₁ s₁)
      (constBot_mem_cvxClass n) (h.trans (orderReversingInvolution_constBot hT).symm)
    have h0 := congrFun hbot 0
    exact EReal.coe_ne_bot _ h0
  have hne_top₂ : T (affineFn a₂ s₂) ≠ fun _ => ⊤ := by
    intro h
    have hbot := orderReversingInvolution_inj hT (affineFn_mem_cvxClass a₂ s₂)
      (constBot_mem_cvxClass n) (h.trans (orderReversingInvolution_constBot hT).symm)
    have h0 := congrFun hbot 0
    exact EReal.coe_ne_bot _ h0
  obtain ⟨c₁, hc₁⟩ := deltaFn_of_le_cvxClass (hT.1 (affineFn_mem_cvxClass a₁ s₁)) hge₁ hne_top₁
  obtain ⟨c₂, hc₂⟩ := deltaFn_of_le_cvxClass (hT.1 (affineFn_mem_cvxClass a₂ s₂)) hge₂ hne_top₂
  -- Compare c₁ and c₂: one of deltaFn z c₁, deltaFn z c₂ is ≤ the other
  rcases le_total c₁ c₂ with hle | hle
  · have hTle : T (affineFn a₁ s₁) ≤ T (affineFn a₂ s₂) := by
      rw [hc₁, hc₂]
      intro x
      by_cases hx : x = z
      · subst hx; simpa [deltaFn_self] using hle
      · simp [deltaFn_ne hx]
    have haff_le : affineFn a₂ s₂ ≤ affineFn a₁ s₁ :=
      (orderReversingInvolution_le_iff hT (affineFn_mem_cvxClass a₂ s₂)
        (affineFn_mem_cvxClass a₁ s₁)).mpr hTle
    exact hane (eq_of_affineFn_le_affineFn haff_le).1.symm
  · have hTle : T (affineFn a₂ s₂) ≤ T (affineFn a₁ s₁) := by
      rw [hc₁, hc₂]
      intro x
      by_cases hx : x = z
      · subst hx; simpa [deltaFn_self] using hle
      · simp [deltaFn_ne hx]
    have haff_le : affineFn a₁ s₁ ≤ affineFn a₂ s₂ :=
      (orderReversingInvolution_le_iff hT (affineFn_mem_cvxClass a₁ s₁)
        (affineFn_mem_cvxClass a₂ s₂)).mpr hTle
    exact hane (eq_of_affineFn_le_affineFn haff_le).1

/-- **Lemma C.6 (delta to affine)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 186–188):
`T` maps every delta-type function `deltaFn z c` to an affine function `affineFn a s`. -/
theorem orderReversingInvolution_deltaFn_exists_affineFn {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ∃ a : EuclideanSpace ℝ (Fin n), ∃ s : ℝ, T (deltaFn z c) = affineFn a s :=
  affine_of_T_eq_deltaFn hT (hT.1 (deltaFn_mem_cvxClass z c)) (hT.2.1 (deltaFn_mem_cvxClass z c))

/-- **Lemma C.6 (affine to delta)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`appendix-L-characterization.tex`, lines 186–188):
`T` maps every affine function `affineFn a s` to a delta-type function `deltaFn z c`. -/
theorem orderReversingInvolution_affineFn_exists_deltaFn {n : ℕ}
    {T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}
    (hT : IsOrderReversingInvolution T) (a : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    ∃ z : EuclideanSpace ℝ (Fin n), ∃ c : ℝ, T (affineFn a s) = deltaFn z c := by
  let ψ := T (affineFn a s)
  have hψ : ψ ∈ CvxClass n := hT.1 (affineFn_mem_cvxClass a s)
  have hψ_top : ψ ≠ fun _ => ⊤ := by
    intro h
    have hbot := orderReversingInvolution_inj hT (affineFn_mem_cvxClass a s)
      (constBot_mem_cvxClass n) (h.trans (orderReversingInvolution_constBot hT).symm)
    exact EReal.coe_ne_bot _ (congrFun hbot 0)
  have hψ_bot : ψ ≠ fun _ => ⊥ := by
    intro h
    have htop := orderReversingInvolution_inj hT (affineFn_mem_cvxClass a s)
      (constTop_mem_cvxClass n) (h.trans (orderReversingInvolution_constTop hT).symm)
    exact EReal.coe_ne_top _ (congrFun htop 0)
  have hprop : IsProper ψ := cvxClass_isProper_of_ne_const hψ hψ_top hψ_bot
  obtain ⟨y, hy_top⟩ := hprop.2
  have hy_bot : ψ y ≠ ⊥ := hprop.1 y
  lift ψ y to ℝ using ⟨hy_top, hy_bot⟩ with ry hry
  -- Show ψ x = ⊤ for all x ≠ y
  have hall_top : ∀ z ≠ y, ψ z = ⊤ := by
    intro z hzy
    by_contra hz_top
    have hz_bot : ψ z ≠ ⊥ := hprop.1 z
    lift ψ z to ℝ using ⟨hz_top, hz_bot⟩ with rz hrz
    let c : ℝ := max ry rz
    have hle_y : ψ ≤ deltaFn y c := by
      intro x
      by_cases hx : x = y
      · subst hx; rw [deltaFn_self, ← hry, EReal.coe_le_coe_iff]; exact le_max_left _ _
      · rw [deltaFn_ne hx]; exact le_top
    have hle_z : ψ ≤ deltaFn z c := by
      intro x
      by_cases hx : x = z
      · subst hx; rw [deltaFn_self, ← hrz, EReal.coe_le_coe_iff]; exact le_max_right _ _
      · rw [deltaFn_ne hx]; exact le_top
    obtain ⟨a₁, s₁, h₁⟩ := orderReversingInvolution_deltaFn_exists_affineFn hT y c
    obtain ⟨a₂, s₂, h₂⟩ := orderReversingInvolution_deltaFn_exists_affineFn hT z c
    have haff₁ : affineFn a₁ s₁ ≤ affineFn a s := by
      rw [← h₁]
      have := hT.2.2 hψ (deltaFn_mem_cvxClass y c) hle_y
      rwa [show T ψ = affineFn a s from hT.2.1 (affineFn_mem_cvxClass a s)] at this
    have haff₂ : affineFn a₂ s₂ ≤ affineFn a s := by
      rw [← h₂]
      have := hT.2.2 hψ (deltaFn_mem_cvxClass z c) hle_z
      rwa [show T ψ = affineFn a s from hT.2.1 (affineFn_mem_cvxClass a s)] at this
    have ha₁ : a₁ = a := (eq_of_affineFn_le_affineFn haff₁).1
    have ha₂ : a₂ = a := (eq_of_affineFn_le_affineFn haff₂).1
    rw [ha₁] at h₁
    rw [ha₂] at h₂
    rcases le_total s₁ s₂ with hs | hs
    · have h12 : affineFn a s₁ ≤ affineFn a s₂ := fun x => by
        simp only [affineFn, EReal.coe_le_coe_iff]; linarith
      have hT12 := hT.2.2 (affineFn_mem_cvxClass a s₁) (affineFn_mem_cvxClass a s₂) h12
      rw [← h₁, ← h₂, hT.2.1 (deltaFn_mem_cvxClass y c), hT.2.1 (deltaFn_mem_cvxClass z c)] at hT12
      exact hzy (eq_of_deltaFn_le_deltaFn hT12).1
    · have h21 : affineFn a s₂ ≤ affineFn a s₁ := fun x => by
        simp only [affineFn, EReal.coe_le_coe_iff]; linarith
      have hT21 := hT.2.2 (affineFn_mem_cvxClass a s₂) (affineFn_mem_cvxClass a s₁) h21
      rw [← h₁, ← h₂, hT.2.1 (deltaFn_mem_cvxClass y c), hT.2.1 (deltaFn_mem_cvxClass z c)] at hT21
      exact hzy (eq_of_deltaFn_le_deltaFn hT21).1.symm
  refine ⟨y, ry, ?_⟩
  ext x
  change ψ x = deltaFn y ry x
  by_cases hx : x = y
  · subst hx; rw [deltaFn_self, ← hry]
  · rw [deltaFn_ne hx, hall_top x hx]

end AnalysisBase.Convex
