/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.LipschitzExtension
import AnalysisBase.GeometricMeasure.SelfMapPieces

/-!
# Decomposition for Lipschitz self-maps of Euclidean space

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Lemma 3.6 (p. 132) with the proof of pp. 132–134.

The proof is the book's. Lemma 3.3 for `h` gives Borel sets `E_k` and automorphisms `T_k`;
`(h|E_k)⁻¹` is Lipschitz, so Theorem 3.1 gives a Lipschitz extension `h_k` of it
(`AnalysisBase.Lp.exists_lipschitzWith_extension_euclideanSpace`). By Theorem 3.3(ii)
(`ae_fderiv_comp_eq_id_of_locallyLipschitz`), `Dh_k(h x) Dh(x) = I` for a.e. `x ∈ E_k` (Claim #1),
so `Jh_k(h x) Jh(x) = 1` there. Lemma 3.3 for `h_k` gives Borel sets `F_j^k` and automorphisms
`R_j^k`, and `D_j^k = E_k ∩ h⁻¹(F_j^k)`, `S_j^k = (R_j^k)⁻¹` (steps 3 and 4, with Claim #2: the
set `E_k - ⋃_j D_j^k` is the image under the Lipschitz map `h_k` of a null set). The Lipschitz and
Jacobian bounds of Claim #3 follow from those for `h_k` on `F_j^k`.

Differences from the printed text. (1) The formal statement asks for the Jacobian bound, with
differentiability of `h`, at *every* point of `D_k` (the printed proof gives it almost everywhere:
`Jh_k(h x) Jh(x) = 1` holds only a.e.). Hence a Borel null set `Z_k ⊇` the exceptional set of
Theorem 3.3(ii) is removed from `E_k`: `D_j^k := (E_k ∩ h⁻¹(F_j^k)) \ Z_k`. The same `Z_k` is
removed for all `j`, so that Claim #2 holds with the extra null set `Z_k`. (2) The pieces are
made pairwise disjoint (`disjointed`), which the book assumes at its first use (Theorem 3.10); every
property passes to subsets. (3) The countable family `(k, j)` is indexed by `ℕ` with `Nat.unpair`.
-/

open MeasureTheory Metric Set Module
open scoped NNReal

namespace AnalysisBase.GeometricMeasure

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The decomposition of Lemma 3.6, with the properties of each piece collected in
`IsGoodSelfPiece`. -/
theorem exists_goodSelfPieces {h : 𝔼 → 𝔼} {K : ℝ≥0} (hh : LipschitzWith K h) {t : ℝ≥0}
    (ht : 1 < t) :
    ∃ (D : ℕ → Set 𝔼) (S : ℕ → 𝔼 ≃L[ℝ] 𝔼),
      (∀ k, MeasurableSet (D k)) ∧ Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      volume ({x | DifferentiableAt ℝ h x ∧ 0 < (fderiv ℝ h x : 𝔼 →ₗ[ℝ] 𝔼).normDet} \
        ⋃ k, D k) = 0 ∧
      ∀ k, IsGoodSelfPiece h t (D k) (S k) := by
  classical
  have hcont : Continuous h := hh.continuous
  -- Lemma 3.3 for `h`
  obtain ⟨E, T, hEm, -, hEB, hEg⟩ := exists_goodPieces (le_refl n) hcont ht
  -- the Lipschitz extensions `g k` of the inverses `(h|E k)⁻¹`
  have hext : ∀ k, ∃ g : 𝔼 → 𝔼, ∃ L : ℝ≥0, LipschitzWith L g ∧ ∀ x ∈ E k, g (h x) = x := by
    intro k
    obtain ⟨-, hinj, -, -, hl2, -⟩ := hEg k
    have hs : LipschitzWith ‖((T k).symm : 𝔼 →L[ℝ] 𝔼)‖₊ (T k).symm :=
      ((T k).symm : 𝔼 →L[ℝ] 𝔼).lipschitzWith
    have hlip : LipschitzOnWith (‖((T k).symm : 𝔼 →L[ℝ] 𝔼)‖₊ * t)
        (Function.invFunOn h (E k)) (h '' E k) := by
      have := hs.comp_lipschitzOnWith hl2
      simpa [Function.comp_def] using this
    obtain ⟨g, hg, heq⟩ := AnalysisBase.Lp.exists_lipschitzWith_extension_euclideanSpace hlip
    refine ⟨g, _, hg, fun x hx => ?_⟩
    have h1 := heq (Set.mem_image_of_mem h hx)
    rw [h1]
    have : Nonempty 𝔼 := ⟨0⟩
    exact hinj.leftInvOn_invFunOn hx
  choose g L hL hgE using hext
  -- the exceptional null sets of Theorem 3.3(ii)
  have hnull : ∀ k, ∃ Z : Set 𝔼, MeasurableSet Z ∧ volume Z = 0 ∧
      ∀ x ∈ E k, x ∉ Z → DifferentiableAt ℝ h x ∧ DifferentiableAt ℝ (g k) (h x) ∧
        (fderiv ℝ (g k) (h x)).comp (fderiv ℝ h x) = ContinuousLinearMap.id ℝ 𝔼 := by
    intro k
    have hY : MeasurableSet {x | g k (h x) = x} :=
      measurableSet_eq_fun ((hL k).continuous.comp hcont).measurable measurable_id
    have hae := ae_fderiv_comp_eq_id_of_locallyLipschitz hh.locallyLipschitz
      (hL k).locallyLipschitz
    rw [ae_restrict_iff' hY] at hae
    refine ⟨toMeasurable volume {x | ¬ (g k (h x) = x →
      DifferentiableAt ℝ h x ∧ DifferentiableAt ℝ (g k) (h x) ∧
        (fderiv ℝ (g k) (h x)).comp (fderiv ℝ h x) = ContinuousLinearMap.id ℝ 𝔼)},
      measurableSet_toMeasurable _ _, (measure_toMeasurable _).trans (ae_iff.1 hae),
      fun x hx hxZ => ?_⟩
    by_contra hcon
    exact hxZ (subset_toMeasurable _ _ (fun hP => hcon (hP (hgE k x hx))))
  choose Z hZm hZ0 hZP using hnull
  -- Lemma 3.3 for `g k`
  have hF : ∀ k, ∃ (F : ℕ → Set 𝔼) (R : ℕ → 𝔼 ≃L[ℝ] 𝔼), (∀ j, MeasurableSet (F j)) ∧
      {x | DifferentiableAt ℝ (g k) x ∧ 0 < (fderiv ℝ (g k) x : 𝔼 →ₗ[ℝ] 𝔼).normDet} = ⋃ j, F j ∧
      ∀ j, IsGoodPiece (g k) t (F j) (R j) := fun k => by
    obtain ⟨F, R, h1, -, h3, h4⟩ := exists_goodPieces (le_refl n) (hL k).continuous ht
    exact ⟨F, R, fun j => h1 j, h3, h4⟩
  choose F R hFm hFB hFg using hF
  -- the pieces `D k j`
  let D : ℕ → ℕ → Set 𝔼 := fun k j => (E k ∩ h ⁻¹' F k j) \ Z k
  have hDgood : ∀ k j, IsGoodSelfPiece h t (D k j) (R k j).symm := by
    intro k j
    obtain ⟨-, hFinj, hFsym, hF1, hF2, hFJ⟩ := hFg k j
    obtain ⟨-, hEinj, -⟩ := hEg k
    have hnonempty : Nonempty 𝔼 := ⟨0⟩
    refine ⟨((hEm k).inter (hcont.measurable (hFm k j))).diff (hZm k),
      hEinj.mono (fun x hx => hx.1.1), isSymmetric_symm hFsym, ?_, ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_
      have e1 := hgE k x hx.1.1
      have e2 := hgE k x' hx'.1.1
      have := hF2.dist_le_mul x ⟨h x, hx.1.2, e1⟩ x' ⟨h x', hx'.1.2, e2⟩
      have i1 := hFinj.leftInvOn_invFunOn hx.1.2
      have i2 := hFinj.leftInvOn_invFunOn hx'.1.2
      rw [e1] at i1
      rw [e2] at i2
      simpa only [Function.comp, i1, i2, ContinuousLinearEquiv.symm_symm] using this
    · refine LipschitzOnWith.of_dist_le_mul fun z hz z' hz' => ?_
      obtain ⟨x, hx, hxz⟩ := hz
      obtain ⟨x', hx', hxz'⟩ := hz'
      have hinjD : Set.InjOn h (D k j) := hEinj.mono (fun x hx => hx.1.1)
      have hzR : z ∈ R k j '' F k j := ⟨(R k j).symm z, by rw [← hxz]; exact hx.1.2, by simp⟩
      have hzR' : z' ∈ R k j '' F k j :=
        ⟨(R k j).symm z', by rw [← hxz']; exact hx'.1.2, by simp⟩
      have := hF1.dist_le_mul z hzR z' hzR'
      have e1 : Function.invFunOn h (D k j) ((R k j).symm z) = g k ((R k j).symm z) := by
        rw [← hxz, hinjD.leftInvOn_invFunOn hx, hgE k x hx.1.1]
      have e2 : Function.invFunOn h (D k j) ((R k j).symm z') = g k ((R k j).symm z') := by
        rw [← hxz', hinjD.leftInvOn_invFunOn hx', hgE k x' hx'.1.1]
      simpa only [Function.comp, e1, e2] using this
    · intro x hx
      obtain ⟨hxd, hgd, hcomp⟩ := hZP k x hx.1.1 hx.2
      refine ⟨hxd, ?_⟩
      obtain ⟨hlow, hup⟩ := hFJ (h x) hx.1.2
      set A : 𝔼 →L[ℝ] 𝔼 := fderiv ℝ (g k) (h x) with hA
      set B : 𝔼 →L[ℝ] 𝔼 := fderiv ℝ h x with hB
      have hab := abs_det_mul_eq_one hcomp
      have hnA : (A : 𝔼 →ₗ[ℝ] 𝔼).normDet = |LinearMap.det (A : 𝔼 →ₗ[ℝ] 𝔼)| :=
        LinearMap.normDet_eq_abs_det _
      have hnB : (B : 𝔼 →ₗ[ℝ] 𝔼).normDet = |LinearMap.det (B : 𝔼 →ₗ[ℝ] 𝔼)| :=
        LinearMap.normDet_eq_abs_det _
      rw [hnA] at hlow hup
      rw [hnB, abs_det_symm]
      set a := |LinearMap.det (A : 𝔼 →ₗ[ℝ] 𝔼)|
      set b := |LinearMap.det (B : 𝔼 →ₗ[ℝ] 𝔼)|
      set r := |LinearMap.det ((R k j : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼)|
      have hr : 0 < r := lt_of_le_of_ne (abs_nonneg _) (abs_det_ne_zero _).symm
      have ht0 : (0 : ℝ) < (t : ℝ) ^ n := by
        have : (0 : ℝ) < t := by
          have : (1 : ℝ) < t := by exact_mod_cast ht
          linarith
        positivity
      have hapos : 0 < a := lt_of_lt_of_le (by positivity) hlow
      have hbinv : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
      rw [hbinv]
      constructor
      · rw [← mul_inv]
        exact inv_anti₀ hapos hup
      · calc a⁻¹ ≤ (((t : ℝ) ^ n)⁻¹ * r)⁻¹ := inv_anti₀ (by positivity) hlow
          _ = (t : ℝ) ^ n * r⁻¹ := by rw [mul_inv, inv_inv]
  -- Claim #2: the pieces cover `E k` up to a null set
  have hcover : ∀ k, volume (E k \ ⋃ j, D k j) = 0 := by
    intro k
    have hG : volume (h '' E k \ ⋃ j, F k j) = 0 := by
      refine measure_mono_null (t := h '' Z k) ?_
        (volume_image_eq_zero_of_locallyLipschitz le_rfl hh.locallyLipschitz (hZ0 k))
      rintro y ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨x, ?_, rfl⟩
      by_contra hxZ
      obtain ⟨hxd, hgd, hcomp⟩ := hZP k x hx hxZ
      apply hy
      rw [← hFB k]
      refine ⟨hgd, ?_⟩
      have hab := abs_det_mul_eq_one hcomp
      have : |LinearMap.det (fderiv ℝ (g k) (h x) : 𝔼 →ₗ[ℝ] 𝔼)| ≠ 0 :=
        left_ne_zero_of_mul_eq_one hab
      rw [LinearMap.normDet_eq_abs_det]
      exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm this)
    refine measure_mono_null (t := g k '' (h '' E k \ ⋃ j, F k j) ∪ Z k) ?_
      (measure_union_null (volume_image_eq_zero_of_locallyLipschitz le_rfl
        (hL k).locallyLipschitz hG) (hZ0 k))
    rintro x ⟨hx, hxD⟩
    by_cases hxZ : x ∈ Z k
    · exact Or.inr hxZ
    · refine Or.inl ⟨h x, ⟨⟨x, hx, rfl⟩, fun hy => ?_⟩, hgE k x hx⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      exact hxD (Set.mem_iUnion.2 ⟨j, ⟨⟨hx, hj⟩, hxZ⟩⟩)
  -- index the family `(k, j)` by `ℕ` and make the pieces disjoint
  let Dn : ℕ → Set 𝔼 := fun p => D (Nat.unpair p).1 (Nat.unpair p).2
  have hDn : ∀ p, IsGoodSelfPiece h t (Dn p) (R (Nat.unpair p).1 (Nat.unpair p).2).symm :=
    fun p => hDgood _ _
  have hUnion : (⋃ p, Dn p) = ⋃ k, ⋃ j, D k j := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨_, _, hp⟩
    · rintro ⟨k, j, hx⟩
      exact ⟨Nat.pair k j, by simpa [Dn, Nat.unpair_pair] using hx⟩
  have hmeas : ∀ p, MeasurableSet (Dn p) := fun p => (hDn p).1
  refine ⟨fun p => disjointed Dn p, fun p => (R (Nat.unpair p).1 (Nat.unpair p).2).symm,
    fun p => MeasurableSet.disjointed hmeas p, fun i j hij => disjoint_disjointed _ hij, ?_,
    fun p => (hDn p).mono (disjointed_subset _ p) (MeasurableSet.disjointed hmeas p)⟩
  rw [iUnion_disjointed, hUnion]
  refine measure_mono_null (t := ⋃ k, (E k \ ⋃ j, D k j)) ?_ (measure_iUnion_null hcover)
  intro x ⟨hxB, hxD⟩
  rw [hEB] at hxB
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hxB
  exact Set.mem_iUnion.2 ⟨k, hk, fun hj => hxD (Set.mem_iUnion.2 ⟨k, hj⟩)⟩

/-- **Borel decomposition for a Lipschitz self-map** (Evans–Gariepy, Lemma 3.6, p. 132): if
`h : ℝ^n → ℝ^n` is Lipschitz, `t > 1` and `B := {x | Dh(x) exists, Jh(x) > 0}`, there are countably
many Borel sets `D k`, covering `B` up to an `ℒⁿ`-null set, with `h` injective on each `D k` and a
symmetric automorphism `S k` such that `(S k)⁻¹ ∘ h` on `D k` and `(h|D k)⁻¹ ∘ S k` on
`(S k)⁻¹(h(D k))` are `t`-Lipschitz and `t⁻ⁿ |det S k| ≤ Jh ≤ tⁿ |det S k|` on `D k`. Here
`Jh x = (fderiv ℝ h x).normDet`, which equals `|det Dh(x)|` for a self-map. The bound on `Jh` is
required at every point of `D k`, and so includes that `h` is differentiable there (the book's
proof gives it almost everywhere on `D k`, and a Borel null set is removed). The pieces are also
pairwise disjoint, as the book assumes at its first use. -/
theorem exists_borel_decomposition_lipschitz_self {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hh : LipschitzWith K h) {t : ℝ≥0} (ht : 1 < t) :
    ∃ (D : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (S : ℕ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ k, MeasurableSet (D k)) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      volume ({x | DifferentiableAt ℝ h x ∧
          0 < (fderiv ℝ h x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).normDet} \
        ⋃ k, D k) = 0 ∧
      (∀ k, Set.InjOn h (D k)) ∧
      (∀ k, LinearMap.IsSymmetric
        ((S k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) ∧
      (∀ k, LipschitzOnWith t ((S k).symm ∘ h) (D k)) ∧
      (∀ k, LipschitzOnWith t (Function.invFunOn h (D k) ∘ S k) (S k ⁻¹' (h '' D k))) ∧
      (∀ k, ∀ x ∈ D k, DifferentiableAt ℝ h x ∧
        ((t : ℝ) ^ n)⁻¹ * |LinearMap.det
            ((S k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
              EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| ≤
          (fderiv ℝ h x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).normDet ∧
        (fderiv ℝ h x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).normDet ≤
          (t : ℝ) ^ n * |LinearMap.det
            ((S k : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
              EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))|) := by
  obtain ⟨D, S, h1, h2, h3, h4⟩ := exists_goodSelfPieces hh ht
  exact ⟨D, S, h1, h2, h3, fun k => (h4 k).2.1, fun k => (h4 k).2.2.1,
    fun k => (h4 k).2.2.2.1, fun k => (h4 k).2.2.2.2.1, fun k => (h4 k).2.2.2.2.2⟩

end AnalysisBase.GeometricMeasure
