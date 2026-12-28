/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Holder.CkSpace

/-!
# Higher-order Hölder interpolation inequalities

Multiplicative, `ε`-form (Young), finite-grid log-convexity, and tame product interpolation
inequalities for `CkHolderSpace k α E F` (`AnalysisBase.Holder`) on arbitrary real normed spaces
`E` and `F`.

An *order* is a pair `(k, α)` with `k : ℕ`, `α : ℝ≥0`, and `α ≤ 1`, with real order value
`(k : ℝ) + α`. Every integer order `m ≥ 1` has two representatives, `(m, 0)` and `(m - 1, 1)`;
the main interpolation theorems cover all pairs with `α ≤ 1`. Using Mathlib's linear isometry
`iteratedFDeriv_succ_eq_comp_left`, first-order bounds on `fderiv ℝ (iteratedFDeriv ℝ k f)` pass
directly to `iteratedFDeriv ℝ (k + 1) f` on arbitrary real normed spaces without
`FiniteDimensional`, `CompleteSpace`, or multilinear polarization.

Sources: `GilTru`, §6.8, Lemmas 6.32 (p. 130) and 6.35 (p. 135);
`evansPartialDifferentialEquations2010`, §5.1 (pp. 254–255) and §5.10, Problem 2 (p. 306).
-/

open Filter Metric Set Topology

open scoped BoundedContinuousFunction ENNReal NNReal

namespace AnalysisBase.Holder

noncomputable section

section Helpers

private theorem holderWith_comp_lie {α C : ℝ≥0} {X Y Z : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Y ≃ₗᵢ[ℝ] Z) (g : X → Y) : HolderWith C α (e ∘ g) ↔ HolderWith C α g :=
  ⟨fun h x y => by simpa only [Function.comp_apply, e.isometry.edist_eq] using h x y,
   fun h x y => by simpa only [Function.comp_apply, e.isometry.edist_eq] using h x y⟩

private theorem opNorm_le_of_ball {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : E, ‖v‖ ≤ 1 → ‖L v‖ ≤ C) : ‖L‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound L hC fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hLu := h (‖v‖⁻¹ • v) (by simp [norm_smul, inv_mul_cancel₀ hnv.ne'])
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hnv] at hLu
    simpa [mul_comm] using hLu

private theorem holderWith_zero_of_bound {E G : Type*} [MetricSpace E]
    [NormedAddCommGroup G] {g : E → G} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ x : E, ‖g x‖ ≤ M) :
    HolderWith (Real.toNNReal (2 * M)) 0 g := by
  refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
  rw [NNReal.coe_zero, Real.rpow_zero, mul_one, Real.coe_toNNReal _ (by linarith), dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hg x, hg y])

private lemma nnholderNorm_zero_le_two_mul {E G : Type*} [MetricSpace E]
    [NormedAddCommGroup G] {g : E → G} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ x : E, ‖g x‖ ≤ M) :
    (nnHolderNorm 0 g : ℝ) ≤ 2 * M := by
  have hn := (holderWith_zero_of_bound hM hg).nnholderNorm_le
  rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)] at hn

private lemma holderWith_fderiv_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {C β : ℝ≥0}
    {f : E → F} (h : HolderWith C β (iteratedFDeriv ℝ (m + 1) f)) :
    HolderWith C β (fderiv ℝ (iteratedFDeriv ℝ m f)) :=
  (holderWith_comp_lie
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm
    (fderiv ℝ (iteratedFDeriv ℝ m f))).mp h

private lemma norm_iteratedFDeriv_le_bcf {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k m : ℕ} {α : ℝ≥0}
    (f : CkHolderSpace k α E F) (hm : m ≤ k) (x : E) :
    ‖iteratedFDeriv ℝ m (f : E → F) x‖ ≤ ‖f.iteratedFDerivBCF m hm‖ := by
  rw [← CkHolderSpace.iteratedFDerivBCF_apply f m hm]
  exact (f.iteratedFDerivBCF m hm).norm_coe_le_norm x

private lemma le_of_order_lt {j k : ℕ} {β α : ℝ≥0} (hα : α ≤ 1)
    (h : (j : ℝ) + β < (k : ℝ) + α) : j ≤ k ∧ (j = k → β ≤ α) := by
  refine ⟨?_, fun heq => by subst heq; exact le_of_lt (show (β : ℝ) < α by linarith)⟩
  have hα1 : (α : ℝ) ≤ 1 := hα; by_contra hlt
  have : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.lt_of_not_ge hlt
  linarith [β.coe_nonneg]

private theorem le_two_mul_rpow_of_forall_pos {A B p q u : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 ≤ u)
    (h : ∀ t : ℝ, 0 < t → u ≤ A * t ^ (-p) + B * t ^ q) :
    u ≤ 2 * A ^ (q / (p + q)) * B ^ (p / (p + q)) := by
  have hpq : 0 < p + q := add_pos hp hq
  by_cases hA0 : A = 0
  · suffices u = 0 by rw [this]; positivity
    by_contra hu0
    have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    by_cases hB0 : B = 0
    · have h1 := h 1 one_pos; simp [hA0, hB0] at h1; linarith
    · have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let t : ℝ := (u / (2 * B)) ^ (1 / q)
      have hqt : B * t ^ q = u / 2 := by
        rw [show t ^ q = u / (2 * B) by
          dsimp [t]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one]]
        field_simp [hBp.ne']
      have h1 := h t (Real.rpow_pos_of_pos (by positivity) _)
      rw [hA0, zero_mul, zero_add, hqt] at h1; linarith
  · by_cases hB0 : B = 0
    · suffices u = 0 by rw [this]; positivity
      by_contra hu0
      have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      let t : ℝ := (2 * A / u) ^ (1 / p)
      have hpt : A * t ^ (-p) = u / 2 := by
        rw [show t ^ (-p) = u / (2 * A) by
          dsimp [t]
          rw [← Real.rpow_mul (by positivity), mul_neg, one_div_mul_cancel hp.ne',
            Real.rpow_neg_one, inv_div]]
        field_simp [hAp.ne']
      have h1 := h t (Real.rpow_pos_of_pos (by positivity) _)
      rw [hB0, zero_mul, add_zero, hpt] at h1; linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      let t : ℝ := (A / B) ^ (1 / (p + q))
      have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hAp hBp) _
      have hsplit : ∀ {z : ℝ}, 0 < z → z = z ^ (q / (p + q)) * z ^ (p / (p + q)) := fun hz => by
        rw [← Real.rpow_add hz,
          show q / (p + q) + p / (p + q) = 1 by field_simp [hpq.ne']; ring, Real.rpow_one]
      have hterm1 : A * t ^ (-p) = A ^ (q / (p + q)) * B ^ (p / (p + q)) := by
        rw [show t ^ (-p) = B ^ (p / (p + q)) / A ^ (p / (p + q)) by
          dsimp [t]; rw [← Real.rpow_mul (div_pos hAp hBp).le,
            show 1 / (p + q) * -p = -(p / (p + q)) by ring,
            Real.rpow_neg (div_pos hAp hBp).le, Real.div_rpow hA hB, inv_div]]
        nth_rw 1 [hsplit hAp]; field_simp [(Real.rpow_pos_of_pos hAp _).ne']
      have hterm2 : B * t ^ q = A ^ (q / (p + q)) * B ^ (p / (p + q)) := by
        rw [show t ^ q = A ^ (q / (p + q)) / B ^ (q / (p + q)) by
          dsimp [t]; rw [← Real.rpow_mul (div_pos hAp hBp).le, one_div_mul_eq_div,
            Real.div_rpow hA hB]]
        nth_rw 1 [hsplit hBp]; field_simp [(Real.rpow_pos_of_pos hBp _).ne']
      linarith [h t ht]

end Helpers

/-! ### 0. Top seminorms, strict embeddings, and integer boundary equivalence -/

section TopSeminorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Top seminorm at order `(k, α)`: the supremum norm `⨆ x, ‖iteratedFDeriv ℝ k f x‖` when
`α = 0`, and `(nnHolderNorm α (iteratedFDeriv ℝ k f) : ℝ)` when `0 < α`. -/
def topSeminorm (k : ℕ) (α : ℝ≥0) (f : E → F) : ℝ :=
  if α = 0 then ⨆ x : E, ‖iteratedFDeriv ℝ k f x‖
  else (nnHolderNorm α (iteratedFDeriv ℝ k f) : ℝ)

@[simp] theorem topSeminorm_zero (k : ℕ) (f : E → F) :
    topSeminorm k 0 f = ⨆ x : E, ‖iteratedFDeriv ℝ k f x‖ := by simp [topSeminorm]

theorem topSeminorm_of_pos (k : ℕ) {α : ℝ≥0} (hα : 0 < α) (f : E → F) :
    topSeminorm k α f = (nnHolderNorm α (iteratedFDeriv ℝ k f) : ℝ) := by simp [topSeminorm, hα.ne']

theorem topSeminorm_nonneg (k : ℕ) (α : ℝ≥0) (f : E → F) : 0 ≤ topSeminorm k α f := by
  by_cases hα : α = 0
  · subst hα; rw [topSeminorm_zero]; exact Real.iSup_nonneg fun _ => norm_nonneg _
  · rw [topSeminorm_of_pos k (pos_iff_ne_zero.mpr hα)]; exact NNReal.zero_le_coe

theorem topSeminorm_zero_eq_norm_iteratedFDerivBCF {k : ℕ} {α : ℝ≥0}
    (f : CkHolderSpace k α E F) {m : ℕ} (hm : m ≤ k) :
    topSeminorm m 0 f = ‖f.iteratedFDerivBCF m hm‖ := by
  rw [topSeminorm_zero, (f.iteratedFDerivBCF m hm).norm_eq_iSup_norm]
  exact iSup_congr fun x => congrArg norm (CkHolderSpace.iteratedFDerivBCF_apply f m hm x).symm

theorem topSeminorm_le_norm {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) :
    topSeminorm k α f ≤ ‖f‖ := by
  by_cases hα : α = 0
  · subst hα; rw [topSeminorm_zero_eq_norm_iteratedFDerivBCF f le_rfl]
    exact f.norm_iteratedFDerivBCF_le le_rfl
  · rw [topSeminorm_of_pos k (pos_iff_ne_zero.mpr hα)]; exact f.nnHolderNorm_iteratedFDeriv_le

private theorem holderWith_one_iteratedFDeriv_of_bound {k : ℕ} {f : E → F}
    (hf : ContDiff ℝ (k + 1) f) {M : ℝ} (hM : ∀ x : E, ‖iteratedFDeriv ℝ (k + 1) f x‖ ≤ M) :
    HolderWith (Real.toNNReal M) 1 (iteratedFDeriv ℝ k f) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hdiff := hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
  simp only [NNReal.coe_one, Real.rpow_one, Real.coe_toNNReal _ hM0, dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z)
    (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hM z) (mem_univ y) (mem_univ x)

/-- For `f : CkHolderSpace k α E F` and `m < k`, `[D^m f]_1 = sup‖D^{m+1} f‖`. -/
theorem topSeminorm_one_eq_succ_zero {k m : ℕ} {α : ℝ≥0}
    (f : CkHolderSpace k α E F) (hm : m < k) :
    topSeminorm m 1 f = topSeminorm (m + 1) 0 f := by
  rw [topSeminorm_of_pos m one_pos, topSeminorm_zero_eq_norm_iteratedFDerivBCF f hm]
  have hfcd : ContDiff ℝ (m + 1) (f : E → F) := f.memCkHolder.contDiff.of_le (by exact_mod_cast hm)
  have hhol := holderWith_one_iteratedFDeriv_of_bound hfcd (norm_iteratedFDeriv_le_bcf f hm)
  have hle : (nnHolderNorm 1 (iteratedFDeriv ℝ m f) : ℝ) ≤ ‖f.iteratedFDerivBCF (m + 1) hm‖ := by
    have hn := hhol.nnholderNorm_le
    rwa [← NNReal.coe_le_coe, Real.coe_toNNReal _ (norm_nonneg _)] at hn
  have hge : ‖f.iteratedFDerivBCF (m + 1) hm‖ ≤ (nnHolderNorm 1 (iteratedFDeriv ℝ m f) : ℝ) := by
    rw [(f.iteratedFDerivBCF (m + 1) hm).norm_eq_iSup_norm]
    simp_rw [CkHolderSpace.iteratedFDerivBCF_apply]
    refine ciSup_le fun x => ?_
    rw [← norm_fderiv_iteratedFDeriv]
    refine opNorm_le_of_ball _ NNReal.zero_le_coe fun v hv => ?_
    have hd : HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ m f (x + t • v))
        (fderiv ℝ (iteratedFDeriv ℝ m f) x v) 0 := by
      have h1 := (hfcd.differentiable_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self m) (x + (0 : ℝ) • v)).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      simpa [Function.comp_def] using h1.comp_hasDerivAt 0 h2
    refine le_of_tendsto hd.tendsto_slope_zero_right.norm ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, zero_smul, add_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      ← dist_eq_norm]
    have hdist := hhol.memHolder.holderWith.dist_le (x + t • v) x
    have hxy : dist (x + t • v) x = t * ‖v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    rw [NNReal.coe_one, Real.rpow_one, hxy] at hdist
    calc t⁻¹ * dist (iteratedFDeriv ℝ m f (x + t • v)) (iteratedFDeriv ℝ m f x) ≤
          t⁻¹ * ((nnHolderNorm 1 (iteratedFDeriv ℝ m f) : ℝ) * (t * ‖v‖)) := by gcongr
      _ = (nnHolderNorm 1 (iteratedFDeriv ℝ m f) : ℝ) * ‖v‖ := by
        rw [mul_left_comm, inv_mul_cancel_left₀ ht.ne']
      _ ≤ (nnHolderNorm 1 (iteratedFDeriv ℝ m f) : ℝ) * 1 := by gcongr
      _ = _ := mul_one _
  exact le_antisymm hle hge

end TopSeminorm

namespace CkHolderSpace

section EmbedOfLt

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous inclusion `CkHolderSpace k α E F →L[ℝ] CkHolderSpace j β E F` whenever
`(j : ℝ) + β < (k : ℝ) + α` with `β ≤ 1` and `α ≤ 1` (covering `β = 0` and `0 < β`). -/
def embedOfLt {j k : ℕ} {β α : ℝ≥0} (hβ : β ≤ 1) (hα : α ≤ 1)
    (h : (j : ℝ) + β < (k : ℝ) + α) : CkHolderSpace k α E F →L[ℝ] CkHolderSpace j β E F :=
  have hord := le_of_order_lt hα h
  embedOfLe hord.1 hβ hord.2

@[simp] theorem embedOfLt_apply {j k : ℕ} {β α : ℝ≥0} (hβ : β ≤ 1) (hα : α ≤ 1)
    (h : (j : ℝ) + β < (k : ℝ) + α) (f : CkHolderSpace k α E F) (x : E) :
    embedOfLt hβ hα h f x = f x := rfl

/-- Operator norm bound `‖embedOfLt hβ hα h f‖ ≤ 3 * ‖f‖`. -/
theorem norm_embedOfLt_le {j k : ℕ} {β α : ℝ≥0} (hβ : β ≤ 1) (hα : α ≤ 1)
    (h : (j : ℝ) + β < (k : ℝ) + α) (f : CkHolderSpace k α E F) :
    ‖embedOfLt hβ hα h f‖ ≤ 3 * ‖f‖ :=
  norm_embedOfLe_le (le_of_order_lt hα h).1 hβ (le_of_order_lt hα h).2 f

private lemma norm_iteratedFDerivBCF_congr {k₁ k₂ m n : ℕ} {α₁ α₂ : ℝ≥0}
    (g : CkHolderSpace k₁ α₁ E F) (f : CkHolderSpace k₂ α₂ E F) (hfg : (g : E → F) = f)
    (hmn : m = n) (hm : m ≤ k₁) (hn : n ≤ k₂) :
    ‖g.iteratedFDerivBCF m hm‖ = ‖f.iteratedFDerivBCF n hn‖ := by
  rw [← topSeminorm_zero_eq_norm_iteratedFDerivBCF g hm,
    ← topSeminorm_zero_eq_norm_iteratedFDerivBCF f hn, hfg, hmn]

private theorem norm_embedOfLe_le_three_mul_of_eq {j₀ j₁ k : ℕ} {β₀ β₁ α : ℝ≥0}
    (hβ₀ : β₀ ≤ 1) (hβ₁ : β₁ ≤ 1) (hj₀ : j₀ ≤ k) (h0 : j₀ = k → β₀ ≤ α)
    (hj₁ : j₁ ≤ k) (h1 : j₁ = k → β₁ ≤ α)
    (heq : (j₀ : ℝ) + β₀ = (j₁ : ℝ) + β₁) (f : CkHolderSpace k α E F) :
    ‖embedOfLe hj₀ hβ₀ h0 f‖ ≤ 3 * ‖embedOfLe hj₁ hβ₁ h1 f‖ := by
  let g₀ := embedOfLe hj₀ hβ₀ h0 f; let g₁ := embedOfLe hj₁ hβ₁ h1 f
  change ‖g₀‖ ≤ 3 * ‖g₁‖
  by_cases hjk : j₀ = j₁
  · subst hjk; have hbeq : β₀ = β₁ := NNReal.coe_inj.mp (by linarith); subst hbeq
    rw [show g₀ = g₁ from ext fun _ => rfl]; linarith [norm_nonneg g₁]
  · rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have h01 : (j₀ : ℝ) + 1 ≤ j₁ := by exact_mod_cast hlt
      have hb01 : (β₀ : ℝ) ≤ 1 := hβ₀; have hb10 : (0 : ℝ) ≤ β₁ := β₁.coe_nonneg
      have hb₀ : β₀ = 1 := NNReal.coe_inj.mp (by push_cast; linarith)
      have hb₁ : β₁ = 0 := NNReal.coe_inj.mp (by push_cast; linarith)
      have hj1_eq : j₁ = j₀ + 1 := by exact_mod_cast show (j₁ : ℝ) = j₀ + 1 by linarith
      subst hb₀ hb₁ hj1_eq; rw [norm_def g₀]
      have hsum_le : ∑ m : Fin (j₀ + 1), ‖g₀.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ ≤
          ‖g₁‖ := by
        rw [show (∑ m : Fin (j₀ + 1), ‖g₀.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖) =
            ∑ m ∈ Finset.univ.map (Fin.castLEEmb (Nat.le_succ (j₀ + 1))),
              ‖g₁.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ by
          rw [Finset.sum_map]; exact Finset.sum_congr rfl fun m _ =>
            norm_iteratedFDerivBCF_congr g₀ g₁ rfl rfl _ _]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          norm_nonneg _).trans
            (by rw [norm_def g₁]; exact le_add_of_nonneg_right NNReal.zero_le_coe)
      have hhol : (nnHolderNorm 1 (iteratedFDeriv ℝ j₀ (g₀ : E → F)) : ℝ) ≤ ‖g₁‖ := by
        have htop := topSeminorm_one_eq_succ_zero f (lt_of_lt_of_le (Nat.lt_succ_self j₀) hj₁)
        rw [topSeminorm_of_pos j₀ one_pos, topSeminorm_zero_eq_norm_iteratedFDerivBCF f hj₁]
          at htop
        change (nnHolderNorm 1 (iteratedFDeriv ℝ j₀ (f : E → F)) : ℝ) ≤ ‖g₁‖
        rw [htop, norm_iteratedFDerivBCF_congr f g₁ rfl rfl hj₁ le_rfl]
        exact g₁.norm_iteratedFDerivBCF_le le_rfl
      linarith [norm_nonneg g₁]
    · have h10 : (j₁ : ℝ) + 1 ≤ j₀ := by exact_mod_cast hgt
      have hb11 : (β₁ : ℝ) ≤ 1 := hβ₁; have hb00 : (0 : ℝ) ≤ β₀ := β₀.coe_nonneg
      have hb₁ : β₁ = 1 := NNReal.coe_inj.mp (by push_cast; linarith)
      have hb₀ : β₀ = 0 := NNReal.coe_inj.mp (by push_cast; linarith)
      have hj0_eq : j₀ = j₁ + 1 := by exact_mod_cast show (j₀ : ℝ) = j₁ + 1 by linarith
      subst hb₁ hb₀ hj0_eq; rw [norm_def g₀, Fin.sum_univ_castSucc]
      have hlast_eq : ‖g₀.iteratedFDerivBCF (j₁ + 1) le_rfl‖ =
          (nnHolderNorm 1 (iteratedFDeriv ℝ j₁ (g₁ : E → F)) : ℝ) := by
        have htop := topSeminorm_one_eq_succ_zero f (lt_of_lt_of_le (Nat.lt_succ_self j₁) hj₀)
        rw [topSeminorm_of_pos j₁ one_pos,
          topSeminorm_zero_eq_norm_iteratedFDerivBCF f hj₀] at htop
        rw [norm_iteratedFDerivBCF_congr g₀ f rfl rfl le_rfl hj₀, ← htop]; rfl
      have hlast : ‖g₀.iteratedFDerivBCF (j₁ + 1) le_rfl‖ ≤ ‖g₁‖ :=
        hlast_eq.le.trans g₁.nnHolderNorm_iteratedFDeriv_le
      have htop0 : (nnHolderNorm 0 (iteratedFDeriv ℝ (j₁ + 1) (g₀ : E → F)) : ℝ) ≤
          2 * ‖g₀.iteratedFDerivBCF (j₁ + 1) le_rfl‖ :=
        nnholderNorm_zero_le_two_mul (norm_nonneg _) (norm_iteratedFDeriv_le_bcf g₀ le_rfl)
      have hfin_eq : ∀ h, ‖g₀.iteratedFDerivBCF (Fin.last (j₁ + 1)).1 h‖ =
          ‖g₀.iteratedFDerivBCF (j₁ + 1) le_rfl‖ :=
        fun h => norm_iteratedFDerivBCF_congr g₀ g₀ rfl (Fin.val_last _) h le_rfl
      rw [hfin_eq, Finset.sum_congr rfl fun m _ =>
          norm_iteratedFDerivBCF_congr g₀ g₁ rfl rfl _ (Nat.lt_succ_iff.mp m.2),
        hlast_eq, ← norm_def g₁]
      linarith [hlast, htop0]

end EmbedOfLt

end CkHolderSpace

/-! ### 1. Elementary seminorm inequalities -/

section Elementary

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Result 1(a) (unbundled):** `[D^k f]_β ≤ 2^{1-β} M₀^{1-β} M₁^β` for `0 ≤ β ≤ 1`. -/
theorem nnHolderNorm_iteratedFDeriv_le_rpow {k : ℕ} {β : ℝ≥0} (hβ : β ≤ 1)
    {f : E → F} (hf : ContDiff ℝ (k + 1) f) {M₀ M₁ : ℝ}
    (hM₀ : ∀ x : E, ‖iteratedFDeriv ℝ k f x‖ ≤ M₀)
    (hM₁ : ∀ x : E, ‖iteratedFDeriv ℝ (k + 1) f x‖ ≤ M₁) :
    (nnHolderNorm β (iteratedFDeriv ℝ k f) : ℝ) ≤
      2 ^ (1 - (β : ℝ)) * M₀ ^ (1 - (β : ℝ)) * M₁ ^ (β : ℝ) := by
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hM1 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  let C : ℝ := 2 ^ (1 - (β : ℝ)) * M₀ ^ (1 - (β : ℝ)) * M₁ ^ (β : ℝ)
  have hC0 : 0 ≤ C := by positivity
  have hdiff := hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hhol : HolderWith (Real.toNNReal C) β (iteratedFDeriv ℝ k f) := by
    refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
    rw [Real.coe_toNNReal C hC0]
    let d := dist (iteratedFDeriv ℝ k f x) (iteratedFDeriv ℝ k f y)
    by_cases hd0 : d = 0
    · change d ≤ C * dist x y ^ (β : ℝ); rw [hd0]; positivity
    · have hdp : 0 < d := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      have hd1 : d ≤ 2 * M₀ := by
        dsimp [d]; rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith [hM₀ x, hM₀ y])
      have hd2 : d ≤ M₁ * dist x y := by
        dsimp [d]; rw [dist_eq_norm, dist_eq_norm]
        exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z)
          (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hM₁ z) (mem_univ y) (mem_univ x)
      have h1β : (0 : ℝ) ≤ 1 - β := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hβ)
      calc d = d ^ (1 - (β : ℝ)) * d ^ (β : ℝ) := by
            rw [← Real.rpow_add hdp, sub_add_cancel, Real.rpow_one]
        _ ≤ (2 * M₀) ^ (1 - (β : ℝ)) * (M₁ * dist x y) ^ (β : ℝ) := by gcongr
        _ = C * dist x y ^ (β : ℝ) := by
            rw [Real.mul_rpow two_pos.le hM0, Real.mul_rpow hM1 dist_nonneg]; dsimp [C]; ring
  have hn := hhol.nnholderNorm_le
  rwa [← NNReal.coe_le_coe, Real.coe_toNNReal C hC0] at hn

/-- **Result 1(a) (bundled):** for `f : CkHolderSpace k α E F` and `m < k`, `β ≤ 1`,
`[D^m f]_β ≤ 2^{1-β} ‖D^m f‖_∞^{1-β} ‖D^{m+1} f‖_∞^β`. -/
theorem topSeminorm_le_adjacent_sup {k m : ℕ} {α β : ℝ≥0} (hβ : β ≤ 1)
    (f : CkHolderSpace k α E F) (hm : m < k) :
    (nnHolderNorm β (iteratedFDeriv ℝ m f) : ℝ) ≤
      2 ^ (1 - (β : ℝ)) * ‖f.iteratedFDerivBCF m hm.le‖ ^ (1 - (β : ℝ)) *
        ‖f.iteratedFDerivBCF (m + 1) hm‖ ^ (β : ℝ) :=
  nnHolderNorm_iteratedFDeriv_le_rpow hβ (f.memCkHolder.contDiff.of_le (by exact_mod_cast hm))
    (fun x => norm_iteratedFDeriv_le_bcf f hm.le x)
    (fun x => norm_iteratedFDeriv_le_bcf f hm x)

/-- **Result 1(b), parametric step:** `‖fderiv ℝ g x‖ ≤ A * t ^ (α - 1) + H * t ^ β`. -/
theorem norm_fderiv_le_add_of_holderWith {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → G} (hg : Differentiable ℝ g) {A H α β : ℝ≥0}
    (hA : HolderWith A α g) (hH : HolderWith H β (fderiv ℝ g)) {t : ℝ} (ht : 0 < t) (x : E) :
    ‖fderiv ℝ g x‖ ≤ (A : ℝ) * t ^ ((α : ℝ) - 1) + (H : ℝ) * t ^ (β : ℝ) := by
  refine opNorm_le_of_ball _ (by positivity) fun v hv => ?_
  let y := x + t • v
  have hxy : ‖y - x‖ ≤ t := by
    dsimp [y]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_right ht.le hv
  have hbound : ∀ z ∈ Metric.closedBall x t,
      ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ (H : ℝ) * t ^ (β : ℝ) := fun z hz => by
    rw [← dist_eq_norm]; exact hH.dist_le_of_le (Metric.mem_closedBall.mp hz)
  have hmvt := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le' (fun z _ => hg z) hbound
    (Metric.mem_closedBall_self ht.le) (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hxy)
  have hrem : ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ (H : ℝ) * t ^ (β : ℝ) * t :=
    hmvt.trans (mul_le_mul_of_nonneg_left hxy (by positivity))
  have hg_diff : ‖g y - g x‖ ≤ (A : ℝ) * t ^ (α : ℝ) := by
    rw [← dist_eq_norm]; exact hA.dist_le_of_le (by rw [dist_eq_norm]; exact hxy)
  have htri : ‖fderiv ℝ g x (t • v)‖ ≤ (A : ℝ) * t ^ (α : ℝ) + (H : ℝ) * t ^ (β : ℝ) * t := by
    have hsplit : fderiv ℝ g x (t • v) =
        (g y - g x) - (g y - g x - fderiv ℝ g x (y - x)) := by
      dsimp [y]; rw [add_sub_cancel_left]; abel
    rw [hsplit]; exact (norm_sub_le _ _).trans (add_le_add hg_diff hrem)
  rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le] at htri
  have hdiv : ‖fderiv ℝ g x v‖ ≤
      ((A : ℝ) * t ^ (α : ℝ) + (H : ℝ) * t ^ (β : ℝ) * t) / t :=
    (le_div_iff₀ ht).mpr (by simpa [mul_comm] using htri)
  exact hdiv.trans_eq <| by
    rw [add_div, mul_div_cancel_right₀ _ ht.ne', mul_div_assoc, Real.rpow_sub ht, Real.rpow_one]

/-- **Result 1(b), multiplicative first-order form (`0 ≤ α < 1`, `0 < β`):** -/
theorem norm_fderiv_le_rpow_of_holderWith {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → G} (hg : Differentiable ℝ g) {A H α β : ℝ≥0} (hα : α < 1) (hβ : 0 < β)
    (hA : HolderWith A α g) (hH : HolderWith H β (fderiv ℝ g)) (x : E) :
    ‖fderiv ℝ g x‖ ≤
      2 * (A : ℝ) ^ ((β : ℝ) / (1 - (α : ℝ) + β)) *
        (H : ℝ) ^ ((1 - (α : ℝ)) / (1 - (α : ℝ) + β)) := by
  have hfor : ∀ t : ℝ, 0 < t →
      ‖fderiv ℝ g x‖ ≤ (A : ℝ) * t ^ (-(1 - (α : ℝ))) + (H : ℝ) * t ^ (β : ℝ) := fun t ht => by
    simpa [neg_sub] using norm_fderiv_le_add_of_holderWith hg hA hH ht x
  simpa [add_comm] using le_two_mul_rpow_of_forall_pos NNReal.zero_le_coe NNReal.zero_le_coe
    (sub_pos.mpr (NNReal.coe_lt_coe.mpr hα)) hβ (norm_nonneg _) hfor

/-- **Result 1(b), bounded additive step:** generalizes `PDEBase.Parabolic.interp_fderiv_le`. -/
theorem norm_fderiv_le_add_of_bound_holderWith {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → G} (hg : Differentiable ℝ g) {M : ℝ} (hM : ∀ y : E, ‖g y‖ ≤ M) {H β : ℝ≥0}
    (hH : HolderWith H β (fderiv ℝ g)) {t : ℝ} (ht : 0 < t) (x : E) :
    ‖fderiv ℝ g x‖ ≤ 2 * M / t + (H : ℝ) * t ^ (β : ℝ) := by
  have h1 := norm_fderiv_le_add_of_holderWith hg
    (holderWith_zero_of_bound ((norm_nonneg _).trans (hM 0)) hM) hH ht x
  rwa [Real.coe_toNNReal _ (by linarith [(norm_nonneg _).trans (hM 0)]), NNReal.coe_zero,
    zero_sub, Real.rpow_neg_one, ← div_eq_mul_inv] at h1

/-- **Result 1(b), higher-order Hölder case (`0 < β`):** `topSeminorm (m + 1) 0 f ≤`
`2 * (2 * topSeminorm m 0 f) ^ (β / (1 + β)) * topSeminorm (m + 1) β f ^ (1 / (1 + β))`. -/
theorem topSeminorm_succ_zero_le_holder {m : ℕ} {β : ℝ≥0} (hβ : 0 < β)
    (f : CkHolderSpace (m + 1) β E F) :
    topSeminorm (m + 1) 0 f ≤
      2 * (2 * topSeminorm m 0 f) ^ ((β : ℝ) / (1 + (β : ℝ))) *
        topSeminorm (m + 1) β f ^ (1 / (1 + (β : ℝ))) := by
  rw [topSeminorm_zero_eq_norm_iteratedFDerivBCF f le_rfl,
    topSeminorm_zero_eq_norm_iteratedFDerivBCF f (Nat.le_succ m),
    topSeminorm_of_pos (m + 1) hβ, (f.iteratedFDerivBCF (m + 1) le_rfl).norm_eq_iSup_norm]
  simp_rw [CkHolderSpace.iteratedFDerivBCF_apply]
  refine ciSup_le fun x => ?_
  rw [← norm_fderiv_iteratedFDeriv]
  let g := iteratedFDeriv ℝ m (f : E → F)
  have hA := holderWith_zero_of_bound (norm_nonneg _) (norm_iteratedFDeriv_le_bcf f (Nat.le_succ m))
  have hH : HolderWith (nnHolderNorm β (iteratedFDeriv ℝ (m + 1) (f : E → F))) β (fderiv ℝ g) :=
    holderWith_fderiv_iteratedFDeriv f.memCkHolder.holder.holderWith
  have hres := norm_fderiv_le_rpow_of_holderWith
    (f.memCkHolder.contDiff.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m))
    zero_lt_one hβ hA hH x
  rwa [NNReal.coe_zero, sub_zero, Real.coe_toNNReal _ (by positivity)] at hres

/-- **Result 1(b), integer case:** for `f : CkHolderSpace k α E F` and `m + 2 ≤ k`,
`topSeminorm (m + 1) 0 f ≤ 2 * √2 * topSeminorm m 0 f ^ (1 / 2) *`
`topSeminorm (m + 2) 0 f ^ (1 / 2)`. -/
theorem topSeminorm_succ_zero_le_sup {k m : ℕ} {α : ℝ≥0}
    (f : CkHolderSpace k α E F) (hm : m + 2 ≤ k) :
    topSeminorm (m + 1) 0 f ≤
      2 * Real.sqrt 2 * topSeminorm m 0 f ^ (1 / 2 : ℝ) *
        topSeminorm (m + 2) 0 f ^ (1 / 2 : ℝ) := by
  let f₁ : CkHolderSpace (m + 1) 1 E F :=
    CkHolderSpace.embedOfLe (Nat.le_of_succ_le hm) le_rfl (fun _ => by omega) f
  have hmain := topSeminorm_succ_zero_le_holder one_pos f₁
  rw [NNReal.coe_one] at hmain; norm_num only at hmain
  have htop2 : topSeminorm (m + 1) 1 f₁ = topSeminorm (m + 2) 0 f :=
    topSeminorm_one_eq_succ_zero f (by omega : m + 1 < k)
  have hmul : (2 * topSeminorm m 0 f₁) ^ (1 / 2 : ℝ) =
      2 ^ (1 / 2 : ℝ) * topSeminorm m 0 f₁ ^ (1 / 2 : ℝ) :=
    Real.mul_rpow two_pos.le (topSeminorm_nonneg m 0 f₁)
  rw [htop2, hmul] at hmain
  rw [show topSeminorm (m + 1) 0 f = topSeminorm (m + 1) 0 f₁ from rfl,
    show topSeminorm m 0 f = topSeminorm m 0 f₁ from rfl, Real.sqrt_eq_rpow]
  linarith

end Elementary

/-! ### 2. Multiplicative interpolation inequalities -/

section GridAndInterpolation

private lemma discrete_max_principle {n : ℕ} (u : Fin (n + 1) → ℝ)
    (hu0 : u 0 ≤ 1) (huL : u (Fin.last n) ≤ 1)
    (hconv : ∀ (i : Fin (n + 1)) (hi0 : 0 < i.1) (hiL : i.1 < n),
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        u i ≤ (1 - θ) * u ⟨i.1 - 1, by omega⟩ + θ * u ⟨i.1 + 1, by omega⟩) :
    ∀ i : Fin (n + 1), u i ≤ 1 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  have hM_le : ∀ i : Fin (n + 1), u i ≤ M := fun i => Finset.le_sup' u (Finset.mem_univ i)
  suffices hM : M ≤ 1 from fun i => (hM_le i).trans hM
  by_contra hMgt; push Not at hMgt
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i => u i = M
  have hS_ne : S.Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩
  let j : Fin (n + 1) := S.min' hS_ne
  have huj : u j = M := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hj0 : 0 < j.1 := by
    by_contra hjz; rw [show j = 0 from Fin.ext (Nat.eq_zero_of_not_pos hjz)] at huj; linarith
  have hjL : j.1 < n := by
    by_contra hjn
    rw [show j = Fin.last n from Fin.ext (by simp only [Fin.val_last]; omega)] at huj; linarith
  let jp : Fin (n + 1) := ⟨j.1 - 1, by omega⟩
  have hujp_lt : u jp < M := lt_of_le_of_ne (hM_le jp) fun heq =>
    (Finset.min'_le S jp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)).not_gt
      (Fin.mk_lt_mk.mpr (Nat.sub_lt hj0 one_pos))
  obtain ⟨θ, hθ0, hθ1, hstep⟩ := hconv j hj0 hjL
  have hstrict : (1 - θ) * u jp < (1 - θ) * M := mul_lt_mul_of_pos_left hujp_lt (sub_pos.mpr hθ1)
  have hweak : θ * u ⟨j.1 + 1, by omega⟩ ≤ θ * M := mul_le_mul_of_nonneg_left (hM_le _) hθ0.le
  linarith [hstep, huj]

private def gridSlopeTerm {n : ℕ} (x : Fin (n + 1) → ℝ) (c : ℝ) (j : Fin (n + 1)) : ℝ :=
  if h : 0 < j.1 ∧ j.1 < n then
    Real.log c / ((x j - x ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) *
      (x ⟨j.1 + 1, Nat.succ_lt_succ h.2⟩ - x j))
  else 0

private lemma gridSlopeTerm_nonneg {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    {c : ℝ} (hc : 1 ≤ c) (j : Fin (n + 1)) : 0 ≤ gridSlopeTerm x c j := by
  dsimp [gridSlopeTerm]; split_ifs with hj
  · have hdx : 0 < (x j - x ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) *
        (x ⟨j.1 + 1, Nat.succ_lt_succ hj.2⟩ - x j) :=
      mul_pos (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (Nat.sub_lt hj.1 one_pos))))
        (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))))
    exact div_nonneg (Real.log_nonneg hc) hdx.le
  · exact le_rfl

private def gridBarrier {n : ℕ} (x : Fin (n + 1) → ℝ) (c : ℝ) (i : Fin (n + 1)) : ℝ :=
  Real.exp ((∑ j : Fin (n + 1), gridSlopeTerm x c j) * (x i - x 0) * (x (Fin.last n) - x i))

private lemma one_le_gridBarrier {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    {c : ℝ} (hc : 1 ≤ c) (i : Fin (n + 1)) : 1 ≤ gridBarrier x c i := by
  dsimp [gridBarrier]; rw [Real.one_le_exp_iff]
  exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => gridSlopeTerm_nonneg x hx hc j)
    (sub_nonneg.mpr (hx.monotone (Fin.zero_le i))))
    (sub_nonneg.mpr (hx.monotone (Fin.le_last i)))

private lemma gridBarrier_step {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    {c : ℝ} (hc : 1 ≤ c) (i : Fin (n + 1)) (hi0 : 0 < i.1) (hiL : i.1 < n) :
    let jp : Fin (n + 1) := ⟨i.1 - 1, by omega⟩
    let jn : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
    let θ : ℝ := (x i - x jp) / (x jn - x jp)
    c * gridBarrier x c jp ^ (1 - θ) * gridBarrier x c jn ^ θ ≤ gridBarrier x c i := by
  intro jp jn θ
  let A : ℝ := ∑ j : Fin (n + 1), gridSlopeTerm x c j
  have hfi : gridSlopeTerm x c i ≤ A :=
    Finset.single_le_sum (fun j _ => gridSlopeTerm_nonneg x hx hc j) (Finset.mem_univ i)
  have hdx1 : 0 < x i - x jp := sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (Nat.sub_lt hi0 one_pos)))
  have hdx2 : 0 < x jn - x i := sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))
  have hlog : Real.log c ≤ A * ((x i - x jp) * (x jn - x i)) :=
    (div_le_iff₀ (mul_pos hdx1 hdx2)).mp (by simpa [gridSlopeTerm, hi0, hiL, jp, jn] using hfi)
  let p : Fin (n + 1) → ℝ := fun k => A * (x k - x 0) * (x (Fin.last n) - x k)
  have hid : (x i - x 0) * (x (Fin.last n) - x i) -
      ((1 - θ) * ((x jp - x 0) * (x (Fin.last n) - x jp)) +
        θ * ((x jn - x 0) * (x (Fin.last n) - x jn))) = (x i - x jp) * (x jn - x i) := by
    dsimp [θ]; have hne : x jn - x jp ≠ 0 := by linarith
    field_simp; ring
  have hexp_le : Real.log c + ((1 - θ) * p jp + θ * p jn) ≤ p i := by
    have hdiff : p i - ((1 - θ) * p jp + θ * p jn) = A * ((x i - x jp) * (x jn - x i)) := by
      dsimp [p]; rw [← hid]; ring
    linarith
  change c * Real.exp (p jp) ^ (1 - θ) * Real.exp (p jn) ^ θ ≤ Real.exp (p i)
  rw [← Real.exp_mul (p jp) (1 - θ), ← Real.exp_mul (p jn) θ, mul_comm (p jp) (1 - θ),
    mul_comm (p jn) θ, ← Real.exp_log (lt_of_lt_of_le zero_lt_one hc), mul_assoc,
    ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr hexp_le

private lemma logConvex_of_adjacent_triple {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (y : Fin (n + 1) → ℝ) (hy : ∀ i, 0 ≤ y i)
    {c : ℝ} (hc : 1 ≤ c)
    (hstep : ∀ (i : Fin (n + 1)) (hi0 : 0 < i.1) (hiL : i.1 < n),
      let jp : Fin (n + 1) := ⟨i.1 - 1, by omega⟩
      let jn : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
      let θ : ℝ := (x i - x jp) / (x jn - x jp)
      y i ≤ c * y jp ^ (1 - θ) * y jn ^ θ) :
    ∀ i : Fin (n + 1),
      let l : ℝ := (x i - x 0) / (x (Fin.last n) - x 0)
      y i ≤ gridBarrier x c i * y 0 ^ (1 - l) * y (Fin.last n) ^ l := by
  have hx0L : 0 < x (Fin.last n) - x 0 :=
    sub_pos.mpr (hx (Fin.lt_def.mpr (by simp; omega)))
  let w := gridBarrier x c
  let lam : Fin (n + 1) → ℝ := fun i => (x i - x 0) / (x (Fin.last n) - x 0)
  have hwrhs : ∀ (i : Fin (n + 1)) (l : ℝ), 0 ≤ w i * y 0 ^ (1 - l) * y (Fin.last n) ^ l :=
    fun i l => mul_nonneg (mul_nonneg (le_trans zero_le_one (one_le_gridBarrier x hx hc i))
      (Real.rpow_nonneg (hy 0) _)) (Real.rpow_nonneg (hy (Fin.last n)) l)
  by_cases hy0 : y 0 = 0
  · have hy_mid : ∀ (k : ℕ) (hk : k < n), y ⟨k, Nat.lt_succ_of_lt hk⟩ = 0 := fun k hk => by
      induction k with
      | zero => exact hy0
      | succ k ih =>
        have hst := hstep ⟨k + 1, by omega⟩ (Nat.succ_pos k) hk; dsimp only at hst
        have h1θ : 0 < 1 - (x ⟨k + 1, by omega⟩ - x ⟨k + 1 - 1, by omega⟩) /
            (x ⟨k + 1 + 1, by omega⟩ - x ⟨k + 1 - 1, by omega⟩) :=
          sub_pos.mpr ((div_lt_one (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega))))).mpr
            (sub_lt_sub_right (hx (Fin.mk_lt_mk.mpr (by omega))) _))
        have hprev : y ⟨k + 1 - 1, by omega⟩ = 0 :=
          (congrArg y (Fin.ext (by simp))).trans (ih (Nat.lt_of_succ_lt hk))
        rw [hprev, Real.zero_rpow h1θ.ne', mul_zero, zero_mul] at hst
        exact le_antisymm hst (hy _)
    intro i l
    by_cases hiL : i.1 < n
    · rw [hy_mid i.1 hiL]; exact hwrhs i l
    · have hil : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      have hl1 : l = 1 := by dsimp [l]; rw [hil, div_self hx0L.ne']
      rw [hil, hl1, sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
      exact le_mul_of_one_le_left (hy _) (one_le_gridBarrier x hx hc _)
  · by_cases hyL : y (Fin.last n) = 0
    · have hy_back : ∀ (k : ℕ) (hk : k < n),
          y ⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ = 0 := fun k hk => by
        induction k with
        | zero => exact (congrArg y (Fin.ext (Nat.sub_zero n))).trans hyL
        | succ k ih =>
          have hk_lt : k < n := Nat.lt_of_succ_lt hk
          have hsub_pos : 0 < n - (k + 1) := Nat.sub_pos_of_lt hk
          have hsub_lt : n - (k + 1) < n := Nat.sub_lt (by omega) (Nat.succ_pos k)
          have hst := hstep ⟨n - (k + 1), by omega⟩ hsub_pos hsub_lt; dsimp only at hst
          have hnext : y ⟨n - (k + 1) + 1, by omega⟩ = 0 :=
            (congrArg y (Fin.ext (by dsimp; omega))).trans (ih hk_lt)
          have hθ : 0 < (x ⟨n - (k + 1), by omega⟩ - x ⟨n - (k + 1) - 1, by omega⟩) /
              (x ⟨n - (k + 1) + 1, by omega⟩ - x ⟨n - (k + 1) - 1, by omega⟩) :=
            div_pos (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega))))
              (sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega))))
          rw [hnext, Real.zero_rpow hθ.ne', mul_zero] at hst; exact le_antisymm hst (hy _)
      intro i l
      by_cases hi0 : i.1 = 0
      · have hi0' : i = 0 := Fin.ext hi0
        have hl0 : l = 0 := by dsimp [l]; rw [hi0', sub_self, zero_div]
        rw [hi0', hl0, sub_zero, Real.rpow_zero, Real.rpow_one, mul_one]
        exact le_mul_of_one_le_left (hy 0) (one_le_gridBarrier x hx hc 0)
      · have hi_le : i.1 ≤ n := Nat.lt_succ_iff.mp i.2
        have hyi0 : y i = 0 := by
          by_cases hiL : i.1 = n
          · rw [show i = Fin.last n from Fin.ext (by simp only [Fin.val_last]; omega), hyL]
          · have hlt : n - i.1 < n := Nat.sub_lt (by omega) (Nat.pos_of_ne_zero hi0)
            exact (congrArg y (Fin.ext (by dsimp; omega))).trans (hy_back (n - i.1) hlt)
        rw [hyi0]; exact hwrhs i l
    · have hy0p : 0 < y 0 := lt_of_le_of_ne (hy 0) (Ne.symm hy0)
      have hyLp : 0 < y (Fin.last n) := lt_of_le_of_ne (hy _) (Ne.symm hyL)
      let B : Fin (n + 1) → ℝ := fun i => w i * y 0 ^ (1 - lam i) * y (Fin.last n) ^ lam i
      have hBp : ∀ i, 0 < B i := fun i => mul_pos (mul_pos
        (lt_of_lt_of_le zero_lt_one (one_le_gridBarrier x hx hc i))
        (Real.rpow_pos_of_pos hy0p _)) (Real.rpow_pos_of_pos hyLp _)
      let u : Fin (n + 1) → ℝ := fun i => y i / B i
      have hu0 : u 0 ≤ 1 := by dsimp [u, B, lam, w, gridBarrier]; simp [hy0p.ne']
      have huL : u (Fin.last n) ≤ 1 := by
        dsimp [u, B, lam, w, gridBarrier]; simp [hx0L.ne', hyLp.ne']
      have hu_conv : ∀ (i : Fin (n + 1)) (hi0 : 0 < i.1) (hiL : i.1 < n),
          ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
            u i ≤ (1 - θ) * u ⟨i.1 - 1, by omega⟩ + θ * u ⟨i.1 + 1, by omega⟩ := by
        intro i hi0 hiL
        let jp : Fin (n + 1) := ⟨i.1 - 1, by omega⟩; let jn : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
        let θ : ℝ := (x i - x jp) / (x jn - x jp)
        have hdx1 : 0 < x i - x jp := sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
        have hdx2 : 0 < x jn - x i := sub_pos.mpr (hx (Fin.mk_lt_mk.mpr (by omega)))
        refine ⟨θ, div_pos hdx1 (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
        have hlam_eq : (1 - θ) * lam jp + θ * lam jn = lam i := by
          dsimp [θ, lam]; have hne : x jn - x jp ≠ 0 := by linarith
          field_simp [hne, hx0L.ne']; ring
        have hBy0 : y 0 ^ (1 - lam i) =
            (y 0 ^ (1 - lam jp)) ^ (1 - θ) * (y 0 ^ (1 - lam jn)) ^ θ := by
          rw [← Real.rpow_mul hy0p.le, ← Real.rpow_mul hy0p.le, ← Real.rpow_add hy0p]
          congr 1; linarith
        have hByL : y (Fin.last n) ^ lam i =
            (y (Fin.last n) ^ lam jp) ^ (1 - θ) * (y (Fin.last n) ^ lam jn) ^ θ := by
          rw [← Real.rpow_mul hyLp.le, ← Real.rpow_mul hyLp.le, ← Real.rpow_add hyLp]
          congr 1; linarith
        have hB_st : c * B jp ^ (1 - θ) * B jn ^ θ ≤ B i := by
          have hw_st := gridBarrier_step x hx hc i hi0 hiL
          have hwjp := le_trans zero_le_one (one_le_gridBarrier x hx hc jp)
          have hwjn := le_trans zero_le_one (one_le_gridBarrier x hx hc jn)
          dsimp [B]
          rw [Real.mul_rpow (mul_nonneg hwjp (Real.rpow_nonneg hy0p.le _))
              (Real.rpow_nonneg hyLp.le _),
            Real.mul_rpow hwjp (Real.rpow_nonneg hy0p.le _),
            Real.mul_rpow (mul_nonneg hwjn (Real.rpow_nonneg hy0p.le _))
              (Real.rpow_nonneg hyLp.le _),
            Real.mul_rpow hwjn (Real.rpow_nonneg hy0p.le _)]
          calc c * (w jp ^ (1 - θ) * (y 0 ^ (1 - lam jp)) ^ (1 - θ) *
                  (y (Fin.last n) ^ lam jp) ^ (1 - θ)) *
                (w jn ^ θ * (y 0 ^ (1 - lam jn)) ^ θ * (y (Fin.last n) ^ lam jn) ^ θ)
              = (c * w jp ^ (1 - θ) * w jn ^ θ) * y 0 ^ (1 - lam i) *
                  y (Fin.last n) ^ lam i := by
                rw [hBy0, hByL]; ring
            _ ≤ w i * y 0 ^ (1 - lam i) * y (Fin.last n) ^ lam i :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_st
                (Real.rpow_nonneg hy0p.le _)) (Real.rpow_nonneg hyLp.le _)
        have hdiv_step : u i ≤ u jp ^ (1 - θ) * u jn ^ θ := by
          have hyjp := hy jp; have hyjn := hy jn
          have hBpjp := (hBp jp).le; have hBpjn := (hBp jn).le
          calc u i = y i / B i := rfl
            _ ≤ (c * y jp ^ (1 - θ) * y jn ^ θ) / (c * B jp ^ (1 - θ) * B jn ^ θ) :=
              div_le_div₀ (by positivity) (hstep i hi0 hiL)
                (mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one hc)
                  (Real.rpow_pos_of_pos (hBp jp) _)) (Real.rpow_pos_of_pos (hBp jn) _)) hB_st
            _ = (y jp ^ (1 - θ) / B jp ^ (1 - θ)) * (y jn ^ θ / B jn ^ θ) := by
              field_simp [(lt_of_lt_of_le zero_lt_one hc).ne']
            _ = u jp ^ (1 - θ) * u jn ^ θ := by
              rw [← Real.div_rpow (hy jp) (hBp jp).le, ← Real.div_rpow (hy jn) (hBp jn).le]
        exact hdiv_step.trans (Real.geom_mean_le_arith_mean2_weighted
          (sub_nonneg.mpr ((div_lt_one (by linarith)).mpr (by linarith)).le)
          (div_pos hdx1 (by linarith)).le (div_nonneg (hy jp) (hBp jp).le)
          (div_nonneg (hy jn) (hBp jn).le) (by ring))
      intro i l
      exact (div_le_one (hBp i)).mp (discrete_max_principle u hu0 huL hu_conv i)

private def interpGridFinset (s₀ s s₁ : ℝ) : Finset ℝ :=
  ({s₀, s, s₁} : Finset ℝ) ∪
    (((Finset.range (Nat.ceil s₁ + 1)).image (fun m : ℕ => (m : ℝ))).filter
      fun t => s₀ < t ∧ t < s₁)

private lemma mem_interpGridFinset_of_nat {s₀ s s₁ : ℝ} {m : ℕ}
    (hm0 : s₀ < (m : ℝ)) (hm1 : (m : ℝ) < s₁) : (m : ℝ) ∈ interpGridFinset s₀ s s₁ := by
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_lt (by
      exact_mod_cast lt_of_lt_of_le hm1 (Nat.le_ceil s₁))), rfl⟩, hm0, hm1⟩)

private lemma mem_interpGridFinset_bounds {s₀ s s₁ : ℝ} (h₀ : s₀ < s) (h₁ : s < s₁)
    {t : ℝ} (ht : t ∈ interpGridFinset s₀ s s₁) : s₀ ≤ t ∧ t ≤ s₁ := by
  rcases Finset.mem_union.mp ht with ht1 | ht2
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
    rcases ht1 with rfl | rfl | rfl <;> constructor <;> linarith
  · exact ⟨(Finset.mem_filter.mp ht2).2.1.le, (Finset.mem_filter.mp ht2).2.2.le⟩

private def gridSeminorm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k₀ k₁ : ℕ) (α₀ α₁ : ℝ≥0)
    (f : CkHolderSpace k₁ α₁ E F) (s₀ s₁ t : ℝ) : ℝ :=
  if t = s₀ then topSeminorm k₀ α₀ f
  else if t = s₁ then topSeminorm k₁ α₁ f
  else topSeminorm (Nat.floor t) (Real.toNNReal (t - Nat.floor t)) f

private lemma gridSeminorm_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k₀ k₁ : ℕ} {α₀ α₁ : ℝ≥0}
    (f : CkHolderSpace k₁ α₁ E F) (s₀ s₁ t : ℝ) :
    0 ≤ gridSeminorm k₀ k₁ α₀ α₁ f s₀ s₁ t := by
  dsimp [gridSeminorm]; split_ifs <;> exact topSeminorm_nonneg _ _ _

private lemma order_eq_nat_cases {k m : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    (h : (k : ℝ) + α = m) : (k = m ∧ α = 0) ∨ (k + 1 = m ∧ α = 1) := by
  by_cases hα1 : α = 1
  · right; exact ⟨by rw [hα1, NNReal.coe_one] at h; exact_mod_cast h, hα1⟩
  · have hlt : (α : ℝ) < 1 := lt_of_le_of_ne hα fun h1 => hα1 (NNReal.coe_inj.mp h1)
    have hα0 : α = 0 := NNReal.coe_inj.mp <| by
      by_contra hne
      have hp : 0 < (α : ℝ) := lt_of_le_of_ne α.coe_nonneg (Ne.symm hne)
      have h1 : k < m := by exact_mod_cast show (k : ℝ) < m by linarith
      have h2 : m < k + 1 := by exact_mod_cast show (m : ℝ) < k + 1 by linarith
      omega
    left; exact ⟨by rw [hα0, NNReal.coe_zero, add_zero] at h; exact_mod_cast h, hα0⟩

private lemma order_in_open_unit_eq {k m : ℕ} {α : ℝ≥0} {t : ℝ} (hα : α ≤ 1)
    (ht : (k : ℝ) + α = t) (hm0 : (m : ℝ) < t) (hm1 : t < (m : ℝ) + 1) :
    k = m ∧ (α : ℝ) = t - m := by
  have hlt1 : (α : ℝ) < 1 := by
    by_contra hge
    have h1 : (α : ℝ) = 1 := le_antisymm hα (le_of_not_gt hge)
    have hkm : (k + 1 : ℕ) = t := by push_cast; linarith
    have hk1 : m < k + 1 := by exact_mod_cast show (m : ℝ) < k + 1 by linarith
    have hk2 : k + 1 < m + 1 := by exact_mod_cast show (k + 1 : ℝ) < m + 1 by linarith
    omega
  have hm_eq : m = k := by
    have h1 : Nat.floor t = m :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) hm0.le)).mpr ⟨hm0.le, hm1⟩
    have h2 : Nat.floor ((k : ℝ) + α) = k :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith [α.coe_nonneg], by linarith⟩
    rw [← h1, ← ht, h2]
  exact ⟨hm_eq.symm, by rw [hm_eq]; linarith⟩

private lemma memHolder_of_order_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k₁ m : ℕ} {α₁ β : ℝ≥0}
    (hα₁ : α₁ ≤ 1) (hβ : β ≤ 1) (hm : (m : ℝ) + β ≤ (k₁ : ℝ) + α₁)
    (hβ0 : 0 < β) (f : CkHolderSpace k₁ α₁ E F) :
    MemHolder β (iteratedFDeriv ℝ m (f : E → F)) ∧
      topSeminorm m β f = (nnHolderNorm β (iteratedFDeriv ℝ m (f : E → F)) : ℝ) := by
  have htop := topSeminorm_of_pos m hβ0 (f : E → F)
  have hm_le : m ≤ k₁ :=
    (le_of_order_lt (β := 0) hα₁ (by simp; linarith [show (0 : ℝ) < β from hβ0])).1
  have hba : m = k₁ → β ≤ α₁ := fun heq => by
    subst heq; exact_mod_cast show (β : ℝ) ≤ α₁ by linarith
  exact ⟨(CkHolderSpace.embedOfLe hm_le hβ hba f).memCkHolder.holder, htop⟩

private lemma holderWith_grid_interval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k₀ k₁ m : ℕ} {α₀ α₁ : ℝ≥0}
    (hα₀ : α₀ ≤ 1) (hα₁ : α₁ ≤ 1) (hs01 : (k₀ : ℝ) + α₀ < (k₁ : ℝ) + α₁)
    (f : CkHolderSpace k₁ α₁ E F) (hm_lt : (m : ℝ) < (k₁ : ℝ) + α₁) {t : ℝ}
    (ht0 : (k₀ : ℝ) + α₀ ≤ t) (htL : t ≤ (k₁ : ℝ) + α₁)
    (htm0 : (m : ℝ) ≤ t) (htm1 : t ≤ (m : ℝ) + 1) :
    let val := gridSeminorm k₀ k₁ α₀ α₁ f ((k₀ : ℝ) + α₀) ((k₁ : ℝ) + α₁) t
    let C := if t = m then Real.toNNReal (2 * val) else Real.toNNReal val
    HolderWith C (Real.toNNReal (t - m)) (iteratedFDeriv ℝ m (f : E → F)) := by
  intro val C
  have hm_le : m ≤ k₁ := by
    have hα₁r : (α₁ : ℝ) ≤ 1 := hα₁; by_contra hlt
    have : (k₁ : ℝ) + 1 ≤ m := by exact_mod_cast Nat.lt_of_not_ge hlt
    linarith
  by_cases htm_eq : t = m
  · have hsub0 : Real.toNNReal (t - m) = 0 := by simp [htm_eq]
    have hval_eq : val = topSeminorm m 0 f := by
      dsimp [val, gridSeminorm]; split_ifs with hs0 hs1
      · rcases order_eq_nat_cases hα₀ (by linarith : (k₀ : ℝ) + α₀ = m) with ⟨rfl, rfl⟩ | ⟨hk, rfl⟩
        · rfl
        · have hk0_lt : k₀ < k₁ := by
            have hα1r : (α₁ : ℝ) ≤ 1 := hα₁
            have hk_r : (k₀ : ℝ) + 1 = m := by exact_mod_cast hk
            exact_mod_cast show (k₀ : ℝ) < k₁ by linarith
          subst hk; exact topSeminorm_one_eq_succ_zero f hk0_lt
      · exfalso; linarith
      · simp [htm_eq]
    rw [hsub0]; dsimp [C]; simp only [htm_eq, ↓reduceIte]
    rw [hval_eq, topSeminorm_zero_eq_norm_iteratedFDerivBCF f hm_le]
    exact holderWith_zero_of_bound (norm_nonneg _) (norm_iteratedFDeriv_le_bcf f hm_le)
  · have htm_gt : (m : ℝ) < t := lt_of_le_of_ne htm0 (Ne.symm htm_eq)
    have hβ_pos : 0 < Real.toNNReal (t - m) := Real.toNNReal_pos.mpr (sub_pos.mpr htm_gt)
    by_cases htm1_eq : t = (m : ℝ) + 1
    · have hsub1 : Real.toNNReal (t - m) = 1 := by ext; simp [htm1_eq]
      have hval_top : val = topSeminorm m 1 f ∧ MemHolder 1 (iteratedFDeriv ℝ m (f : E → F)) := by
        dsimp [val, gridSeminorm]; split_ifs with hs0 hs1
        · have hm1_lt : m < k₁ := by
            have hα1r : (α₁ : ℝ) ≤ 1 := hα₁
            exact_mod_cast show (m : ℝ) < k₁ by linarith
          have htop : topSeminorm k₀ α₀ f = topSeminorm m 1 f := by
            rcases order_eq_nat_cases hα₀
              (by push_cast; linarith : (k₀ : ℝ) + α₀ = ((m + 1 : ℕ) : ℝ)) with
              ⟨rfl, rfl⟩ | ⟨hk, rfl⟩
            · exact (topSeminorm_one_eq_succ_zero f hm1_lt).symm
            · have : k₀ = m := by omega
              subst this; rfl
          exact ⟨htop, (memHolder_of_order_le hα₁ le_rfl (by push_cast; linarith) one_pos f).1⟩
        · have hmem : MemHolder 1 (iteratedFDeriv ℝ m (f : E → F)) :=
            (memHolder_of_order_le hα₁ le_rfl (by push_cast; linarith) one_pos f).1
          rcases order_eq_nat_cases hα₁
            (by push_cast; linarith : (k₁ : ℝ) + α₁ = ((m + 1 : ℕ) : ℝ)) with
            ⟨rfl, rfl⟩ | ⟨hk, rfl⟩
          · exact ⟨(topSeminorm_one_eq_succ_zero f (Nat.lt_succ_self m)).symm, hmem⟩
          · have : k₁ = m := by omega
            subst this; exact ⟨rfl, f.memCkHolder.holder⟩
        · have hm1_lt : m < k₁ := by
            have hα1r : (α₁ : ℝ) ≤ 1 := hα₁
            have : t < (k₁ : ℝ) + α₁ := lt_of_le_of_ne htL hs1
            exact_mod_cast show (m : ℝ) < k₁ by linarith
          have hfl : Nat.floor t = m + 1 := by
            rw [show t = ((m + 1 : ℕ) : ℝ) by push_cast; linarith, Nat.floor_natCast]
          rw [hfl, show t - ((m + 1 : ℕ) : ℝ) = 0 by push_cast; linarith, Real.toNNReal_zero]
          exact ⟨(topSeminorm_one_eq_succ_zero f hm1_lt).symm,
            (memHolder_of_order_le hα₁ le_rfl (by push_cast; linarith) one_pos f).1⟩
      dsimp [C]; simp only [htm_eq, ↓reduceIte]
      rw [hsub1, hval_top.1, topSeminorm_of_pos m one_pos, Real.toNNReal_coe]
      exact hval_top.2.holderWith
    · have htm_lt1 : t < (m : ℝ) + 1 := lt_of_le_of_ne htm1 htm1_eq
      have hβ_le1 : Real.toNNReal (t - m) ≤ 1 := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.mpr htm0), NNReal.coe_one]
        linarith
      have hord_le : (m : ℝ) + Real.toNNReal (t - m) ≤ (k₁ : ℝ) + α₁ := by
        rw [Real.coe_toNNReal _ (sub_nonneg.mpr htm0)]; linarith
      obtain ⟨hmem, htop⟩ := memHolder_of_order_le hα₁ hβ_le1 hord_le hβ_pos f
      have hval_eq : val = topSeminorm m (Real.toNNReal (t - m)) f := by
        dsimp [val, gridSeminorm]; split_ifs with hs0 hs1
        · obtain ⟨rfl, hαeq⟩ := order_in_open_unit_eq hα₀ hs0.symm htm_gt htm_lt1
          have : α₀ = Real.toNNReal (t - k₀) := by
            ext; rw [hαeq, Real.coe_toNNReal _ (sub_nonneg.mpr htm_gt.le)]
          rw [← this]
        · obtain ⟨rfl, hαeq⟩ := order_in_open_unit_eq hα₁ hs1.symm htm_gt htm_lt1
          have : α₁ = Real.toNNReal (t - k₁) := by
            ext; rw [hαeq, Real.coe_toNNReal _ (sub_nonneg.mpr htm_gt.le)]
          rw [← this]
        · rw [(Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) htm0)).mpr ⟨htm0, htm_lt1⟩]
      dsimp [C]; simp only [htm_eq, ↓reduceIte]
      rw [hval_eq, htop, Real.toNNReal_coe]; exact hmem.holderWith

/-- **Result 2, seminorm form:** for orders `(k₀, α₀), (k, α), (k₁, α₁)` with `α₀, α, α₁ ≤ 1`
and `s₀ < s < s₁`, there exists `C > 0` depending only on the orders such that
`topSeminorm k α f ≤ C * topSeminorm k₀ α₀ f ^ (1 - θ) * topSeminorm k₁ α₁ f ^ θ`
where `θ = (s - s₀) / (s₁ - s₀)`. -/
theorem topSeminorm_interpolation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k₀ k k₁ : ℕ} {α₀ α α₁ : ℝ≥0} (hα₀ : α₀ ≤ 1) (hα : α ≤ 1) (hα₁ : α₁ ≤ 1)
    (h₀ : (k₀ : ℝ) + α₀ < (k : ℝ) + α) (h₁ : (k : ℝ) + α < (k₁ : ℝ) + α₁) :
    let θ : ℝ := (((k : ℝ) + α) - ((k₀ : ℝ) + α₀)) / (((k₁ : ℝ) + α₁) - ((k₀ : ℝ) + α₀))
    ∃ C : ℝ, 0 < C ∧ ∀ f : CkHolderSpace k₁ α₁ E F,
      topSeminorm k α f ≤ C * topSeminorm k₀ α₀ f ^ (1 - θ) * topSeminorm k₁ α₁ f ^ θ := by
  intro θ
  let s₀ : ℝ := (k₀ : ℝ) + α₀; let s : ℝ := (k : ℝ) + α; let s₁ : ℝ := (k₁ : ℝ) + α₁
  let S : Finset ℝ := interpGridFinset s₀ s s₁
  have hs₀ : s₀ ∈ S := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hs : s ∈ S := Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hs₁ : s₁ ∈ S := Finset.mem_union_left _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have h3 : 3 ≤ S.card := by
    have h12 : s ∉ ({s₁} : Finset ℝ) := Finset.notMem_singleton.mpr h₁.ne
    have h012 : s₀ ∉ ({s, s₁} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h₀.ne, (h₀.trans h₁).ne⟩
    have : ({s₀, s, s₁} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem h012, Finset.card_insert_of_notMem h12,
        Finset.card_singleton]
    exact this ▸ Finset.card_le_card Finset.subset_union_left
  have hcard : S.card = (S.card - 1) + 1 := by omega
  let n : ℕ := S.card - 1
  have hn : 2 ≤ n := by dsimp [n]; omega
  let x : Fin (n + 1) ↪o ℝ := S.orderEmbOfFin hcard
  have hx : StrictMono x := x.strictMono
  have hx0 : x 0 = s₀ := by
    change S.orderEmbOfFin hcard ⟨0, Nat.succ_pos n⟩ = s₀; rw [Finset.orderEmbOfFin_zero]
    exact le_antisymm (Finset.min'_le S s₀ hs₀)
      (Finset.le_min' S _ s₀ fun t ht => (mem_interpGridFinset_bounds h₀ h₁ ht).1)
  have hxL : x (Fin.last n) = s₁ := by
    change S.orderEmbOfFin hcard ⟨(n + 1) - 1, Nat.sub_lt (Nat.succ_pos n) (Nat.succ_pos 0)⟩ = s₁
    rw [Finset.orderEmbOfFin_last hcard (Nat.succ_pos n)]
    exact le_antisymm (Finset.max'_le S _ s₁ fun t ht => (mem_interpGridFinset_bounds h₀ h₁ ht).2)
      (Finset.le_max' S s₁ hs₁)
  have hrange : Set.range x = (S : Set ℝ) := Finset.range_orderEmbOfFin S hcard
  have hs_mem : s ∈ Set.range x := by rw [hrange]; exact hs
  obtain ⟨j₀, hj₀⟩ := hs_mem
  refine ⟨gridBarrier x 4 j₀, lt_of_lt_of_le zero_lt_one (one_le_gridBarrier x hx (by norm_num) j₀),
    fun f => ?_⟩
  let y : Fin (n + 1) → ℝ := fun i => gridSeminorm k₀ k₁ α₀ α₁ f s₀ s₁ (x i)
  have hy_nn : ∀ i, 0 ≤ y i := fun i => gridSeminorm_nonneg f s₀ s₁ (x i)
  have hadj_L : ∀ (i : Fin (n + 1)) (_ : 0 < i.1) {r : ℝ}, r ∈ S → r < x i →
      r ≤ x ⟨i.1 - 1, by omega⟩ := fun i hi0 r hrS hrlt => by
    obtain ⟨j, rfl⟩ : ∃ j, x j = r := by rw [← Set.mem_range, hrange]; exact hrS
    exact hx.monotone (Fin.mk_le_mk.mpr (by have := hx.lt_iff_lt.mp hrlt; omega))
  have hadj_R : ∀ (i : Fin (n + 1)) (_ : i.1 < n) {r : ℝ}, r ∈ S → x i < r →
      x ⟨i.1 + 1, by omega⟩ ≤ r := fun i hiL r hrS hlt => by
    obtain ⟨j, rfl⟩ : ∃ j, x j = r := by rw [← Set.mem_range, hrange]; exact hrS
    exact hx.monotone (Fin.mk_le_mk.mpr (by have := hx.lt_iff_lt.mp hlt; omega))
  have hstep : ∀ (i : Fin (n + 1)) (hi0 : 0 < i.1) (hiL : i.1 < n),
      let jp : Fin (n + 1) := ⟨i.1 - 1, by omega⟩; let jn : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
      let θi : ℝ := (x i - x jp) / (x jn - x jp); y i ≤ 4 * y jp ^ (1 - θi) * y jn ^ θi := by
    intro i hi0 hiL jp jn θi
    have ht_gt : s₀ < x i := hx0 ▸ hx (Fin.mk_lt_mk.mpr hi0)
    have ht_lt : x i < s₁ := hxL ▸ hx (Fin.mk_lt_mk.mpr hiL)
    have ht_nn : 0 ≤ x i := le_trans (by positivity) ht_gt.le
    have hxjp_ge : s₀ ≤ x jp := hx0 ▸ hx.monotone (Fin.zero_le jp)
    have hxjp_lt : x jp < x i := hx (Fin.mk_lt_mk.mpr (Nat.sub_lt hi0 one_pos))
    have hxjn_gt : x i < x jn := hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    have hxjn_le : x jn ≤ s₁ := hxL ▸ hx.monotone (Fin.le_last jn)
    have hθ_nn : 0 ≤ θi := div_nonneg (sub_nonneg.mpr hxjp_lt.le)
      (sub_nonneg.mpr (hxjp_lt.trans hxjn_gt).le)
    have h2pow : (2 : ℝ) ^ (1 - θi) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (sub_le_self _ hθ_nn)).trans_eq (Real.rpow_one 2)
    by_cases hint : ∃ m : ℕ, x i = (m : ℝ)
    · rcases hint with ⟨m, hxm⟩
      have hm_pos : 1 ≤ m := by
        exact_mod_cast lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ s₀) (hxm ▸ ht_gt)
      let m' := m - 1
      have hxm' : x i = (m' : ℝ) + 1 := by rw [hxm, show m = m' + 1 by omega]; push_cast; ring
      have hm'_le_k1 : m' + 1 ≤ k₁ := by
        have hα₁r : (α₁ : ℝ) ≤ 1 := hα₁
        exact_mod_cast show (m' : ℝ) < k₁ by linarith
      have hL_ge : (m' : ℝ) ≤ x jp := by
        by_cases hms0 : s₀ < (m' : ℝ)
        · exact hadj_L i hi0 (mem_interpGridFinset_of_nat hms0 (by linarith)) (by linarith)
        · linarith
      have hR_le : x jn ≤ (m' : ℝ) + 2 := by
        by_cases hm2s1 : ((m' + 2 : ℕ) : ℝ) < s₁
        · exact (hadj_R i hiL (mem_interpGridFinset_of_nat (by push_cast; linarith) hm2s1)
            (by push_cast; linarith)).trans_eq (by push_cast; ring)
        · push_cast at hm2s1; linarith
      have hyi_eq : y i = ⨆ z : E, ‖iteratedFDeriv ℝ (m' + 1) (f : E → F) z‖ := by
        dsimp [y, gridSeminorm]
        simp only [ht_gt.ne', ht_lt.ne, ↓reduceIte]
        have hfl : Nat.floor (x i) = m' + 1 := by
          rw [show x i = ((m' + 1 : ℕ) : ℝ) by push_cast; linarith, Nat.floor_natCast]
        rw [hfl, show x i - ((m' + 1 : ℕ) : ℝ) = 0 by push_cast; linarith, Real.toNNReal_zero,
          topSeminorm_zero]
      have hA_raw := holderWith_grid_interval hα₀ hα₁ (h₀.trans h₁) f
        (by linarith : (m' : ℝ) < s₁) hxjp_ge (hxjp_lt.trans ht_lt).le hL_ge (by linarith)
      have hA : HolderWith (Real.toNNReal (2 * y jp)) (Real.toNNReal (x jp - m'))
          (iteratedFDeriv ℝ m' (f : E → F)) :=
        hA_raw.mono (by
          split_ifs <;> [exact le_rfl; exact Real.toNNReal_le_toNNReal (by linarith [hy_nn jp])])
      have hH_raw := holderWith_grid_interval hα₀ hα₁ (h₀.trans h₁) f (m := m' + 1)
        (by push_cast; linarith) (ht_gt.trans hxjn_gt).le hxjn_le
        (by push_cast; linarith) (by push_cast; linarith)
      have hH_mono : HolderWith (Real.toNNReal (y jn)) (Real.toNNReal (x jn - (m' + 1)))
          (iteratedFDeriv ℝ (m' + 1) (f : E → F)) := by
        have hne : x jn ≠ (m' : ℝ) + 1 := by linarith
        simpa [Nat.cast_add, Nat.cast_one, hne] using hH_raw
      have hH := holderWith_fderiv_iteratedFDeriv hH_mono
      have hα_lt1 : Real.toNNReal (x jp - m') < 1 := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (sub_nonneg.mpr hL_ge), NNReal.coe_one]
        linarith
      have hsup : y i ≤ 2 * (2 * y jp) ^ (1 - θi) * y jn ^ θi := by
        have hne : x jn - x jp ≠ 0 := by linarith
        have hden : 1 - (x jp - m') + (x jn - (m' + 1)) = x jn - x jp := by ring
        have hnum1 : (x jn - (m' + 1)) / (x jn - x jp) = 1 - θi := by
          dsimp [θi]; rw [hxm']; field_simp [hne]; ring
        have hnum2 : (1 - (x jp - m')) / (x jn - x jp) = θi := by
          dsimp [θi]; rw [hxm']; field_simp [hne]; ring
        rw [hyi_eq]; refine ciSup_le fun z => ?_; rw [← norm_fderiv_iteratedFDeriv]
        have hrb := norm_fderiv_le_rpow_of_holderWith
          (f.memCkHolder.contDiff.differentiable_iteratedFDeriv (by exact_mod_cast hm'_le_k1))
          hα_lt1 (Real.toNNReal_pos.mpr (by linarith)) hA hH z
        rwa [Real.coe_toNNReal _ (mul_nonneg two_pos.le (hy_nn jp)), Real.coe_toNNReal _ (hy_nn jn),
          Real.coe_toNNReal _ (sub_nonneg.mpr hL_ge), Real.coe_toNNReal _ (by linarith),
          hden, hnum1, hnum2] at hrb
      rw [Real.mul_rpow two_pos.le (hy_nn jp)] at hsup
      have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2pow two_pos.le)
        (mul_nonneg (Real.rpow_nonneg (hy_nn jp) (1 - θi)) (Real.rpow_nonneg (hy_nn jn) θi))
      linarith
    · let m := Nat.floor (x i)
      have hm_lt : (m : ℝ) < x i := lt_of_le_of_ne (Nat.floor_le ht_nn) fun h => hint ⟨m, h.symm⟩
      have hm1_gt : x i < (m : ℝ) + 1 := Nat.lt_floor_add_one (x i)
      have hL_ge : (m : ℝ) ≤ x jp := by
        by_cases hms0 : s₀ < (m : ℝ)
        · exact hadj_L i hi0 (mem_interpGridFinset_of_nat hms0 (hm_lt.trans ht_lt)) hm_lt
        · linarith
      have hR_le : x jn ≤ (m : ℝ) + 1 := by
        by_cases hm1s1 : ((m + 1 : ℕ) : ℝ) < s₁
        · exact (hadj_R i hiL (mem_interpGridFinset_of_nat (by push_cast; linarith) hm1s1)
            (by push_cast; exact hm1_gt)).trans_eq (by push_cast; ring)
        · push_cast at hm1s1; linarith
      have hL := (holderWith_grid_interval hα₀ hα₁ (h₀.trans h₁) f (hm_lt.trans ht_lt) hxjp_ge
        (hxjp_lt.trans ht_lt).le hL_ge (by linarith)).mono (by
          split_ifs <;> [exact le_rfl; exact Real.toNNReal_le_toNNReal (by linarith [hy_nn jp])])
      have hR_raw := holderWith_grid_interval hα₀ hα₁ (h₀.trans h₁) f (hm_lt.trans ht_lt)
        (ht_gt.trans hxjn_gt).le hxjn_le (by linarith) hR_le
      have hR : HolderWith (Real.toNNReal (y jn)) (Real.toNNReal (x jn - m))
          (iteratedFDeriv ℝ m (f : E → F)) := by
        simpa [show x jn ≠ (m : ℝ) by linarith] using hR_raw
      have hdx_pos : 0 < x jn - x jp := by linarith
      have h1θi : 0 ≤ 1 - θi := sub_nonneg.mpr ((div_le_one hdx_pos).mpr (by linarith))
      let t₁ : ℝ≥0 := Real.toNNReal (1 - θi); let t₂ : ℝ≥0 := Real.toNNReal θi
      have ht₁ : (t₁ : ℝ) = 1 - θi := Real.coe_toNNReal _ h1θi
      have ht₂ : (t₂ : ℝ) = θi := Real.coe_toNNReal _ hθ_nn
      have hinterp := hL.interpolate (t₁ := t₁) (t₂ := t₂) hR
        (NNReal.coe_inj.mp (by rw [NNReal.coe_add, ht₁, ht₂, NNReal.coe_one]; ring))
      rw [show Real.toNNReal (x jp - m) * t₁ + Real.toNNReal (x jn - m) * t₂ =
          Real.toNNReal (x i - m) by
        ext; push_cast
        rw [ht₁, ht₂, Real.coe_toNNReal _ (sub_nonneg.mpr hL_ge), Real.coe_toNNReal _ (by linarith),
          Real.coe_toNNReal _ (sub_nonneg.mpr hm_lt.le)]
        dsimp [θi]; field_simp [hdx_pos.ne']; ring] at hinterp
      have hn_le := hinterp.nnholderNorm_le
      rw [← NNReal.coe_le_coe] at hn_le; push_cast at hn_le
      rw [ht₁, ht₂, Real.coe_toNNReal _ (mul_nonneg two_pos.le (hy_nn jp)),
        Real.coe_toNNReal _ (hy_nn jn),
        ← show y i = (nnHolderNorm (Real.toNNReal (x i - m))
            (iteratedFDeriv ℝ m (f : E → F)) : ℝ) by
          dsimp [y, gridSeminorm]; simp only [ht_gt.ne', ht_lt.ne, ↓reduceIte]
          exact topSeminorm_of_pos m (Real.toNNReal_pos.mpr (sub_pos.mpr hm_lt)) _,
        Real.mul_rpow two_pos.le (hy_nn jp)] at hn_le
      have hmul2 := mul_le_mul_of_nonneg_right (h2pow.trans (by norm_num : (2 : ℝ) ≤ 4))
        (mul_nonneg (Real.rpow_nonneg (hy_nn jp) (1 - θi)) (Real.rpow_nonneg (hy_nn jn) θi))
      linarith
  have hlc := logConvex_of_adjacent_triple hn x hx y hy_nn (by norm_num) hstep j₀
  have hy0_eq : y 0 = topSeminorm k₀ α₀ f := by dsimp [y, gridSeminorm]; simp only [hx0, ↓reduceIte]
  have hyL_eq : y (Fin.last n) = topSeminorm k₁ α₁ f := by
    have hs10 : s₁ ≠ s₀ := (h₀.trans h₁).ne'
    dsimp [y, gridSeminorm]; simp only [hxL, hs10, ↓reduceIte]
  have hyj_eq : y j₀ = topSeminorm k α f := by
    have hs_ne0 : s ≠ s₀ := h₀.ne'; have hs_ne1 : s ≠ s₁ := h₁.ne
    dsimp [y, gridSeminorm]; simp only [hj₀, hs_ne0, hs_ne1, ↓reduceIte]
    by_cases hα1 : α = 1
    · subst hα1
      have hfl : Nat.floor ((k : ℝ) + (1 : ℝ≥0)) = k + 1 := by
        rw [show (k : ℝ) + ((1 : ℝ≥0) : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
          Nat.floor_natCast]
      rw [hfl, show (k : ℝ) + ((1 : ℝ≥0) : ℝ) - ((k + 1 : ℕ) : ℝ) = 0 by push_cast; ring,
        Real.toNNReal_zero]
      have hklt : k < k₁ := by
        have hα₁r : (α₁ : ℝ) ≤ 1 := hα₁
        push_cast at h₁; exact_mod_cast (by linarith : (k : ℝ) < k₁)
      exact (topSeminorm_one_eq_succ_zero f hklt).symm
    · have hlt : (α : ℝ) < 1 := lt_of_le_of_ne hα fun h => hα1 (NNReal.coe_inj.mp h)
      have hfl : Nat.floor ((k : ℝ) + α) = k :=
        (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith [α.coe_nonneg], by linarith⟩
      rw [hfl, show Real.toNNReal (((k : ℝ) + α) - k) = α by ext; simp]
  rw [hy0_eq, hyL_eq, hyj_eq, show (x j₀ - x 0) / (x (Fin.last n) - x 0) = θ by rw [hj₀, hx0, hxL]]
    at hlc
  exact hlc

private lemma topSeminorm_shift_exp {A B C₀ θ η : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hC0 : 0 ≤ C₀) (hA_le : A ≤ 3 * B) (_hη0 : 0 ≤ η) (hη_le : η ≤ θ) (hθ1 : θ < 1) :
    C₀ * A ^ (1 - η) * B ^ η ≤ C₀ * 3 ^ (θ - η) * A ^ (1 - θ) * B ^ θ := by
  by_cases hA : A = 0
  · rw [hA, Real.zero_rpow (sub_pos.mpr (lt_of_le_of_lt hη_le hθ1)).ne',
      Real.zero_rpow (sub_pos.mpr hθ1).ne', mul_zero, zero_mul, mul_zero, zero_mul]
  · by_cases hB : B = 0
    · rw [hB] at hA_le; exact absurd (le_antisymm (by linarith) hA0) hA
    · have hAp : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have hBp : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
      have hpow : A ^ (θ - η) ≤ 3 ^ (θ - η) * B ^ (θ - η) := by
        rw [← Real.mul_rpow three_pos.le hB0]
        exact Real.rpow_le_rpow hA0 hA_le (sub_nonneg.mpr hη_le)
      calc C₀ * A ^ (1 - η) * B ^ η = C₀ * (A ^ (1 - θ) * A ^ (θ - η) * B ^ η) := by
            rw [← Real.rpow_add hAp]; ring_nf
        _ ≤ C₀ * (A ^ (1 - θ) * (3 ^ (θ - η) * B ^ (θ - η)) * B ^ η) := by gcongr
        _ = C₀ * 3 ^ (θ - η) * A ^ (1 - θ) * (B ^ η * B ^ (θ - η)) := by ring
        _ = C₀ * 3 ^ (θ - η) * A ^ (1 - θ) * B ^ θ := by rw [← Real.rpow_add hBp]; ring_nf

private lemma topSeminorm_le_embedOfLt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k₀ k₁ : ℕ} {α₀ α₁ : ℝ≥0}
    (hα₀ : α₀ ≤ 1) (hα₁ : α₁ ≤ 1) (h : (k₀ : ℝ) + α₀ < (k₁ : ℝ) + α₁)
    (f : CkHolderSpace k₁ α₁ E F) :
    topSeminorm k₀ α₀ f ≤ ‖CkHolderSpace.embedOfLt hα₀ hα₁ h f‖ :=
  topSeminorm_le_norm (CkHolderSpace.embedOfLt hα₀ hα₁ h f)

/-- **Result 2, norm form:** for orders `(k₀, α₀), (k, α), (k₁, α₁)` with `α₀, α, α₁ ≤ 1`
and `s₀ < s < s₁`, there exists `C > 0` depending only on the three orders such that
`‖embedOfLt hα hα₁ h₁ f‖ ≤ C * ‖embedOfLt hα₀ hα₁ (h₀.trans h₁) f‖ ^ (1 - θ) * ‖f‖ ^ θ`. -/
theorem norm_interpolation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k₀ k k₁ : ℕ} {α₀ α α₁ : ℝ≥0} (hα₀ : α₀ ≤ 1) (hα : α ≤ 1) (hα₁ : α₁ ≤ 1)
    (h₀ : (k₀ : ℝ) + α₀ < (k : ℝ) + α) (h₁ : (k : ℝ) + α < (k₁ : ℝ) + α₁) :
    let θ : ℝ := (((k : ℝ) + α) - ((k₀ : ℝ) + α₀)) / (((k₁ : ℝ) + α₁) - ((k₀ : ℝ) + α₀))
    ∃ C : ℝ, 0 < C ∧ ∀ f : CkHolderSpace k₁ α₁ E F,
      ‖CkHolderSpace.embedOfLt hα hα₁ h₁ f‖ ≤
        C * ‖CkHolderSpace.embedOfLt hα₀ hα₁ (h₀.trans h₁) f‖ ^ (1 - θ) * ‖f‖ ^ θ := by
  intro θ
  let s₀ : ℝ := (k₀ : ℝ) + α₀; let s : ℝ := (k : ℝ) + α; let s₁ : ℝ := (k₁ : ℝ) + α₁
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr h₀) (sub_pos.mpr (h₀.trans h₁))
  have hθ1 : θ < 1 := (div_lt_one (sub_pos.mpr (h₀.trans h₁))).mpr (by linarith)
  have hk_le : k ≤ k₁ := (le_of_order_lt hα₁ h₁).1
  have h_sup : ∀ m : Fin (k + 1), ∃ C_m : ℝ, 0 < C_m ∧ ∀ f : CkHolderSpace k₁ α₁ E F,
      ‖(CkHolderSpace.embedOfLt hα hα₁ h₁ f).iteratedFDerivBCF m.1
          (Nat.lt_succ_iff.mp m.2)‖ ≤
        C_m * ‖CkHolderSpace.embedOfLt hα₀ hα₁ (h₀.trans h₁) f‖ ^ (1 - θ) * ‖f‖ ^ θ := by
    intro m
    let f_ord := CkHolderSpace.embedOfLt (E := E) (F := F) hα₀ hα₁ (h₀.trans h₁)
    by_cases hm_le_s0 : (m.1 : ℝ) ≤ s₀
    · refine ⟨1, one_pos, fun f => ?_⟩
      let norm_m := ‖(CkHolderSpace.embedOfLt hα hα₁ h₁ f).iteratedFDerivBCF m.1
        (Nat.lt_succ_iff.mp m.2)‖
      have hbd0 : norm_m ≤ ‖f_ord f‖ := by
        by_cases hmk0 : m.1 ≤ k₀
        · dsimp [norm_m]
          rw [CkHolderSpace.norm_iteratedFDerivBCF_congr
            (CkHolderSpace.embedOfLt hα hα₁ h₁ f) (f_ord f) rfl rfl _ hmk0]
          exact (f_ord f).norm_iteratedFDerivBCF_le hmk0
        · have hk01 : (k₀ : ℝ) + 1 ≤ m.1 := by exact_mod_cast lt_of_not_ge hmk0
          have hα0_1 : α₀ = 1 :=
            NNReal.coe_inj.mp (by push_cast; linarith [show (α₀ : ℝ) ≤ 1 from hα₀])
          have hk0_lt : k₀ < k₁ := by
            have hα1r : (α₁ : ℝ) ≤ 1 := hα₁; have hs0_eq : (k₀ : ℝ) + 1 = s₀ := by simp [s₀, hα0_1]
            exact_mod_cast show (k₀ : ℝ) < k₁ by linarith [h₀.trans h₁]
          have hm_eq : m.1 = k₀ + 1 := by
            have hα0r : (α₀ : ℝ) = 1 := congrArg NNReal.toReal hα0_1
            exact_mod_cast show (m.1 : ℝ) = k₀ + 1 by linarith
          have htop := topSeminorm_one_eq_succ_zero f hk0_lt
          rw [topSeminorm_of_pos k₀ one_pos,
            topSeminorm_zero_eq_norm_iteratedFDerivBCF f hk0_lt] at htop
          have hnh_eq : (nnHolderNorm 1 (iteratedFDeriv ℝ k₀ (f : E → F)) : ℝ) =
              (nnHolderNorm α₀ (iteratedFDeriv ℝ k₀ (f_ord f : E → F)) : ℝ) := by
            change _ = (nnHolderNorm α₀ (iteratedFDeriv ℝ k₀ (f : E → F)) : ℝ); subst hα0_1; rfl
          dsimp [norm_m]
          rw [CkHolderSpace.norm_iteratedFDerivBCF_congr
            (CkHolderSpace.embedOfLt hα hα₁ h₁ f) f rfl hm_eq _ hk0_lt, ← htop, hnh_eq]
          exact (f_ord f).nnHolderNorm_iteratedFDeriv_le
      have hbd1 : norm_m ≤ ‖f‖ := by
        have hm_le_k1 : m.1 ≤ k₁ := (Nat.lt_succ_iff.mp m.2).trans hk_le
        dsimp [norm_m]
        rw [CkHolderSpace.norm_iteratedFDerivBCF_congr
          (CkHolderSpace.embedOfLt hα hα₁ h₁ f) f rfl rfl _ hm_le_k1]
        exact f.norm_iteratedFDerivBCF_le hm_le_k1
      have hlhs : norm_m = norm_m ^ (1 - θ) * norm_m ^ θ := by
        by_cases hz : norm_m = 0
        · rw [hz, Real.zero_rpow (sub_pos.mpr hθ1).ne', zero_mul]
        · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)),
            sub_add_cancel, Real.rpow_one]
      change norm_m ≤ _; rw [hlhs, one_mul]
      exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hbd0 (sub_nonneg.mpr hθ1.le))
        (Real.rpow_le_rpow (norm_nonneg _) hbd1 hθ0.le) (by positivity) (by positivity)
    · have hm_gt_s0 : s₀ < (m.1 : ℝ) := lt_of_not_ge hm_le_s0
      have hm_le_s : (m.1 : ℝ) ≤ s :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp m.2)).trans (le_add_of_nonneg_right α.coe_nonneg)
      have hm_lt_s1 : (m.1 : ℝ) < s₁ := hm_le_s.trans_lt h₁
      obtain ⟨C₀, hC₀, hsemi⟩ := topSeminorm_interpolation (E := E) (F := F)
        hα₀ (zero_le_one : (0 : ℝ≥0) ≤ 1) hα₁
        (show (k₀ : ℝ) + α₀ < (m.1 : ℝ) + (0 : ℝ≥0) by simpa [s₀] using hm_gt_s0)
        (show (m.1 : ℝ) + (0 : ℝ≥0) < (k₁ : ℝ) + α₁ by simpa [s₁] using hm_lt_s1)
      let η : ℝ := (((m.1 : ℝ) + (0 : ℝ≥0)) - s₀) / (s₁ - s₀)
      have hη_le : η ≤ θ := div_le_div_of_nonneg_right
        (by simp only [NNReal.coe_zero, add_zero]; linarith [hm_le_s])
        (sub_pos.mpr (h₀.trans h₁)).le
      refine ⟨C₀ * 3 ^ (θ - η), by positivity, fun f => ?_⟩
      have hm_le_k1 : m.1 ≤ k₁ := (Nat.lt_succ_iff.mp m.2).trans hk_le
      have h1 := hsemi f; rw [topSeminorm_zero_eq_norm_iteratedFDerivBCF f hm_le_k1] at h1
      have ht0_le := topSeminorm_le_embedOfLt hα₀ hα₁ (h₀.trans h₁) f
      have hbp := CkHolderSpace.norm_iteratedFDerivBCF_congr
        (CkHolderSpace.embedOfLt hα hα₁ h₁ f) f rfl rfl (Nat.lt_succ_iff.mp m.2) hm_le_k1
      have hη0 : 0 ≤ η := div_nonneg (by dsimp [η]; linarith) (sub_pos.mpr (h₀.trans h₁)).le
      have h1η : 0 ≤ 1 - η := sub_nonneg.mpr (hη_le.trans hθ1.le)
      have h2 : ‖(CkHolderSpace.embedOfLt hα hα₁ h₁ f).iteratedFDerivBCF m.1
          (Nat.lt_succ_iff.mp m.2)‖ ≤ C₀ * ‖f_ord f‖ ^ (1 - η) * ‖f‖ ^ η := by
        rw [hbp]; exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (topSeminorm_nonneg _ _ _) ht0_le h1η) hC₀.le)
          (Real.rpow_le_rpow (topSeminorm_nonneg _ _ _) (topSeminorm_le_norm f) hη0)
          (Real.rpow_nonneg (topSeminorm_nonneg _ _ _) _)
          (mul_nonneg hC₀.le (Real.rpow_nonneg (norm_nonneg _) _)))
      exact h2.trans (topSeminorm_shift_exp (norm_nonneg _) (norm_nonneg _) hC₀.le
        (CkHolderSpace.norm_embedOfLt_le hα₀ hα₁ (h₀.trans h₁) f) hη0 hη_le hθ1)
  choose C_fn hC_fn_pos hC_fn_le using h_sup
  have h_hol_top : ∃ C_hol : ℝ, 0 < C_hol ∧ ∀ f : CkHolderSpace k₁ α₁ E F,
      (nnHolderNorm α (iteratedFDeriv ℝ k (CkHolderSpace.embedOfLt hα hα₁ h₁ f : E → F)) : ℝ) ≤
        C_hol * ‖CkHolderSpace.embedOfLt hα₀ hα₁ (h₀.trans h₁) f‖ ^ (1 - θ) * ‖f‖ ^ θ := by
    by_cases hα0 : α = 0
    · subst hα0; let kl : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
      refine ⟨2 * C_fn kl, mul_pos two_pos (hC_fn_pos kl), fun f => ?_⟩
      let fk := (CkHolderSpace.embedOfLt hα hα₁ h₁ f).iteratedFDerivBCF k le_rfl
      have hn : (nnHolderNorm 0 (iteratedFDeriv ℝ k
          (CkHolderSpace.embedOfLt hα hα₁ h₁ f : E → F)) : ℝ) ≤ 2 * ‖fk‖ :=
        nnholderNorm_zero_le_two_mul (norm_nonneg fk) (norm_iteratedFDeriv_le_bcf _ le_rfl)
      exact hn.trans ((mul_le_mul_of_nonneg_left (hC_fn_le kl f) two_pos.le).trans_eq (by ring))
    · obtain ⟨C_s, hC_s, hsemi⟩ := topSeminorm_interpolation (E := E) (F := F) hα₀ hα hα₁ h₀ h₁
      refine ⟨C_s, hC_s, fun f => ?_⟩
      have h1 := hsemi f; rw [topSeminorm_of_pos k (pos_iff_ne_zero.mpr hα0)] at h1
      have ht0_le := topSeminorm_le_embedOfLt hα₀ hα₁ (h₀.trans h₁) f
      exact h1.trans (by
        change C_s * topSeminorm k₀ α₀ f ^ (1 - θ) * topSeminorm k₁ α₁ f ^ θ ≤ _
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (topSeminorm_nonneg _ _ _)
            ht0_le (sub_nonneg.mpr hθ1.le)) hC_s.le)
          (Real.rpow_le_rpow (topSeminorm_nonneg _ _ _) (topSeminorm_le_norm f) hθ0.le)
          (Real.rpow_nonneg (topSeminorm_nonneg _ _ _) _)
          (mul_nonneg hC_s.le (Real.rpow_nonneg (norm_nonneg _) _)))
  obtain ⟨C_hol, hC_hol, hhol_bd⟩ := h_hol_top
  refine ⟨(∑ m : Fin (k + 1), C_fn m) + C_hol,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun m _ => (hC_fn_pos m).le) hC_hol, fun f => ?_⟩
  rw [CkHolderSpace.norm_def]
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hC_fn_le m f
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hsum; linarith [hhol_bd f]

/-- **Result 2, `sup`-norm base case:** for orders `(k, α)` and `(k₁, α₁)` with `α, α₁ ≤ 1`
and `0 < k + α < k₁ + α₁`, `‖embedOfLt hα hα₁ h₁ f‖ ≤ C * ‖f.toBCF‖ ^ (1 - θ) * ‖f‖ ^ θ`. -/
theorem norm_interpolation_sup {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k k₁ : ℕ} {α α₁ : ℝ≥0} (hα : α ≤ 1) (hα₁ : α₁ ≤ 1)
    (h₀ : (0 : ℝ) < (k : ℝ) + α) (h₁ : (k : ℝ) + α < (k₁ : ℝ) + α₁) :
    let θ : ℝ := ((k : ℝ) + α) / ((k₁ : ℝ) + α₁)
    ∃ C : ℝ, 0 < C ∧ ∀ f : CkHolderSpace k₁ α₁ E F,
      ‖CkHolderSpace.embedOfLt hα hα₁ h₁ f‖ ≤ C * ‖f.toBCF‖ ^ (1 - θ) * ‖f‖ ^ θ := by
  intro θ
  have h₀' : ((0 : ℕ) : ℝ) + (0 : ℝ≥0) < (k : ℝ) + α := by simpa using h₀
  obtain ⟨C₀, hC₀, hint⟩ := norm_interpolation (E := E) (F := F) zero_le_one hα hα₁ h₀' h₁
  have hθ_eq : θ = (((k : ℝ) + α) - (((0 : ℕ) : ℝ) + (0 : ℝ≥0))) /
      (((k₁ : ℝ) + α₁) - (((0 : ℕ) : ℝ) + (0 : ℝ≥0))) := by simp [θ]
  have hθ1 : θ < 1 := (div_lt_one (h₀.trans h₁)).mpr h₁
  refine ⟨C₀ * 3 ^ (1 - θ), by positivity, fun f => ?_⟩
  let g₀ := CkHolderSpace.embedOfLt zero_le_one hα₁ (h₀'.trans h₁) f
  have h0eq : ∀ h, ‖g₀.iteratedFDerivBCF ((0 : Fin 1) : ℕ) h‖ = ‖f.toBCF‖ := fun h => by
    rw [CkHolderSpace.norm_iteratedFDerivBCF_congr g₀ f rfl (Fin.val_zero _) h (Nat.zero_le k₁),
      ← f.norm_toBCF_eq]
  have hg0_le : ‖g₀‖ ≤ 3 * ‖f.toBCF‖ := by
    rw [CkHolderSpace.norm_def g₀, Fin.sum_univ_one, h0eq]
    have hn : (nnHolderNorm 0 (iteratedFDeriv ℝ 0 (g₀ : E → F)) : ℝ) ≤ 2 * ‖f.toBCF‖ :=
      nnholderNorm_zero_le_two_mul (norm_nonneg f.toBCF) fun x => by
        change ‖iteratedFDeriv ℝ 0 (g₀ : E → F) x‖ ≤ ‖f.toBCF‖
        rw [norm_iteratedFDeriv_zero]; exact f.toBCF.norm_coe_le_norm x
    linarith
  have hrpow : ‖g₀‖ ^ (1 - θ) ≤ 3 ^ (1 - θ) * ‖f.toBCF‖ ^ (1 - θ) := by
    rw [← Real.mul_rpow three_pos.le (norm_nonneg f.toBCF)]
    exact Real.rpow_le_rpow (norm_nonneg _) hg0_le (sub_nonneg.mpr hθ1.le)
  exact (hθ_eq ▸ hint f).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow hC₀.le) (by positivity)).trans_eq (by ring))

end GridAndInterpolation

/-! ### 3. The `ε`-form via Young's inequality -/

section EpsilonForm

/-- Young's-inequality conversion of `C₀ * A ^ (1 - θ) * B ^ θ` into
`ε * B + C₀ ^ (1 / (1 - θ)) * ε ^ (-(θ / (1 - θ))) * A`. -/
theorem rpow_mul_le_eps_add {C₀ A B θ ε : ℝ} (hC₀ : 0 ≤ C₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    C₀ * A ^ (1 - θ) * B ^ θ ≤
      ε * B + C₀ ^ (1 / (1 - θ)) * ε ^ (-(θ / (1 - θ))) * A := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  let p₁ : ℝ := C₀ ^ (1 / (1 - θ)) * ε ^ (-(θ / (1 - θ))) * A; let p₂ : ℝ := ε * B
  have h1 := (by positivity : 0 ≤ p₁); have h2 := (by positivity : 0 ≤ p₂)
  have hmul_eq : p₁ ^ (1 - θ) * p₂ ^ θ = C₀ * A ^ (1 - θ) * B ^ θ := by
    have hε1 : (ε ^ (-(θ / (1 - θ)))) ^ (1 - θ) * ε ^ θ = 1 := by
      rw [← Real.rpow_mul hε.le, ← Real.rpow_add hε,
        show -(θ / (1 - θ)) * (1 - θ) + θ = 0 by field_simp [h1θ.ne']; ring, Real.rpow_zero]
    have hC1 : (C₀ ^ (1 / (1 - θ))) ^ (1 - θ) = C₀ := by
      rw [← Real.rpow_mul hC₀, one_div_mul_cancel h1θ.ne', Real.rpow_one]
    dsimp only [p₁, p₂]
    rw [Real.mul_rpow (by positivity) hA, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hε.le hB, hC1]
    calc C₀ * (ε ^ (-(θ / (1 - θ)))) ^ (1 - θ) * A ^ (1 - θ) * (ε ^ θ * B ^ θ)
        = C₀ * ((ε ^ (-(θ / (1 - θ)))) ^ (1 - θ) * ε ^ θ) * A ^ (1 - θ) * B ^ θ := by ring
      _ = C₀ * A ^ (1 - θ) * B ^ θ := by rw [hε1, mul_one]
  calc C₀ * A ^ (1 - θ) * B ^ θ = p₁ ^ (1 - θ) * p₂ ^ θ := hmul_eq.symm
    _ ≤ (1 - θ) * p₁ + θ * p₂ :=
      Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0.le h1 h2 (by ring)
    _ ≤ p₂ + p₁ := by
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 - θ ≤ 1) h1,
        mul_le_mul_of_nonneg_right hθ1.le h2]
    _ = ε * B + C₀ ^ (1 / (1 - θ)) * ε ^ (-(θ / (1 - θ))) * A := by ring

/-- **Result 3, explicit conversion from any multiplicative constant `C₀ ≥ 0`:** -/
theorem norm_interpolation_eps_of_mul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k₀ k k₁ : ℕ} {α₀ α α₁ : ℝ≥0} (hα₀ : α₀ ≤ 1) (hα : α ≤ 1) (hα₁ : α₁ ≤ 1)
    (h₀ : (k₀ : ℝ) + α₀ < (k : ℝ) + α) (h₁ : (k : ℝ) + α < (k₁ : ℝ) + α₁)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hmul : ∀ f : CkHolderSpace k₁ α₁ E F,
      let θ : ℝ := (((k : ℝ) + α) - ((k₀ : ℝ) + α₀)) / (((k₁ : ℝ) + α₁) - ((k₀ : ℝ) + α₀))
      ‖CkHolderSpace.embedOfLt hα hα₁ h₁ f‖ ≤
        C₀ * ‖CkHolderSpace.embedOfLt hα₀ hα₁ (h₀.trans h₁) f‖ ^ (1 - θ) * ‖f‖ ^ θ)
    {ε : ℝ} (hε : 0 < ε) (f : CkHolderSpace k₁ α₁ E F) :
    let θ : ℝ := (((k : ℝ) + α) - ((k₀ : ℝ) + α₀)) / (((k₁ : ℝ) + α₁) - ((k₀ : ℝ) + α₀))
    ‖CkHolderSpace.embedOfLt hα hα₁ h₁ f‖ ≤
      ε * ‖f‖ +
        C₀ ^ (1 / (1 - θ)) * ε ^ (-(θ / (1 - θ))) *
          ‖CkHolderSpace.embedOfLt hα₀ hα₁ (h₀.trans h₁) f‖ :=
  (hmul f).trans (rpow_mul_le_eps_add hC₀ (norm_nonneg _) (norm_nonneg _)
    (div_pos (sub_pos.mpr h₀) (sub_pos.mpr (h₀.trans h₁)))
    ((div_lt_one (sub_pos.mpr (h₀.trans h₁))).mpr (by linarith)) hε)

/-- **Result 3, `ε`-form (`GilTru`, §6.8, Lemmas 6.32 and 6.35; global whole-space form):** -/
theorem norm_interpolation_eps {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k₀ k k₁ : ℕ} {α₀ α α₁ : ℝ≥0} (hα₀ : α₀ ≤ 1) (hα : α ≤ 1) (hα₁ : α₁ ≤ 1)
    (h₀ : (k₀ : ℝ) + α₀ < (k : ℝ) + α) (h₁ : (k : ℝ) + α < (k₁ : ℝ) + α₁) :
    let θ : ℝ := (((k : ℝ) + α) - ((k₀ : ℝ) + α₀)) / (((k₁ : ℝ) + α₁) - ((k₀ : ℝ) + α₀))
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ f : CkHolderSpace k₁ α₁ E F,
      ‖CkHolderSpace.embedOfLt hα hα₁ h₁ f‖ ≤
        ε * ‖f‖ +
          C * ε ^ (-(θ / (1 - θ))) * ‖CkHolderSpace.embedOfLt hα₀ hα₁ (h₀.trans h₁) f‖ := by
  intro θ
  obtain ⟨C₀, hC₀, hmul⟩ := norm_interpolation (E := E) (F := F) hα₀ hα hα₁ h₀ h₁
  exact ⟨C₀ ^ (1 / (1 - θ)), Real.rpow_pos_of_pos hC₀ _, fun {ε} hε f =>
    norm_interpolation_eps_of_mul hα₀ hα hα₁ h₀ h₁ hC₀.le hmul hε f⟩

/-- **Result 3, Schauder `sup`-norm absorption form (`s₀ = (0, 0)`):** -/
theorem norm_interpolation_eps_sup {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k k₁ : ℕ} {α α₁ : ℝ≥0} (hα : α ≤ 1) (hα₁ : α₁ ≤ 1)
    (h₀ : (0 : ℝ) < (k : ℝ) + α) (h₁ : (k : ℝ) + α < (k₁ : ℝ) + α₁) :
    let θ : ℝ := ((k : ℝ) + α) / ((k₁ : ℝ) + α₁)
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ f : CkHolderSpace k₁ α₁ E F,
      ‖CkHolderSpace.embedOfLt hα hα₁ h₁ f‖ ≤
        ε * ‖f‖ + C * ε ^ (-(θ / (1 - θ))) * ‖f.toBCF‖ := by
  intro θ
  obtain ⟨C₀, hC₀, hmul⟩ := norm_interpolation_sup (E := E) (F := F) hα hα₁ h₀ h₁
  exact ⟨C₀ ^ (1 / (1 - θ)), Real.rpow_pos_of_pos hC₀ _, fun {ε} hε f => (hmul f).trans
    (rpow_mul_le_eps_add hC₀.le (norm_nonneg _) (norm_nonneg _)
      (div_pos h₀ (h₀.trans h₁)) ((div_lt_one (h₀.trans h₁)).mpr h₁) hε)⟩

end EpsilonForm

/-! ### 4. Finite-grid log-convexity and tame product interpolation -/

section GridAndTame

/-- **Result 4(a), finite-grid log-convexity:** uniform constant `C > 0` across all `i < j < l`. -/
theorem norm_interpolation_grid {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (k : Fin (m + 1) → ℕ) (α : Fin (m + 1) → ℝ≥0)
    (hα : ∀ i, α i ≤ 1) (hmono : StrictMono fun i => (k i : ℝ) + α i) :
    ∃ C : ℝ, 0 < C ∧ ∀ {i j l : Fin (m + 1)} (hij : i < j) (hjl : j < l)
      (f : CkHolderSpace (k l) (α l) E F),
      let θ : ℝ := (((k j : ℝ) + α j) - ((k i : ℝ) + α i)) /
        (((k l : ℝ) + α l) - ((k i : ℝ) + α i))
      ‖CkHolderSpace.embedOfLt (hα j) (hα l) (hmono hjl) f‖ ≤
        C * ‖CkHolderSpace.embedOfLt (hα i) (hα l) (hmono (hij.trans hjl)) f‖ ^ (1 - θ) *
          ‖f‖ ^ θ := by
  let C_fn : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℝ := fun i j l =>
    if h : i < j ∧ j < l then
      (norm_interpolation (E := E) (F := F) (hα i) (hα j) (hα l)
        (hmono h.1) (hmono h.2)).choose
    else 1
  let f_sup : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → ℝ := fun p => C_fn p.1 p.2.1 p.2.2
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty f_sup
  have hC : 0 < C := lt_of_lt_of_le (by simp [f_sup, C_fn])
    (Finset.le_sup' f_sup (Finset.mem_univ (0, 0, 0)))
  refine ⟨C, hC, fun {i j l} hij hjl f => ?_⟩
  let c_ijl := (norm_interpolation (E := E) (F := F) (hα i) (hα j) (hα l)
    (hmono hij) (hmono hjl)).choose
  have hmain := (norm_interpolation (E := E) (F := F) (hα i) (hα j) (hα l)
    (hmono hij) (hmono hjl)).choose_spec.2 f
  have hle : c_ijl ≤ C := (show c_ijl = f_sup (i, j, l) by simp [c_ijl, f_sup, C_fn, hij, hjl]) ▸
    Finset.le_sup' f_sup (Finset.mem_univ (i, j, l))
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity))

/-- **Result 4(b), four-order tame product interpolation:** for `α• ≤ 1`, `s₀ ≤ sₐ`, `s₀ ≤ s_b`,
and `sₐ + s_b = s₀ + s₁` (with `embedOfLe` compatibility into `(k₁, α₁)`),
`‖f‖_{sₐ} ‖g‖_{s_b} ≤ C (‖f‖_{s₀} ‖g‖_{s₁} + ‖f‖_{s₁} ‖g‖_{s₀})`. -/
theorem norm_mul_tame_interpolation {E F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {k₀ kₐ k_b k₁ : ℕ} {α₀ αₐ α_b α₁ : ℝ≥0}
    (hα₀ : α₀ ≤ 1) (hαₐ : αₐ ≤ 1) (hα_b : α_b ≤ 1) (hα₁ : α₁ ≤ 1)
    (h₀ₐ : (k₀ : ℝ) + α₀ ≤ (kₐ : ℝ) + αₐ) (h₀b : (k₀ : ℝ) + α₀ ≤ (k_b : ℝ) + α_b)
    (hsum : ((kₐ : ℝ) + αₐ) + ((k_b : ℝ) + α_b) = ((k₀ : ℝ) + α₀) + ((k₁ : ℝ) + α₁))
    (hk₀ : k₀ ≤ k₁) (h01 : k₀ = k₁ → α₀ ≤ α₁) (hkₐ : kₐ ≤ k₁) (ha1 : kₐ = k₁ → αₐ ≤ α₁)
    (hk_b : k_b ≤ k₁) (hb1 : k_b = k₁ → α_b ≤ α₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : CkHolderSpace k₁ α₁ E F₁) (g : CkHolderSpace k₁ α₁ E F₂),
      ‖CkHolderSpace.embedOfLe hkₐ hαₐ ha1 f‖ * ‖CkHolderSpace.embedOfLe hk_b hα_b hb1 g‖ ≤
        C * (‖CkHolderSpace.embedOfLe hk₀ hα₀ h01 f‖ * ‖g‖ +
          ‖f‖ * ‖CkHolderSpace.embedOfLe hk₀ hα₀ h01 g‖) := by
  let s₀ : ℝ := (k₀ : ℝ) + α₀; let sₐ : ℝ := (kₐ : ℝ) + αₐ
  let s_b : ℝ := (k_b : ℝ) + α_b; let s₁ : ℝ := (k₁ : ℝ) + α₁
  by_cases h0a_eq : s₀ = sₐ
  · refine ⟨9, by norm_num, fun f g => ?_⟩
    have hf := CkHolderSpace.norm_embedOfLe_le_three_mul_of_eq hαₐ hα₀ hkₐ ha1 hk₀ h01 h0a_eq.symm f
    have hg := CkHolderSpace.norm_embedOfLe_le hk_b hα_b hb1 g
    have h1 := mul_le_mul hf hg (norm_nonneg _) (by positivity)
    linarith [mul_nonneg (norm_nonneg f) (norm_nonneg (CkHolderSpace.embedOfLe hk₀ hα₀ h01 g))]
  · by_cases h0b_eq : s₀ = s_b
    · refine ⟨9, by norm_num, fun f g => ?_⟩
      have hf := CkHolderSpace.norm_embedOfLe_le hkₐ hαₐ ha1 f
      have hg := CkHolderSpace.norm_embedOfLe_le_three_mul_of_eq
        hα_b hα₀ hk_b hb1 hk₀ h01 h0b_eq.symm g
      have h1 := mul_le_mul hf hg (norm_nonneg _) (by positivity)
      linarith [mul_nonneg (norm_nonneg (CkHolderSpace.embedOfLe hk₀ hα₀ h01 f)) (norm_nonneg g)]
    · have h0a_lt : s₀ < sₐ := lt_of_le_of_ne h₀ₐ h0a_eq
      have h0b_lt : s₀ < s_b := lt_of_le_of_ne h₀b h0b_eq
      have ha1_lt := (by linarith : sₐ < s₁); have hb1_lt := (by linarith : s_b < s₁)
      obtain ⟨Cₐ, hCₐ, hintₐ⟩ := norm_interpolation (E := E) (F := F₁) hα₀ hαₐ hα₁ h0a_lt ha1_lt
      obtain ⟨C_b, hC_b, hint_b⟩ := norm_interpolation (E := E) (F := F₂) hα₀ hα_b hα₁ h0b_lt hb1_lt
      let θₐ : ℝ := (sₐ - s₀) / (s₁ - s₀); let θ_b : ℝ := (s_b - s₀) / (s₁ - s₀)
      have hden : 0 < s₁ - s₀ := by linarith
      have hθa_pos : 0 < θₐ := div_pos (sub_pos.mpr h0a_lt) hden
      have hθ_sum : θₐ + θ_b = 1 := by
        dsimp [θₐ, θ_b]; rw [← add_div, div_eq_one_iff_eq hden.ne']; linarith
      have h1θa := (by linarith : 1 - θₐ = θ_b); have h1θb := (by linarith : 1 - θ_b = θₐ)
      refine ⟨Cₐ * C_b, mul_pos hCₐ hC_b, fun f g => ?_⟩
      let f₀ := CkHolderSpace.embedOfLe hk₀ hα₀ h01 f
      let g₀ := CkHolderSpace.embedOfLe hk₀ hα₀ h01 g
      let fₐ := CkHolderSpace.embedOfLe hkₐ hαₐ ha1 f
      let g_b := CkHolderSpace.embedOfLe hk_b hα_b hb1 g
      have hbf : ‖fₐ‖ ≤ Cₐ * ‖f₀‖ ^ (1 - θₐ) * ‖f‖ ^ θₐ := by
        simpa only [show CkHolderSpace.embedOfLt hαₐ hα₁ ha1_lt f = fₐ from
            CkHolderSpace.ext fun _ => rfl,
          show CkHolderSpace.embedOfLt hα₀ hα₁ (h0a_lt.trans ha1_lt) f = f₀ from
            CkHolderSpace.ext fun _ => rfl] using hintₐ f
      have hbg : ‖g_b‖ ≤ C_b * ‖g₀‖ ^ (1 - θ_b) * ‖g‖ ^ θ_b := by
        simpa only [show CkHolderSpace.embedOfLt hα_b hα₁ hb1_lt g = g_b from
            CkHolderSpace.ext fun _ => rfl,
          show CkHolderSpace.embedOfLt hα₀ hα₁ (h0b_lt.trans hb1_lt) g = g₀ from
            CkHolderSpace.ext fun _ => rfl] using hint_b g
      let A := ‖f₀‖ * ‖g‖; let B := ‖f‖ * ‖g₀‖
      have hprod : ‖fₐ‖ * ‖g_b‖ ≤ (Cₐ * C_b) * (A ^ (1 - θₐ) * B ^ θₐ) := by
        calc ‖fₐ‖ * ‖g_b‖ ≤
              (Cₐ * ‖f₀‖ ^ (1 - θₐ) * ‖f‖ ^ θₐ) * (C_b * ‖g₀‖ ^ (1 - θ_b) * ‖g‖ ^ θ_b) :=
            mul_le_mul hbf hbg (norm_nonneg _) (by positivity)
          _ = (Cₐ * C_b) * ((‖f₀‖ ^ (1 - θₐ) * ‖g‖ ^ (1 - θₐ)) * (‖f‖ ^ θₐ * ‖g₀‖ ^ θₐ)) := by
            rw [h1θb, ← h1θa]; ring
          _ = (Cₐ * C_b) * (A ^ (1 - θₐ) * B ^ θₐ) := by
            rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg g),
              ← Real.mul_rpow (norm_nonneg f) (norm_nonneg _)]
      have hθb_pos : 0 < θ_b := div_pos (sub_pos.mpr h0b_lt) hden
      have hamgm := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - θₐ)
        hθa_pos.le (by positivity) (by positivity) (by ring : (1 - θₐ) + θₐ = 1) (p₁ := A) (p₂ := B)
      have hle1 : (1 - θₐ) * A ≤ 1 * A := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hle2 : θₐ * B ≤ 1 * B := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact hprod.trans (mul_le_mul_of_nonneg_left (hamgm.trans (by linarith))
        (mul_pos hCₐ hC_b).le)

/-- **Result 4(b), strict corollary (`s₀ < sₐ` and `s₀ < s_b`):** stated directly with
`CkHolderSpace.embedOfLt`, requiring no separate integer compatibility hypotheses. -/
theorem norm_mul_tame_interpolation_strict {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {k₀ kₐ k_b k₁ : ℕ} {α₀ αₐ α_b α₁ : ℝ≥0}
    (hα₀ : α₀ ≤ 1) (hαₐ : αₐ ≤ 1) (hα_b : α_b ≤ 1) (hα₁ : α₁ ≤ 1)
    (h₀ₐ : (k₀ : ℝ) + α₀ < (kₐ : ℝ) + αₐ) (h₀b : (k₀ : ℝ) + α₀ < (k_b : ℝ) + α_b)
    (hsum : ((kₐ : ℝ) + αₐ) + ((k_b : ℝ) + α_b) = ((k₀ : ℝ) + α₀) + ((k₁ : ℝ) + α₁))
    (h₀₁ : (k₀ : ℝ) + α₀ < (k₁ : ℝ) + α₁)
    (hₐ₁ : (kₐ : ℝ) + αₐ < (k₁ : ℝ) + α₁)
    (hb₁ : (k_b : ℝ) + α_b < (k₁ : ℝ) + α₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : CkHolderSpace k₁ α₁ E F₁) (g : CkHolderSpace k₁ α₁ E F₂),
      ‖CkHolderSpace.embedOfLt hαₐ hα₁ hₐ₁ f‖ * ‖CkHolderSpace.embedOfLt hα_b hα₁ hb₁ g‖ ≤
        C * (‖CkHolderSpace.embedOfLt hα₀ hα₁ h₀₁ f‖ * ‖g‖ +
          ‖f‖ * ‖CkHolderSpace.embedOfLt hα₀ hα₁ h₀₁ g‖) :=
  norm_mul_tame_interpolation (E := E) (F₁ := F₁) (F₂ := F₂)
    hα₀ hαₐ hα_b hα₁ h₀ₐ.le h₀b.le hsum (le_of_order_lt hα₁ h₀₁).1 (le_of_order_lt hα₁ h₀₁).2
    (le_of_order_lt hα₁ hₐ₁).1 (le_of_order_lt hα₁ hₐ₁).2
    (le_of_order_lt hα₁ hb₁).1 (le_of_order_lt hα₁ hb₁).2

/-- **Result 4(b), additive pair-sum corollary:** when `α₀ + βₐ + β_b ≤ 1` (no carry past `1`),
pair addition gives valid `CkHolderSpace` orders directly. -/
theorem norm_mul_tame_interpolation_add {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (k₀ a b : ℕ) {α₀ βₐ β_b : ℝ≥0} (hβ : α₀ + βₐ + β_b ≤ 1)
    (hk₀ : k₀ ≤ k₀ + a + b) (hkₐ : k₀ + a ≤ k₀ + a + b) (hk_b : k₀ + b ≤ k₀ + a + b)
    (h01 : α₀ ≤ α₀ + βₐ + β_b) (ha1 : α₀ + βₐ ≤ α₀ + βₐ + β_b)
    (hb1 : α₀ + β_b ≤ α₀ + βₐ + β_b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : CkHolderSpace (k₀ + a + b) (α₀ + βₐ + β_b) E F₁)
        (g : CkHolderSpace (k₀ + a + b) (α₀ + βₐ + β_b) E F₂),
      ‖CkHolderSpace.embedOfLe hkₐ (ha1.trans hβ) (fun _ => ha1) f‖ *
        ‖CkHolderSpace.embedOfLe hk_b (hb1.trans hβ) (fun _ => hb1) g‖ ≤
        C * (‖CkHolderSpace.embedOfLe hk₀ (h01.trans hβ) (fun _ => h01) f‖ * ‖g‖ +
          ‖f‖ * ‖CkHolderSpace.embedOfLe hk₀ (h01.trans hβ) (fun _ => h01) g‖) :=
  norm_mul_tame_interpolation (E := E) (F₁ := F₁) (F₂ := F₂)
    (h01.trans hβ) (ha1.trans hβ) (hb1.trans hβ) hβ
    (by push_cast; linarith [βₐ.coe_nonneg]) (by push_cast; linarith [β_b.coe_nonneg])
    (by push_cast; ring) hk₀ (fun _ => h01) hkₐ (fun _ => ha1) hk_b (fun _ => hb1)

end GridAndTame

end

end AnalysisBase.Holder
