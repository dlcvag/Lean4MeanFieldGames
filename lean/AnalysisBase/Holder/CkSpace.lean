/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Holder

/-!
# Higher-order Hölder spaces `C^{k,α}`

Formalization of the global Hölder spaces `C^{k,α}(E, F)` for `k : ℕ` and `α : ℝ≥0` on a real
normed space `E` with values in a real normed space `F`, following L. C. Evans, *Partial
Differential Equations*, 2nd ed., §5.1 (pp. 254–255) and D. Gilbarg and N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order*, §4.1.

The unbundled predicate `AnalysisBase.Holder.MemCkHolder k α f` requires `ContDiff ℝ k f`, global
boundedness of `iteratedFDeriv ℝ m f` for every `m ≤ k`, and `MemHolder α (iteratedFDeriv ℝ k f)`.
Together with the bundled Banach space `AnalysisBase.Holder.CkHolderSpace k α E F` (equipped with
the Evans §5.1 sum norm `‖f‖ = (∑ m ≤ k, ‖D^m f‖_∞) + [D^k f]_{C^{0,α}}`), this provides a
single shared foundation for downstream jet product estimates (such as `PHO-HOLDER-JET-PRODUCT`).

## Main declarations

* `AnalysisBase.Holder.MemCkHolder`: unbundled `C^{k,α}` membership predicate and gradient-shift /
  descent helpers.
* `AnalysisBase.Holder.CkHolderSpace`: Banach space `C^{k,α}(E, F)` with Evans §5.1 sum norm.
* `AnalysisBase.Holder.CkHolderSpace.fderivL`, `directionalDerivL`, `postCompL`, `valueCLM`:
  continuous linear operators.
* `AnalysisBase.Holder.CkHolderSpace.embedOfLe`, `embed`: continuous inclusions
  `C^{k,α} →L[ℝ] C^{j,β}` for `j + β ≤ k + α`.
* `AnalysisBase.Holder.CkHolderSpace.of_tendsto_of_norm_le`, `of_tendstoUniformly_of_norm_le`,
  `exists_subseq_tendstoUniformlyOn_of_norm_le`: uniform/pointwise limit closure and Arzelà–Ascoli
  compactness for `0 < α` on finite-dimensional spaces.
* `AnalysisBase.Holder.CkHolderSpace.compBilinear`, `mul`: continuous bilinear pairing and product.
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

private theorem nnHolderNorm_comp_lie {α : ℝ≥0} {X Y Z : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Y ≃ₗᵢ[ℝ] Z) (g : X → Y) : nnHolderNorm α (e ∘ g) = nnHolderNorm α g := by
  simp only [nnHolderNorm, eHolderNorm, holderWith_comp_lie]

private theorem memHolder_comp_lie {α : ℝ≥0} {X Y Z : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Y ≃ₗᵢ[ℝ] Z) (g : X → Y) : MemHolder α (e ∘ g) ↔ MemHolder α g := by
  simp only [← eHolderNorm_lt_top, eHolderNorm, holderWith_comp_lie]

private theorem tendstoUniformlyOn_of_equicontinuous {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K : Set X} (hK : IsCompact K) {F : ℕ → X → Y} {f : X → Y}
    (heq : UniformEquicontinuous F) (hf : ContinuousOn f K)
    (htend : ∀ x ∈ K, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    TendstoUniformlyOn F f atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hFδ⟩ := Metric.uniformEquicontinuous_iff.mp heq (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hfδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf) (ε / 3) (by positivity)
  obtain ⟨t, htK, htfin, htsub⟩ := hK.elim_finite_subcover_image (b := K)
    (fun _ _ => isOpen_ball)
    (fun x hx => Set.mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (lt_min hδ₁ hδ₂)⟩)
  let ft := htfin.toFinset
  have hev : ∀ᶠ n in atTop, ∀ c ∈ ft, dist (f c) (F n c) < ε / 3 := by
    rw [eventually_all_finset]
    intro c hc
    filter_upwards [htend c (htK (htfin.mem_toFinset.mp hc))
      (Metric.ball_mem_nhds (f c) (show 0 < ε / 3 by positivity))] with n hn
    simpa [Metric.mem_ball, dist_comm] using hn
  filter_upwards [hev] with n hn x hxK
  obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (htsub hxK)
  have hdist : dist x c < min δ₁ δ₂ := by simpa [Metric.mem_ball] using hxc
  have h1 := hfδ x hxK c (htK hct) (lt_of_lt_of_le hdist (min_le_right _ _))
  have h2 := hn c (htfin.mem_toFinset.mpr hct)
  have h3 : dist (F n c) (F n x) < ε / 3 := by
    rw [dist_comm]; exact hFδ x c (lt_of_lt_of_le hdist (min_le_left _ _)) n
  linarith [dist_triangle4 (f x) (f c) (F n c) (F n x)]

end Helpers
section MemCkHolder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Unbundled `C^{k,α}` membership predicate: `f` is `C^k`, all iterated Fréchet derivatives up
to order `k` are globally bounded, and `iteratedFDeriv ℝ k f` is globally `α`-Hölder. -/
structure MemCkHolder (k : ℕ) (α : ℝ≥0) (f : E → F) : Prop where
  contDiff : ContDiff ℝ k f
  bounded : ∀ m ≤ k, ∃ C : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ m f x‖ ≤ C
  holder : MemHolder α (iteratedFDeriv ℝ k f)

/-- Construct `MemCkHolder k α f` from explicit derivative bounds and a `HolderWith` witness. -/
theorem MemCkHolder.of_bounds {k : ℕ} {α C : ℝ≥0} {f : E → F}
    (hf : ContDiff ℝ k f) (M : ℕ → ℝ)
    (hbound : ∀ m ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ m f x‖ ≤ M m)
    (hhol : HolderWith C α (iteratedFDeriv ℝ k f)) : MemCkHolder k α f :=
  ⟨hf, fun m hm => ⟨M m, hbound m hm⟩, hhol.memHolder⟩

/-- Characterization of `MemCkHolder 0 α f`. -/
theorem memCkHolder_zero_iff {α : ℝ≥0} {f : E → F} :
    MemCkHolder 0 α f ↔ Continuous f ∧ (∃ C : ℝ, ∀ x : E, ‖f x‖ ≤ C) ∧ MemHolder α f := by
  constructor
  · rintro ⟨hc, hbdd, hhol⟩
    rcases hbdd 0 le_rfl with ⟨C, hC⟩
    refine ⟨hc.continuous, ⟨C, fun x => by simpa only [norm_iteratedFDeriv_zero] using hC x⟩, ?_⟩
    rw [iteratedFDeriv_zero_eq_comp] at hhol
    exact (memHolder_comp_lie (continuousMultilinearCurryFin0 ℝ E F).symm f).mp hhol
  · rintro ⟨hc, ⟨C, hC⟩, hhol⟩
    refine ⟨contDiff_zero.mpr hc, fun m hm => ?_, ?_⟩
    · rw [Nat.le_zero.mp hm]
      exact ⟨C, fun x => by simpa only [norm_iteratedFDeriv_zero] using hC x⟩
    · rw [iteratedFDeriv_zero_eq_comp]
      exact (memHolder_comp_lie (continuousMultilinearCurryFin0 ℝ E F).symm f).mpr hhol

/-- Differentiating a `C^{k+1,α}` function shifts order to `C^{k,α}`. -/
theorem MemCkHolder.fderiv {k : ℕ} {α : ℝ≥0} {f : E → F} (hf : MemCkHolder (k + 1) α f) :
    MemCkHolder k α (_root_.fderiv ℝ f) := by
  refine ⟨hf.contDiff.fderiv_right (by norm_cast), fun m hm => ?_, ?_⟩
  · rcases hf.bounded (m + 1) (Nat.succ_le_succ hm) with ⟨C, hC⟩
    exact ⟨C, fun x => by simpa only [norm_iteratedFDeriv_fderiv] using hC x⟩
  · have heq : iteratedFDeriv ℝ (k + 1) f = (continuousMultilinearCurryRightEquiv' ℝ k E F).symm ∘
        iteratedFDeriv ℝ k (_root_.fderiv ℝ f) := by
      ext x v
      exact congrArg (fun T => T v) (iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := f) (n := k))
    have hhol := hf.holder; rwa [heq, memHolder_comp_lie] at hhol

/-- Gradient shift: a bounded differentiable function with `fderiv ℝ f` in `C^{k,α}` lies in
`C^{k+1,α}`. -/
theorem MemCkHolder.of_fderiv {k : ℕ} {α : ℝ≥0} {f : E → F}
    (hdiff : Differentiable ℝ f) (hbdd : ∃ C : ℝ, ∀ x : E, ‖f x‖ ≤ C)
    (hdf : MemCkHolder k α (_root_.fderiv ℝ f)) : MemCkHolder (k + 1) α f := by
  have hcd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f := by
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = ((k : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    exact ⟨hdiff, fun h => absurd h (by simp), hdf.contDiff⟩
  refine ⟨hcd, fun m hm => ?_, ?_⟩
  · cases m with
    | zero =>
      rcases hbdd with ⟨C, hC⟩
      exact ⟨C, fun x => by simpa only [norm_iteratedFDeriv_zero] using hC x⟩
    | succ m' =>
      rcases hdf.bounded m' (Nat.le_of_succ_le_succ hm) with ⟨C, hC⟩
      exact ⟨C, fun x => by simpa only [norm_iteratedFDeriv_fderiv] using hC x⟩
  · have heq : iteratedFDeriv ℝ (k + 1) f = (continuousMultilinearCurryRightEquiv' ℝ k E F).symm ∘
        iteratedFDeriv ℝ k (_root_.fderiv ℝ f) := by
      ext x v
      exact congrArg (fun T => T v) (iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := f) (n := k))
    rw [heq, memHolder_comp_lie]; exact hdf.holder

/-- Equivalence `MemCkHolder (k + 1) α f` iff `f` is bounded, differentiable, and `fderiv ℝ f`
satisfies `MemCkHolder k α`. -/
theorem memCkHolder_succ_iff {k : ℕ} {α : ℝ≥0} {f : E → F} :
    MemCkHolder (k + 1) α f ↔
      Differentiable ℝ f ∧ (∃ C : ℝ, ∀ x : E, ‖f x‖ ≤ C) ∧ MemCkHolder k α (_root_.fderiv ℝ f) :=
  ⟨fun h => ⟨h.contDiff.differentiable (by simp),
    let ⟨C, hC⟩ := h.bounded 0 (Nat.zero_le _)
    ⟨C, fun x => by simpa only [norm_iteratedFDeriv_zero] using hC x⟩, h.fderiv⟩,
   fun ⟨hd, hb, hdf⟩ => MemCkHolder.of_fderiv hd hb hdf⟩

/-- Descent bound: boundedness of `D^m f` and `D^{m+1} f` gives `β`-Hölder continuity of `D^m f`
for every `0 ≤ β ≤ 1`. -/
theorem holderWith_iteratedFDeriv_of_lt {k m : ℕ} {β : ℝ≥0} {f : E → F} (hβ : β ≤ 1)
    (hf : ContDiff ℝ k f) (hm : m < k) {M₀ M₁ : ℝ}
    (hM₀ : ∀ x : E, ‖iteratedFDeriv ℝ m f x‖ ≤ M₀)
    (hM₁ : ∀ x : E, ‖iteratedFDeriv ℝ (m + 1) f x‖ ≤ M₁) :
    HolderWith (Real.toNNReal (max M₁ (2 * M₀))) β (iteratedFDeriv ℝ m f) := by
  have hMmax : 0 ≤ max M₁ (2 * M₀) := le_trans ((norm_nonneg _).trans (hM₁ 0)) (le_max_left _ _)
  have hlip : LipschitzWith (Real.toNNReal (max M₁ (2 * M₀))) (iteratedFDeriv ℝ m f) := by
    refine lipschitzWith_of_nnnorm_fderiv_le
      (hf.differentiable_iteratedFDeriv (by exact_mod_cast hm)) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_fderiv_iteratedFDeriv, Real.coe_toNNReal _ hMmax]
    exact (hM₁ x).trans (le_max_left _ _)
  refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
  by_cases hd : dist x y ≤ 1
  · have h1 : dist x y ^ (1 : ℝ) ≤ dist x y ^ (β : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd β.coe_nonneg (NNReal.coe_le_coe.mpr hβ)
    rw [Real.rpow_one] at h1
    exact (hlip.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left h1 NNReal.zero_le_coe)
  · have hpow : (1 : ℝ) ≤ dist x y ^ (β : ℝ) := Real.one_le_rpow (lt_of_not_ge hd).le β.coe_nonneg
    have htri : dist (iteratedFDeriv ℝ m f x) (iteratedFDeriv ℝ m f y) ≤ 2 * M₀ := by
      rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith [hM₀ x, hM₀ y])
    have hC : 2 * M₀ ≤ ((Real.toNNReal (max M₁ (2 * M₀)) : ℝ≥0) : ℝ) := by
      rw [Real.coe_toNNReal _ hMmax]; exact le_max_right _ _
    exact (htri.trans hC).trans (le_mul_of_one_le_right NNReal.zero_le_coe hpow)

/-- Zero satisfies `MemCkHolder k α`. -/
theorem MemCkHolder.zero (k : ℕ) (α : ℝ≥0) : MemCkHolder k α (0 : E → F) := by
  refine ⟨contDiff_zero_fun, fun m _ => ⟨0, fun x => by simp⟩, ?_⟩
  rw [show iteratedFDeriv ℝ k (0 : E → F) = 0 by ext x; simp]; exact ⟨0, fun x y => by simp⟩

/-- Constant functions satisfy `MemCkHolder k α`. -/
theorem MemCkHolder.const (k : ℕ) (α : ℝ≥0) (c : F) : MemCkHolder k α (fun _ : E => c) := by
  refine ⟨contDiff_const, fun m _ => ⟨‖c‖, fun x => ?_⟩, ?_⟩
  · cases m with
    | zero => rw [norm_iteratedFDeriv_zero]
    | succ m' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m')]; simp [norm_nonneg]
  · cases k with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp]
      exact (memHolder_comp_lie (continuousMultilinearCurryFin0 ℝ E F).symm _).mpr
        ⟨0, fun x y => by simp⟩
    | succ k' =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]; exact ⟨0, fun x y => by simp⟩

/-- `MemCkHolder k α` is closed under addition. -/
theorem MemCkHolder.add {k : ℕ} {α : ℝ≥0} {f g : E → F}
    (hf : MemCkHolder k α f) (hg : MemCkHolder k α g) : MemCkHolder k α (f + g) := by
  refine ⟨hf.contDiff.add hg.contDiff, fun m hm => ?_, ?_⟩
  · rcases hf.bounded m hm with ⟨C₁, hC₁⟩; rcases hg.bounded m hm with ⟨C₂, hC₂⟩
    have hm_le : (m : WithTop ℕ∞) ≤ k := by exact_mod_cast hm
    refine ⟨C₁ + C₂, fun x => ?_⟩
    rw [iteratedFDeriv_add (hf.contDiff.of_le hm_le) (hg.contDiff.of_le hm_le)]
    exact (norm_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))
  · rw [iteratedFDeriv_add hf.contDiff hg.contDiff]; exact hf.holder.add hg.holder

/-- `MemCkHolder k α` is closed under negation. -/
theorem MemCkHolder.neg {k : ℕ} {α : ℝ≥0} {f : E → F} (hf : MemCkHolder k α f) :
    MemCkHolder k α (-f) := by
  refine ⟨hf.contDiff.neg, fun m hm => ?_, ?_⟩
  · rcases hf.bounded m hm with ⟨C, hC⟩
    exact ⟨C, fun x => by rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]; exact hC x⟩
  · rw [iteratedFDeriv_neg]; simpa only [neg_one_smul] using hf.holder.smul (c := (-1 : ℝ))

/-- `MemCkHolder k α` is closed under subtraction. -/
theorem MemCkHolder.sub {k : ℕ} {α : ℝ≥0} {f g : E → F}
    (hf : MemCkHolder k α f) (hg : MemCkHolder k α g) : MemCkHolder k α (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- `MemCkHolder k α` is closed under scalar multiplication. -/
theorem MemCkHolder.smul {k : ℕ} {α : ℝ≥0} (c : ℝ) {f : E → F} (hf : MemCkHolder k α f) :
    MemCkHolder k α (c • f) := by
  refine ⟨hf.contDiff.const_smul c, fun m hm => ?_, ?_⟩
  · rcases hf.bounded m hm with ⟨C, hC⟩
    refine ⟨‖c‖ * C, fun x => ?_⟩
    rw [iteratedFDeriv_const_smul_apply ((hf.contDiff.of_le (by exact_mod_cast hm)).contDiffAt),
      norm_smul]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)
  · have heq : iteratedFDeriv ℝ k (c • f) = c • iteratedFDeriv ℝ k f := by
      ext x v; exact congrFun (congrArg DFunLike.coe
        (iteratedFDeriv_const_smul_apply hf.contDiff.contDiffAt)) v
    rw [heq]; exact hf.holder.smul (c := c)

end MemCkHolder
section CkHolderSpaceDef

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Global `C^{k,α}` space of bounded `k`-times continuously differentiable functions `E → F`
with globally bounded derivatives up to order `k` and globally `α`-Hölder `k`-th derivative,
equipped with the Evans §5.1 norm `∑_{m ≤ k} ‖D^m f‖_∞ + [D^k f]_{C^{0,α}}`. -/
structure CkHolderSpace (k : ℕ) (α : ℝ≥0) (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] where
  toFun : E → F
  memCkHolder : MemCkHolder k α toFun

namespace CkHolderSpace

instance {k : ℕ} {α : ℝ≥0} : FunLike (CkHolderSpace k α E F) E F where
  coe := CkHolderSpace.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `CkHolderSpace k α E F`. -/
@[ext]
theorem ext {k : ℕ} {α : ℝ≥0} {f g : CkHolderSpace k α E F} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The `m`-th iterated derivative (`m ≤ k`) as a bounded continuous function. -/
def iteratedFDerivBCF {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) (m : ℕ) (hm : m ≤ k) :
    E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F :=
  let hbdd := f.memCkHolder.bounded m hm
  BoundedContinuousFunction.ofNormedAddCommGroup (iteratedFDeriv ℝ m f)
    (f.memCkHolder.contDiff.continuous_iteratedFDeriv (by exact_mod_cast hm))
    (max hbdd.choose 0) fun x => (hbdd.choose_spec x).trans (le_max_left _ _)

@[simp] theorem iteratedFDerivBCF_apply {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F)
    (m : ℕ) (hm : m ≤ k) (x : E) : f.iteratedFDerivBCF m hm x = iteratedFDeriv ℝ m f x := rfl

/-- Underlying bounded continuous function `E →ᵇ F` of an element of `CkHolderSpace`. -/
def toBCF {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) : E →ᵇ F :=
  let hbdd := f.memCkHolder.bounded 0 (Nat.zero_le k)
  BoundedContinuousFunction.ofNormedAddCommGroup f f.memCkHolder.contDiff.continuous
    (max hbdd.choose 0) fun x =>
      have h0 : ‖(f : E → F) x‖ ≤ hbdd.choose := by
        have hx := hbdd.choose_spec x; rw [norm_iteratedFDeriv_zero] at hx; exact hx
      le_trans h0 (le_max_left _ _)

@[simp] theorem toBCF_apply {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) (x : E) :
    f.toBCF x = f x := rfl

theorem norm_toBCF_eq {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) :
    ‖f.toBCF‖ = ‖f.iteratedFDerivBCF 0 (Nat.zero_le k)‖ := by
  apply le_antisymm <;> refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
  · rw [toBCF_apply, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f) (x := x)]
    exact (f.iteratedFDerivBCF 0 (Nat.zero_le k)).norm_coe_le_norm x
  · rw [iteratedFDerivBCF_apply, norm_iteratedFDeriv_zero]; exact f.toBCF.norm_coe_le_norm x

private theorem iteratedFDerivBCF_memHolder {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) :
    MemHolder α (f.iteratedFDerivBCF k le_rfl : E → _) := by
  rw [show (f.iteratedFDerivBCF k le_rfl : E → _) = iteratedFDeriv ℝ k (f : E → F) from
    funext (f.iteratedFDerivBCF_apply k le_rfl)]
  exact f.memCkHolder.holder

/-- Top `k`-th derivative as a bundled `HolderSpace α`. -/
def iteratedFDerivHolder {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) :
    HolderSpace α E (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F) :=
  holderSpace_ofBCF (f.iteratedFDerivBCF k le_rfl) (iteratedFDerivBCF_memHolder f)

instance {k : ℕ} {α : ℝ≥0} : Zero (CkHolderSpace k α E F) := ⟨⟨0, MemCkHolder.zero k α⟩⟩
instance {k : ℕ} {α : ℝ≥0} : Add (CkHolderSpace k α E F) :=
  ⟨fun f g => ⟨f + g, f.memCkHolder.add g.memCkHolder⟩⟩
instance {k : ℕ} {α : ℝ≥0} : Neg (CkHolderSpace k α E F) := ⟨fun f => ⟨-f, f.memCkHolder.neg⟩⟩
instance {k : ℕ} {α : ℝ≥0} : Sub (CkHolderSpace k α E F) :=
  ⟨fun f g => ⟨f - g, f.memCkHolder.sub g.memCkHolder⟩⟩
instance {k : ℕ} {α : ℝ≥0} : SMul ℝ (CkHolderSpace k α E F) :=
  ⟨fun c f => ⟨c • (f : E → F), f.memCkHolder.smul c⟩⟩

@[simp] theorem coe_zero {k : ℕ} {α : ℝ≥0} : ((0 : CkHolderSpace k α E F) : E → F) = 0 := rfl
@[simp] theorem coe_add {k : ℕ} {α : ℝ≥0} (f g : CkHolderSpace k α E F) :
    ((f + g : CkHolderSpace k α E F) : E → F) = f + g := rfl
@[simp] theorem coe_neg {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) :
    ((-f : CkHolderSpace k α E F) : E → F) = -f := rfl
@[simp] theorem coe_sub {k : ℕ} {α : ℝ≥0} (f g : CkHolderSpace k α E F) :
    ((f - g : CkHolderSpace k α E F) : E → F) = f - g := rfl
@[simp] theorem coe_smul {k : ℕ} {α : ℝ≥0} (c : ℝ) (f : CkHolderSpace k α E F) :
    ((c • f : CkHolderSpace k α E F) : E → F) = c • f := rfl

instance {k : ℕ} {α : ℝ≥0} : AddCommGroup (CkHolderSpace k α E F) where
  add_assoc a b c := ext fun x => add_assoc (a x) (b x) (c x)
  zero_add a := ext fun x => zero_add (a x)
  add_zero a := ext fun x => add_zero (a x)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := ext fun x => neg_add_cancel (a x)
  add_comm a b := ext fun x => add_comm (a x) (b x)
  sub_eq_add_neg a b := ext fun x => sub_eq_add_neg (a x) (b x)

instance {k : ℕ} {α : ℝ≥0} : Module ℝ (CkHolderSpace k α E F) where
  one_smul a := ext fun x => one_smul ℝ (a x)
  mul_smul c d a := ext fun x => mul_smul c d (a x)
  smul_zero c := ext fun _ => smul_zero c
  smul_add c a b := ext fun x => smul_add c (a x) (b x)
  add_smul c d a := ext fun x => add_smul c d (a x)
  zero_smul a := ext fun x => zero_smul ℝ (a x)

/-- Evans §5.1 norm on `C^{k,α}`: sum of `‖D^m f‖_∞` over `m ≤ k` plus `[D^k f]_{C^{0,α}}`. -/
instance {k : ℕ} {α : ℝ≥0} : Norm (CkHolderSpace k α E F) where
  norm f := (∑ m : Fin (k + 1), ‖f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖) +
    (nnHolderNorm α (iteratedFDeriv ℝ k f) : ℝ)

private theorem norm_core {k : ℕ} {α : ℝ≥0} : NormedSpace.Core ℝ (CkHolderSpace k α E F) where
  norm_nonneg f := add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) NNReal.zero_le_coe
  norm_smul c f := by
    have hs (m : Fin (k + 1)) : ‖(c • f).iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ =
        ‖c‖ * ‖f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ := by
      have hm_cd : ContDiff ℝ m.1 (f : E → F) :=
        f.memCkHolder.contDiff.of_le (by exact_mod_cast (Nat.lt_succ_iff.mp m.2))
      have heq : (c • f).iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2) =
          c • f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2) := by
        ext x v
        rw [BoundedContinuousFunction.smul_apply, iteratedFDerivBCF_apply, iteratedFDerivBCF_apply,
          smul_apply, coe_smul]
        exact congrArg (fun T => T v)
          (iteratedFDeriv_const_smul_apply (a := c) hm_cd.contDiffAt)
      rw [heq, norm_smul]
    have hf_cd : ContDiff ℝ k (f : E → F) := f.memCkHolder.contDiff
    have hk : iteratedFDeriv ℝ k (c • (f : E → F)) = c • iteratedFDeriv ℝ k (f : E → F) := by
      ext x v
      exact congrArg (fun T => T v)
        (iteratedFDeriv_const_smul_apply (a := c) hf_cd.contDiffAt)
    have hhol_f : MemHolder α (iteratedFDeriv ℝ k (f : E → F)) := f.memCkHolder.holder
    have hhol : (nnHolderNorm α (iteratedFDeriv ℝ k (c • f : CkHolderSpace k α E F)) : ℝ) =
        ‖c‖ * (nnHolderNorm α (iteratedFDeriv ℝ k f) : ℝ) := by
      change (nnHolderNorm α (iteratedFDeriv ℝ k (c • (f : E → F))) : ℝ) = _
      rw [hk, hhol_f.nnHolderNorm_smul c]; simp [NNReal.coe_mul, coe_nnnorm]
    change (∑ m : Fin (k + 1), ‖(c • f).iteratedFDerivBCF m.1 _‖) + _ =
      ‖c‖ * ((∑ m : Fin (k + 1), ‖f.iteratedFDerivBCF m.1 _‖) + _)
    simp_rw [hs]; rw [← Finset.mul_sum, hhol, mul_add]
  norm_triangle f g := by
    have hb (m : Fin (k + 1)) : ‖(f + g).iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ ≤
        ‖f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ +
          ‖g.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ := by
      have hm_le : (m.1 : WithTop ℕ∞) ≤ k := by exact_mod_cast (Nat.lt_succ_iff.mp m.2)
      have hf_m : ContDiff ℝ m.1 (f : E → F) := f.memCkHolder.contDiff.of_le hm_le
      have hg_m : ContDiff ℝ m.1 (g : E → F) := g.memCkHolder.contDiff.of_le hm_le
      have heq : (f + g).iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2) =
          f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2) +
            g.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2) := by
        ext x v
        rw [BoundedContinuousFunction.add_apply, iteratedFDerivBCF_apply, iteratedFDerivBCF_apply,
          iteratedFDerivBCF_apply, add_apply, coe_add, iteratedFDeriv_add hf_m hg_m, Pi.add_apply]
        rfl
      rw [heq]; exact norm_add_le _ _
    have hhol : (nnHolderNorm α (iteratedFDeriv ℝ k (f + g : CkHolderSpace k α E F)) : ℝ) ≤
        (nnHolderNorm α (iteratedFDeriv ℝ k f) : ℝ) +
          (nnHolderNorm α (iteratedFDeriv ℝ k g) : ℝ) := by
      have hf_cd : ContDiff ℝ k (f : E → F) := f.memCkHolder.contDiff
      have hg_cd : ContDiff ℝ k (g : E → F) := g.memCkHolder.contDiff
      have hhf : MemHolder α (iteratedFDeriv ℝ k (f : E → F)) := f.memCkHolder.holder
      have hhg : MemHolder α (iteratedFDeriv ℝ k (g : E → F)) := g.memCkHolder.holder
      change (nnHolderNorm α (iteratedFDeriv ℝ k ((f : E → F) + (g : E → F))) : ℝ) ≤ _
      rw [iteratedFDeriv_add hf_cd hg_cd]; exact_mod_cast hhf.nnHolderNorm_add_le hhg
    have hsum : (∑ m : Fin (k + 1), ‖(f + g).iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖) ≤
        (∑ m : Fin (k + 1), ‖f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖) +
          (∑ m : Fin (k + 1), ‖g.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun m _ => hb m
    exact (add_le_add hsum hhol).trans_eq (add_add_add_comm _ _ _ _)
  norm_eq_zero_iff f := by
    refine ⟨fun hf => ext fun x => ?_, fun hf => ?_⟩
    · have hsum0 : ∑ m : Fin (k + 1), ‖f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ = 0 :=
        le_antisymm ((le_add_of_nonneg_right NNReal.zero_le_coe).trans_eq hf)
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).mp hsum0 0
        (Finset.mem_univ _)
      have hval := (f.iteratedFDerivBCF (0 : Fin (k + 1)).1
        (Nat.lt_succ_iff.mp (0 : Fin (k + 1)).2)).norm_coe_le_norm x
      rw [h0] at hval
      have hzx0 : (f.iteratedFDerivBCF (0 : Fin (k + 1)).1
          (Nat.lt_succ_iff.mp (0 : Fin (k + 1)).2)) x = 0 := norm_le_zero_iff.mp hval
      rw [iteratedFDerivBCF_apply] at hzx0; rw [Fin.val_zero (n := k + 1)] at hzx0
      rw [coe_zero, Pi.zero_apply, ← norm_eq_zero,
        ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f) (x := x), hzx0, norm_zero]
    · subst hf
      have h0m (m : Fin (k + 1)) : ‖(0 : CkHolderSpace k α E F).iteratedFDerivBCF m.1
          (Nat.lt_succ_iff.mp m.2)‖ = 0 := by
        rw [norm_eq_zero]; ext x v; rw [iteratedFDerivBCF_apply, coe_zero, iteratedFDeriv_zero]; rfl
      change (∑ m : Fin (k + 1), ‖(0 : CkHolderSpace k α E F).iteratedFDerivBCF m.1
            (Nat.lt_succ_iff.mp m.2)‖) +
          (nnHolderNorm α (iteratedFDeriv ℝ k ((0 : CkHolderSpace k α E F) : E → F)) : ℝ) = 0
      simp [h0m]

instance {k : ℕ} {α : ℝ≥0} : NormedAddCommGroup (CkHolderSpace k α E F) :=
  NormedAddCommGroup.ofCore norm_core
instance {k : ℕ} {α : ℝ≥0} : NormedSpace ℝ (CkHolderSpace k α E F) := NormedSpace.ofCore norm_core

/-- Exact formula for the `CkHolderSpace` norm. -/
theorem norm_def {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) :
    ‖f‖ = (∑ m : Fin (k + 1), ‖f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖) +
      (nnHolderNorm α (iteratedFDeriv ℝ k f) : ℝ) := rfl

/-- Every derivative sup norm `‖D^m f‖_∞` (`m ≤ k`) is bounded by `‖f‖`. -/
theorem norm_iteratedFDerivBCF_le {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F)
    {m : ℕ} (hm : m ≤ k) : ‖f.iteratedFDerivBCF m hm‖ ≤ ‖f‖ := by
  let idx : Fin (k + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have hcongr : f.iteratedFDerivBCF m hm = f.iteratedFDerivBCF idx.1 (Nat.lt_succ_iff.mp idx.2) :=
    BoundedContinuousFunction.ext fun _ => rfl
  rw [norm_def f, hcongr]; exact (Finset.single_le_sum (f := fun i : Fin (k + 1) =>
      ‖f.iteratedFDerivBCF i.1 (Nat.lt_succ_iff.mp i.2)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ idx)).trans
    (le_add_of_nonneg_right NNReal.zero_le_coe)

/-- Pointwise derivative bound `‖iteratedFDeriv ℝ m f x‖ ≤ ‖f‖` for `m ≤ k`. -/
theorem norm_iteratedFDeriv_le {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F)
    {m : ℕ} (hm : m ≤ k) (x : E) : ‖iteratedFDeriv ℝ m f x‖ ≤ ‖f‖ :=
  ((f.iteratedFDerivBCF m hm).norm_coe_le_norm x).trans (f.norm_iteratedFDerivBCF_le hm)

/-- Underlying sup norm bound `‖f.toBCF‖ ≤ ‖f‖`. -/
theorem norm_toBCF_le {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) : ‖f.toBCF‖ ≤ ‖f‖ := by
  rw [f.norm_toBCF_eq]; exact f.norm_iteratedFDerivBCF_le (Nat.zero_le k)

/-- Pointwise value bound `‖f x‖ ≤ ‖f‖`. -/
theorem norm_apply_le {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) (x : E) : ‖f x‖ ≤ ‖f‖ :=
  (f.toBCF.norm_coe_le_norm x).trans f.norm_toBCF_le

/-- Top Hölder seminorm bound `[iteratedFDeriv ℝ k f]_α ≤ ‖f‖`. -/
theorem nnHolderNorm_iteratedFDeriv_le {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) :
    (nnHolderNorm α (iteratedFDeriv ℝ k f) : ℝ) ≤ ‖f‖ :=
  le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- Two-point difference bound on the top derivative `‖D^k f x - D^k f y‖ ≤ ‖f‖ * dist x y ^ α`. -/
theorem norm_iteratedFDeriv_sub_le {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) (x y : E) :
    ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ ‖f‖ * dist x y ^ (α : ℝ) := by
  rw [← dist_eq_norm]; exact (f.memCkHolder.holder.holderWith.dist_le x y).trans
    (mul_le_mul_of_nonneg_right f.nnHolderNorm_iteratedFDeriv_le (Real.rpow_nonneg dist_nonneg _))

/-- Construct an element of `CkHolderSpace k α E F` from explicit uniform bounds. -/
def ofBounds {k : ℕ} {α C : ℝ≥0} (f : E → F) (hf : ContDiff ℝ k f) (M : ℕ → ℝ)
    (hbound : ∀ m ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ m f x‖ ≤ M m)
    (hhol : HolderWith C α (iteratedFDeriv ℝ k f)) : CkHolderSpace k α E F :=
  ⟨f, MemCkHolder.of_bounds hf M hbound hhol⟩

@[simp] theorem ofBounds_apply {k : ℕ} {α C : ℝ≥0} (f : E → F) (hf : ContDiff ℝ k f)
    (M : ℕ → ℝ) (hbound : ∀ m ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ m f x‖ ≤ M m)
    (hhol : HolderWith C α (iteratedFDeriv ℝ k f)) (x : E) :
    ofBounds f hf M hbound hhol x = f x := rfl

/-- Norm bound for `ofBounds`: `‖ofBounds ...‖ ≤ (∑ m : Fin (k + 1), M m) + C`. -/
theorem norm_ofBounds_le {k : ℕ} {α C : ℝ≥0} (f : E → F) (hf : ContDiff ℝ k f) (M : ℕ → ℝ)
    (hbound : ∀ m ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ m f x‖ ≤ M m)
    (hhol : HolderWith C α (iteratedFDeriv ℝ k f)) :
    ‖ofBounds f hf M hbound hhol‖ ≤ (∑ m : Fin (k + 1), M m.1) + C := by
  have hsum : (∑ m : Fin (k + 1),
      ‖(ofBounds f hf M hbound hhol).iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖) ≤
      ∑ m : Fin (k + 1), M m.1 := Finset.sum_le_sum fun m _ =>
    (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans
      (hbound m.1 (Nat.lt_succ_iff.mp m.2) 0))).mpr fun x => hbound m.1 (Nat.lt_succ_iff.mp m.2) x
  exact add_le_add hsum (by exact_mod_cast hhol.nnholderNorm_le)

end CkHolderSpace
end CkHolderSpaceDef
section OperationsAndCompleteness

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace CkHolderSpace

private theorem toBCF_memHolder {α : ℝ≥0} (f : CkHolderSpace 0 α E F) :
    MemHolder α (f.toBCF : E → F) := by
  rw [show (f.toBCF : E → F) = f from funext f.toBCF_apply]
  exact (memCkHolder_zero_iff.mp f.memCkHolder).2.2

/-- Linear isometric equivalence between `CkHolderSpace 0 α E F` and `HolderSpace α E F`. -/
def toHolderSpaceEquiv {α : ℝ≥0} : CkHolderSpace 0 α E F ≃ₗᵢ[ℝ] HolderSpace α E F where
  toFun f := holderSpace_ofBCF f.toBCF (toBCF_memHolder f)
  invFun f := ⟨f, memCkHolder_zero_iff.mpr
    ⟨holderSpace_continuous f, ⟨‖f‖, holderSpace_norm_apply_le f⟩, holderSpace_memHolder f⟩⟩
  left_inv f := ext fun x => by
    change holderSpace_ofBCF f.toBCF (toBCF_memHolder f) x = f x
    rw [holderSpace_ofBCF_apply, toBCF_apply]
  right_inv f := holderSpace_ext fun x => by
    let f₀ : CkHolderSpace 0 α E F := ⟨f, memCkHolder_zero_iff.mpr
      ⟨holderSpace_continuous f, ⟨‖f‖, holderSpace_norm_apply_le f⟩, holderSpace_memHolder f⟩⟩
    change holderSpace_ofBCF f₀.toBCF (toBCF_memHolder f₀) x = f x
    rw [holderSpace_ofBCF_apply, toBCF_apply]; rfl
  map_add' f g := holderSpace_ext fun x => by
    change holderSpace_ofBCF (f + g).toBCF (toBCF_memHolder (f + g)) x =
      (holderSpace_ofBCF f.toBCF (toBCF_memHolder f) +
        holderSpace_ofBCF g.toBCF (toBCF_memHolder g)) x
    rw [holderSpace_ofBCF_apply, toBCF_apply, coe_add, Pi.add_apply,
      TauCeti.HolderSpace.add_apply, holderSpace_ofBCF_apply, holderSpace_ofBCF_apply,
      toBCF_apply, toBCF_apply]
  map_smul' c f := holderSpace_ext fun x => by
    change holderSpace_ofBCF (c • f).toBCF (toBCF_memHolder (c • f)) x =
      (c • holderSpace_ofBCF f.toBCF (toBCF_memHolder f)) x
    rw [holderSpace_ofBCF_apply, toBCF_apply, coe_smul, Pi.smul_apply,
      TauCeti.HolderSpace.smul_apply, holderSpace_ofBCF_apply, toBCF_apply]
  norm_map' f := by
    have hnn : nnHolderNorm α (iteratedFDeriv ℝ 0 (f : E → F)) = nnHolderNorm α (f : E → F) := by
      rw [iteratedFDeriv_zero_eq_comp]
      exact nnHolderNorm_comp_lie (continuousMultilinearCurryFin0 ℝ E F).symm (f : E → F)
    change ‖holderSpace_ofBCF f.toBCF (toBCF_memHolder f)‖ = ‖f‖
    rw [holderSpace_norm_def, holderSpace_toBCF_ofBCF, norm_def, Fin.sum_univ_one]
    have hcoe : ((holderSpace_ofBCF f.toBCF (toBCF_memHolder f) : HolderSpace α E F) :
        E → F) = f := by
      ext x; rw [holderSpace_ofBCF_apply, toBCF_apply]
    rw [hcoe, f.norm_toBCF_eq, hnn]; simp only [Fin.val_zero]

@[simp] theorem toHolderSpaceEquiv_apply {α : ℝ≥0} (f : CkHolderSpace 0 α E F) (x : E) :
    toHolderSpaceEquiv f x = f x := rfl

/-- Exact norm recurrence `‖f‖ = ‖f.toBCF‖ + ‖f.fderiv‖` for `f : CkHolderSpace (k + 1) α E F`. -/
theorem norm_succ_eq {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace (k + 1) α E F) :
    ‖f‖ = ‖f.toBCF‖ +
      ‖(⟨fderiv ℝ f, f.memCkHolder.fderiv⟩ : CkHolderSpace k α E (E →L[ℝ] F))‖ := by
  let df : CkHolderSpace k α E (E →L[ℝ] F) := ⟨fderiv ℝ f, f.memCkHolder.fderiv⟩
  have hbcf (m : Fin (k + 1)) : ‖f.iteratedFDerivBCF m.succ.1 (Nat.lt_succ_iff.mp m.succ.2)‖ =
      ‖df.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ := by
    apply le_antisymm <;> refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
    · rw [iteratedFDerivBCF_apply, Fin.val_succ, ← norm_iteratedFDeriv_fderiv]
      exact (df.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)).norm_coe_le_norm x
    · rw [iteratedFDerivBCF_apply]
      change ‖iteratedFDeriv ℝ m.1 (fderiv ℝ (f : E → F)) x‖ ≤ _; rw [norm_iteratedFDeriv_fderiv]
      exact (f.iteratedFDerivBCF m.succ.1 (Nat.lt_succ_iff.mp m.succ.2)).norm_coe_le_norm x
  have heq : iteratedFDeriv ℝ (k + 1) (f : E → F) =
      (continuousMultilinearCurryRightEquiv' ℝ k E F).symm ∘
        iteratedFDeriv ℝ k (df : E → E →L[ℝ] F) := by
    ext x v
    exact congrArg (fun T => T v) (iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := f) (n := k))
  have hnn : nnHolderNorm α (iteratedFDeriv ℝ (k + 1) (f : E → F)) =
      nnHolderNorm α (iteratedFDeriv ℝ k (df : E → E →L[ℝ] F)) := by
    rw [heq]; exact nnHolderNorm_comp_lie (continuousMultilinearCurryRightEquiv' ℝ k E F).symm _
  have h0 : ‖f.iteratedFDerivBCF (0 : Fin (k + 2)).1 (Nat.lt_succ_iff.mp (0 : Fin (k + 2)).2)‖ =
      ‖f.toBCF‖ :=
    (show ∀ (m : ℕ) (hm : m ≤ k + 1), m = 0 → ‖f.iteratedFDerivBCF m hm‖ = ‖f.toBCF‖ from by
      rintro _ hm rfl; exact f.norm_toBCF_eq.symm)
      _ (Nat.lt_succ_iff.mp (0 : Fin (k + 2)).2) (Fin.val_zero (n := k + 2))
  rw [norm_def, Fin.sum_univ_succ, h0]; simp_rw [hbcf]; rw [hnn, norm_def df, add_assoc]

/-- The Fréchet derivative as a continuous linear map `C^{k+1,α} →L[ℝ] C^{k,α}`. -/
def fderivL {k : ℕ} {α : ℝ≥0} :
    CkHolderSpace (k + 1) α E F →L[ℝ] CkHolderSpace k α E (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fderiv ℝ f, f.memCkHolder.fderiv⟩
      map_add' := fun f g => ext fun x =>
        fderiv_add (f.memCkHolder.contDiff.differentiable (by simp) x)
          (g.memCkHolder.contDiff.differentiable (by simp) x)
      map_smul' := fun c f => ext fun x =>
        fderiv_const_smul (f.memCkHolder.contDiff.differentiable (by simp) x) c }
    1 fun f => by
      change ‖(⟨fderiv ℝ f, f.memCkHolder.fderiv⟩ : CkHolderSpace k α E (E →L[ℝ] F))‖ ≤ 1 * ‖f‖
      rw [one_mul, norm_succ_eq f]; exact le_add_of_nonneg_left (norm_nonneg f.toBCF)

@[simp] theorem fderivL_apply {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace (k + 1) α E F) (x : E) :
    fderivL f x = fderiv ℝ f x := rfl

/-- Operator norm bound `‖fderivL f‖ ≤ ‖f‖`. -/
theorem norm_fderivL_le {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace (k + 1) α E F) : ‖fderivL f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans ((mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg f)).trans_eq (one_mul _))

/-- Assemble an element of `CkHolderSpace (k + 1) α E F` from a bounded function and its `C^{k,α}`
Fréchet derivative. -/
def ofFDeriv {k : ℕ} {α : ℝ≥0} (f₀ : E →ᵇ F) (f₁ : CkHolderSpace k α E (E →L[ℝ] F))
    (hf : ∀ x : E, HasFDerivAt f₀ (f₁ x) x) : CkHolderSpace (k + 1) α E F :=
  ⟨f₀, MemCkHolder.of_fderiv (fun x => (hf x).differentiableAt)
    ⟨‖f₀‖, fun x => f₀.norm_coe_le_norm x⟩
    (by rw [show fderiv ℝ (f₀ : E → F) = f₁ from funext fun x => (hf x).fderiv]
        exact f₁.memCkHolder)⟩

@[simp] theorem ofFDeriv_apply {k : ℕ} {α : ℝ≥0} (f₀ : E →ᵇ F)
    (f₁ : CkHolderSpace k α E (E →L[ℝ] F)) (hf : ∀ x : E, HasFDerivAt f₀ (f₁ x) x) (x : E) :
    ofFDeriv f₀ f₁ hf x = f₀ x := rfl

@[simp] theorem fderivL_ofFDeriv {k : ℕ} {α : ℝ≥0} (f₀ : E →ᵇ F)
    (f₁ : CkHolderSpace k α E (E →L[ℝ] F)) (hf : ∀ x : E, HasFDerivAt f₀ (f₁ x) x) :
    fderivL (ofFDeriv f₀ f₁ hf) = f₁ := ext fun x => (hf x).fderiv

theorem norm_ofFDeriv_eq {k : ℕ} {α : ℝ≥0} (f₀ : E →ᵇ F) (f₁ : CkHolderSpace k α E (E →L[ℝ] F))
    (hf : ∀ x : E, HasFDerivAt f₀ (f₁ x) x) : ‖ofFDeriv f₀ f₁ hf‖ = ‖f₀‖ + ‖f₁‖ := by
  have h1 : (ofFDeriv f₀ f₁ hf).toBCF = f₀ := by ext x; rfl
  rw [norm_succ_eq, h1]; exact congrArg (‖f₀‖ + ‖·‖) (fderivL_ofFDeriv f₀ f₁ hf)

private theorem postCompL_comp_eq {k : ℕ} {α : ℝ≥0} (L : F →L[ℝ] G) (f : CkHolderSpace k α E F)
    {m : ℕ} (hm : m ≤ k) (x : E) :
    iteratedFDeriv ℝ m (L ∘ (f : E → F)) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ m f x) :=
  L.iteratedFDeriv_comp_left
    ((f.memCkHolder.contDiff.of_le (by exact_mod_cast hm)).contDiffAt) le_rfl

private theorem postCompL_holderWith {k : ℕ} {α : ℝ≥0} (L : F →L[ℝ] G)
    (f : CkHolderSpace k α E F) :
    HolderWith (‖L‖₊ * nnHolderNorm α (iteratedFDeriv ℝ k f)) α
      (iteratedFDeriv ℝ k (L ∘ (f : E → F))) := by
  refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
  rw [postCompL_comp_eq L f le_rfl x, postCompL_comp_eq L f le_rfl y, dist_eq_norm,
    ← ContinuousLinearMap.compContinuousMultilinearMapL_apply,
    ← ContinuousLinearMap.compContinuousMultilinearMapL_apply, ← map_sub,
    ContinuousLinearMap.compContinuousMultilinearMapL_apply]
  have hd := f.memCkHolder.holder.holderWith.dist_le x y; rw [dist_eq_norm] at hd
  exact (L.norm_compContinuousMultilinearMap_le _).trans (by
    calc ‖L‖ * ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖
        ≤ ‖L‖ * ((nnHolderNorm α (iteratedFDeriv ℝ k f) : ℝ) * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hd (norm_nonneg L)
      _ = ((‖L‖₊ * nnHolderNorm α (iteratedFDeriv ℝ k f) : ℝ≥0) : ℝ) *
            dist x y ^ (α : ℝ) := by push_cast; ring)

private theorem postCompL_bound {k : ℕ} {α : ℝ≥0} (L : F →L[ℝ] G)
    (f : CkHolderSpace k α E F) (m : ℕ) (hm : m ≤ k) (x : E) :
    ‖iteratedFDeriv ℝ m (L ∘ (f : E → F)) x‖ ≤
      (if hm' : m ≤ k then ‖L‖ * ‖f.iteratedFDerivBCF m hm'‖ else 0) := by
  rw [dite_eq_left hm, postCompL_comp_eq L f hm x]
  exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul_of_nonneg_left
    ((f.iteratedFDerivBCF m hm).norm_coe_le_norm x) (norm_nonneg L))

/-- Postcomposition by a continuous linear map `L : F →L[ℝ] G` as a CLM
`CkHolderSpace k α E F →L[ℝ] CkHolderSpace k α E G`. -/
def postCompL {k : ℕ} {α : ℝ≥0} (L : F →L[ℝ] G) :
    CkHolderSpace k α E F →L[ℝ] CkHolderSpace k α E G :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ofBounds (L ∘ f) (L.contDiff.comp f.memCkHolder.contDiff)
          (fun m => if hm : m ≤ k then ‖L‖ * ‖f.iteratedFDerivBCF m hm‖ else 0)
          (postCompL_bound L f) (postCompL_holderWith L f)
      map_add' := fun f g => ext fun x => map_add L (f x) (g x)
      map_smul' := fun c f => ext fun x => map_smul L c (f x) }
    ‖L‖ fun f => by
      let M : ℕ → ℝ := fun m => if hm : m ≤ k then ‖L‖ * ‖f.iteratedFDerivBCF m hm‖ else 0
      change ‖ofBounds (L ∘ f) (L.contDiff.comp f.memCkHolder.contDiff) M
        (postCompL_bound L f) (postCompL_holderWith L f)‖ ≤ ‖L‖ * ‖f‖
      refine (norm_ofBounds_le (L ∘ f) _ M (postCompL_bound L f)
        (postCompL_holderWith L f)).trans_eq ?_
      have hsum : (∑ m : Fin (k + 1), M m.1) =
          ∑ m : Fin (k + 1), ‖L‖ * ‖f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ :=
        Finset.sum_congr rfl fun m _ => dite_eq_left (Nat.lt_succ_iff.mp m.2)
      rw [hsum, ← Finset.mul_sum, NNReal.coe_mul, coe_nnnorm, ← mul_add, ← norm_def f]

@[simp] theorem postCompL_apply {k : ℕ} {α : ℝ≥0} (L : F →L[ℝ] G) (f : CkHolderSpace k α E F)
    (x : E) : postCompL L f x = L (f x) := rfl

/-- Operator norm bound `‖postCompL L f‖ ≤ ‖L‖ * ‖f‖`. -/
theorem norm_postCompL_le {k : ℕ} {α : ℝ≥0} (L : F →L[ℝ] G) (f : CkHolderSpace k α E F) :
    ‖postCompL (k := k) (α := α) (E := E) L f‖ ≤ ‖L‖ * ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _) (norm_nonneg f))

/-- Directional derivative `x ↦ fderiv ℝ f x v` as a CLM `C^{k+1,α} →L[ℝ] C^{k,α}`. -/
def directionalDerivL {k : ℕ} {α : ℝ≥0} (v : E) :
    CkHolderSpace (k + 1) α E F →L[ℝ] CkHolderSpace k α E F :=
  (postCompL (ContinuousLinearMap.apply ℝ F v)).comp fderivL

@[simp] theorem directionalDerivL_apply {k : ℕ} {α : ℝ≥0} (v : E)
    (f : CkHolderSpace (k + 1) α E F) (x : E) : directionalDerivL v f x = fderiv ℝ f x v := rfl

/-- Operator norm bound `‖directionalDerivL v f‖ ≤ ‖v‖ * ‖f‖`. -/
theorem norm_directionalDerivL_le {k : ℕ} {α : ℝ≥0} (v : E)
    (f : CkHolderSpace (k + 1) α E F) : ‖directionalDerivL v f‖ ≤ ‖v‖ * ‖f‖ := by
  have hL : ‖ContinuousLinearMap.apply ℝ F v‖ ≤ ‖v‖ :=
    (ContinuousLinearMap.apply ℝ F v).opNorm_le_bound (norm_nonneg v) fun T => by
      rw [ContinuousLinearMap.apply_apply, mul_comm]; exact T.le_opNorm v
  exact (norm_postCompL_le _ _).trans
    (mul_le_mul hL (norm_fderivL_le f) (norm_nonneg _) (norm_nonneg v))

/-- Continuous inclusion `valueCLM : CkHolderSpace k α E F →L[ℝ] (E →ᵇ F)`. -/
def valueCLM {k : ℕ} {α : ℝ≥0} : CkHolderSpace k α E F →L[ℝ] (E →ᵇ F) :=
  LinearMap.mkContinuous
    { toFun := toBCF, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun f => by rw [one_mul]; exact f.norm_toBCF_le

@[simp] theorem valueCLM_apply {k : ℕ} {α : ℝ≥0} (f : CkHolderSpace k α E F) (x : E) :
    valueCLM f x = f x := rfl

private theorem completeSpace_zero {α : ℝ≥0} [CompleteSpace F] :
    CompleteSpace (CkHolderSpace 0 α E F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
    (toHolderSpaceEquiv.isometry.uniformContinuous.comp_cauchySeq hu)
  refine ⟨toHolderSpaceEquiv.symm g, ?_⟩
  have hcomp : (fun n => toHolderSpaceEquiv.symm (toHolderSpaceEquiv (u n))) = u :=
    funext fun n => toHolderSpaceEquiv.symm_apply_apply (u n)
  rw [← hcomp]; exact toHolderSpaceEquiv.symm.continuous.continuousAt.tendsto.comp hg

private theorem completeSpace_succ {k : ℕ} {α : ℝ≥0} [CompleteSpace F]
    [CompleteSpace (CkHolderSpace k α E (E →L[ℝ] F))] :
    CompleteSpace (CkHolderSpace (k + 1) α E F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete (valueCLM.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨g₁, hg₁⟩ := cauchySeq_tendsto_of_complete (fderivL.uniformContinuous.comp_cauchySeq hu)
  have htunif : TendstoUniformly (fun n => (fderivL (u n) : E → E →L[ℝ] F)) g₁ atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
      (valueCLM.continuous.continuousAt.tendsto.comp hg₁)
  have hpt (x : E) : Tendsto (fun n => u n x) atTop (𝓝 (g₀ x)) :=
    (BoundedContinuousFunction.evalCLM ℝ x).continuous.continuousAt.tendsto.comp hg₀
  have hderiv (x : E) : HasFDerivAt (g₀ : E → F) (g₁ x) x :=
    hasFDerivAt_of_tendstoUniformly htunif (fun n y =>
      ((u n).memCkHolder.contDiff.differentiable (by simp) y).hasFDerivAt) hpt x
  let g := ofFDeriv g₀ g₁ hderiv
  refine ⟨g, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hnorm_eq (n : ℕ) : ‖u n - g‖ = ‖(u n).toBCF - g₀‖ + ‖fderivL (u n) - g₁‖ := by
    have hb : (u n - g).toBCF = (u n).toBCF - g₀ := by ext x; rfl
    have hd : (⟨fderiv ℝ (u n - g : CkHolderSpace (k + 1) α E F),
        (u n - g).memCkHolder.fderiv⟩ : CkHolderSpace k α E (E →L[ℝ] F)) =
        fderivL (u n) - g₁ := by
      change fderivL (u n - g) = fderivL (u n) - g₁; rw [map_sub, fderivL_ofFDeriv]
    rw [norm_succ_eq, hb, hd]
  simp_rw [hnorm_eq]
  change Tendsto (fun n => ‖valueCLM (u n) - g₀‖ + ‖fderivL (u n) - g₁‖) atTop (𝓝 0)
  simpa only [add_zero, Function.comp_apply] using (tendsto_iff_norm_sub_tendsto_zero.mp hg₀).add
    (tendsto_iff_norm_sub_tendsto_zero.mp hg₁)

end CkHolderSpace
end OperationsAndCompleteness

section Completeness

namespace CkHolderSpace

private theorem completeSpace_aux.{u_E, u_F} (k : ℕ) {α : ℝ≥0} {E : Type u_E}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type (max u_E u_F)}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (CkHolderSpace k α E F) := by
  induction k generalizing F with
  | zero => exact completeSpace_zero
  | succ k ih =>
    have : CompleteSpace (CkHolderSpace k α E (E →L[ℝ] F)) := ih
    exact completeSpace_succ

/-- `CkHolderSpace k α E F` is a Banach space whenever the codomain `F` is complete. -/
instance instCompleteSpace.{u_E, u_F} {k : ℕ} {α : ℝ≥0} {E : Type u_E} {F : Type u_F}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] : CompleteSpace (CkHolderSpace k α E F) := by
  cases k with
  | zero => exact completeSpace_zero
  | succ k =>
    have : CompleteSpace (CkHolderSpace k α E (E →L[ℝ] F)) :=
      completeSpace_aux.{u_E, u_F} k (α := α) (E := E) (F := E →L[ℝ] F)
    exact completeSpace_succ

end CkHolderSpace
end Completeness
section Embeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace CkHolderSpace

private theorem memCkHolder_embed {j k : ℕ} {β α : ℝ≥0} (hjk : j ≤ k) (hβ : β ≤ 1)
    (hba : j = k → β ≤ α) (f : CkHolderSpace k α E F) :
    MemCkHolder j β (f : E → F) ∧
      ∃ g : CkHolderSpace j β E F, (∀ x, g x = f x) ∧ ‖g‖ ≤ 3 * ‖f‖ := by
  have hcd : ContDiff ℝ j (f : E → F) := f.memCkHolder.contDiff.of_le (by exact_mod_cast hjk)
  let M : ℕ → ℝ := fun m => if hm : m ≤ j then ‖f.iteratedFDerivBCF m (hm.trans hjk)‖ else 0
  have hbdd : ∀ m ≤ j, ∀ x : E, ‖iteratedFDeriv ℝ m (f : E → F) x‖ ≤ M m := fun m hm x => by
    dsimp only [M]; rw [dite_eq_left hm]
    exact (f.iteratedFDerivBCF m (hm.trans hjk)).norm_coe_le_norm x
  by_cases heq : j = k
  · subst heq
    let fh := holderSpace_ofBCF (f.iteratedFDerivBCF j le_rfl) (iteratedFDerivBCF_memHolder f)
    have hmon := holderSpace_holderWith_monoExponent (hba rfl) fh
    have hcoe : (fh : E → ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F) =
        iteratedFDeriv ℝ j f := by
      ext x v; change fh x v = _; rw [holderSpace_ofBCF_apply, iteratedFDerivBCF_apply]
    have hhol : HolderWith (2 * ‖holderSpace_toBCF fh‖₊ +
        nnHolderNorm α (iteratedFDeriv ℝ j (f : E → F))) β (iteratedFDeriv ℝ j (f : E → F)) := by
      rwa [hcoe] at hmon
    let g := ofBounds (f : E → F) hcd M hbdd hhol
    refine ⟨g.memCkHolder, g, fun _ => rfl, (norm_ofBounds_le _ _ _ _ _).trans ?_⟩
    have hsum : (∑ m : Fin (j + 1), M m.1) =
        ∑ m : Fin (j + 1), ‖f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ :=
      Finset.sum_congr rfl fun m _ => by
        dsimp only [M]; exact dite_eq_left (Nat.lt_succ_iff.mp m.2)
    have hnn' : ((2 * ‖holderSpace_toBCF fh‖₊ +
        nnHolderNorm α (iteratedFDeriv ℝ j (f : E → F)) : ℝ≥0) : ℝ) =
        2 * ‖f.iteratedFDerivBCF j le_rfl‖ + (nnHolderNorm α (iteratedFDeriv ℝ j f) : ℝ) := by
      push_cast; rw [holderSpace_toBCF_ofBCF]
    rw [hsum, hnn']
    have h1 := f.norm_iteratedFDerivBCF_le (le_rfl : j ≤ j); have h2 := norm_def f
    have h3 : (0 : ℝ) ≤ (nnHolderNorm α (iteratedFDeriv ℝ j f) : ℝ) := NNReal.zero_le_coe
    linarith
  · have hlt : j < k := lt_of_le_of_ne hjk heq
    let M₀ := ‖f.iteratedFDerivBCF j hjk‖
    let M₁ := ‖f.iteratedFDerivBCF (j + 1) hlt‖
    have hhol := holderWith_iteratedFDeriv_of_lt hβ f.memCkHolder.contDiff hlt
      (fun x => (f.iteratedFDerivBCF j hjk).norm_coe_le_norm x)
      (fun x => (f.iteratedFDerivBCF (j + 1) hlt).norm_coe_le_norm x)
    let g := ofBounds (f : E → F) hcd M hbdd hhol
    refine ⟨g.memCkHolder, g, fun _ => rfl, (norm_ofBounds_le _ _ _ _ _).trans ?_⟩
    let emb := Fin.castLEEmb (Nat.succ_le_succ hjk)
    let s₁ := Finset.univ.map emb
    let p : Fin (k + 1) := ⟨j + 1, Nat.succ_lt_succ hlt⟩
    have hp : p ∉ s₁ := by
      simp only [s₁, Finset.mem_map, Finset.mem_univ, true_and]
      rintro ⟨m, hm⟩; have := congrArg Fin.val hm; dsimp [emb, p] at this; omega
    have hsum_part : M₁ + ∑ m : Fin (j + 1), M m.1 ≤
        ∑ m : Fin (k + 1), ‖f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ := by
      have hs1 : ∑ m : Fin (j + 1), M m.1 =
          ∑ m ∈ s₁, ‖f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ := by
        rw [Finset.sum_map]; refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [M]; rw [dite_eq_left (Nat.lt_succ_iff.mp m.2)]
        exact congrArg norm (BoundedContinuousFunction.ext fun _ => rfl)
      have hp_eq : ‖f.iteratedFDerivBCF p.1 (Nat.lt_succ_iff.mp p.2)‖ = M₁ :=
        congrArg norm (BoundedContinuousFunction.ext fun _ => rfl)
      rw [hs1, ← hp_eq, ← Finset.sum_insert (a := p) (s := s₁)
        (f := fun m : Fin (k + 1) => ‖f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖) hp]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _
    have hnn : (Real.toNNReal (max M₁ (2 * M₀)) : ℝ) ≤ M₁ + 2 * M₀ := by
      have hM0 : 0 ≤ M₀ := norm_nonneg _; have hM1 : 0 ≤ M₁ := norm_nonneg _
      rw [Real.coe_toNNReal _ (le_trans hM1 (le_max_left _ _))]
      exact max_le (by linarith) (by linarith)
    have hsum_le : ∑ m : Fin (k + 1), ‖f.iteratedFDerivBCF m.1 (Nat.lt_succ_iff.mp m.2)‖ ≤ ‖f‖ :=
      le_add_of_nonneg_right NNReal.zero_le_coe
    linarith [f.norm_iteratedFDerivBCF_le hjk]

/-- Continuous inclusion `CkHolderSpace k α E F →L[ℝ] CkHolderSpace j β E F` whenever `j ≤ k`,
`β ≤ 1`, and `j = k → β ≤ α`. -/
def embedOfLe {j k : ℕ} {β α : ℝ≥0} (hjk : j ≤ k) (hβ : β ≤ 1) (hba : j = k → β ≤ α) :
    CkHolderSpace k α E F →L[ℝ] CkHolderSpace j β E F :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨f, (memCkHolder_embed hjk hβ hba f).1⟩
      map_add' := fun _ _ => ext fun _ => rfl
      map_smul' := fun _ _ => ext fun _ => rfl }
    3 fun f => by
      change ‖(⟨f, (memCkHolder_embed hjk hβ hba f).1⟩ : CkHolderSpace j β E F)‖ ≤ 3 * ‖f‖
      rcases (memCkHolder_embed hjk hβ hba f).2 with ⟨g, hg, hgnorm⟩
      have heq : (⟨f, (memCkHolder_embed hjk hβ hba f).1⟩ : CkHolderSpace j β E F) = g :=
        ext fun x => (hg x).symm
      rw [heq]; exact hgnorm

@[simp] theorem embedOfLe_apply {j k : ℕ} {β α : ℝ≥0} (hjk : j ≤ k) (hβ : β ≤ 1)
    (hba : j = k → β ≤ α) (f : CkHolderSpace k α E F) (x : E) :
    embedOfLe hjk hβ hba f x = f x := rfl

/-- Operator norm bound `‖embedOfLe hjk hβ hba f‖ ≤ 3 * ‖f‖`. -/
theorem norm_embedOfLe_le {j k : ℕ} {β α : ℝ≥0} (hjk : j ≤ k) (hβ : β ≤ 1)
    (hba : j = k → β ≤ α) (f : CkHolderSpace k α E F) :
    ‖embedOfLe hjk hβ hba f‖ ≤ 3 * ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by norm_num) _) (norm_nonneg f))

/-- Continuous inclusion `CkHolderSpace k α E F →L[ℝ] CkHolderSpace j β E F` whenever
`j + β ≤ k + α` with `0 < β ≤ 1` and `α ≤ 1`. -/
def embed {j k : ℕ} {β α : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hα : α ≤ 1)
    (h : (j : ℝ) + β ≤ (k : ℝ) + α) : CkHolderSpace k α E F →L[ℝ] CkHolderSpace j β E F :=
  have hjk : j ≤ k := by
    by_contra hlt
    have hk1 : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.lt_of_not_ge hlt
    have hα1 : (α : ℝ) ≤ 1 := hα; have hβp : (0 : ℝ) < β := hβ0; linarith
  embedOfLe hjk hβ1 fun heq => by subst heq; exact_mod_cast show (β : ℝ) ≤ α by linarith

@[simp] theorem embed_apply {j k : ℕ} {β α : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hα : α ≤ 1)
    (h : (j : ℝ) + β ≤ (k : ℝ) + α) (f : CkHolderSpace k α E F) (x : E) :
    embed hβ0 hβ1 hα h f x = f x := rfl

/-- Operator norm bound `‖embed hβ0 hβ1 hα h f‖ ≤ 3 * ‖f‖`. -/
theorem norm_embed_le {j k : ℕ} {β α : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hα : α ≤ 1)
    (h : (j : ℝ) + β ≤ (k : ℝ) + α) (f : CkHolderSpace k α E F) :
    ‖embed hβ0 hβ1 hα h f‖ ≤ 3 * ‖f‖ := by
  unfold embed; exact norm_embedOfLe_le _ hβ1 _ f

end CkHolderSpace
end Embeddings
section LimitClosureAndCompactness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace CkHolderSpace

private theorem equicontinuous_of_norm_le {k : ℕ} {α : ℝ≥0} (hα : 0 < α)
    {u : ℕ → CkHolderSpace k α E F} {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ n, ‖u n‖ ≤ M) :
    UniformEquicontinuous (fun n => (u n : E → F)) := by
  cases k with
  | zero =>
    have ht : Tendsto (fun r : ℝ => M * r ^ (α : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, mul_zero, Real.zero_rpow (NNReal.coe_pos.mpr hα).ne'] using
        (tendsto_const_nhds (x := M)).mul
          ((tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).rpow_const
            (Or.inr (NNReal.coe_pos.mpr hα).le))
    refine Metric.uniformEquicontinuous_of_continuity_modulus (fun r => M * r ^ (α : ℝ)) ht _
      fun x y n => (holderSpace_dist_apply_le (toHolderSpaceEquiv (u n)) x y).trans
        (mul_le_mul_of_nonneg_right
          (by simpa [LinearIsometryEquiv.norm_map] using hnorm n) (Real.rpow_nonneg dist_nonneg _))
  | succ k' =>
    have ht : Tendsto (fun r : ℝ => M * r) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, mul_zero] using
        (tendsto_const_nhds (x := M)).mul (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0))
    refine Metric.uniformEquicontinuous_of_continuity_modulus (fun r => M * r) ht _
      fun x y n => ?_
    have hlip : LipschitzWith (⟨M, hM⟩ : ℝ≥0) (u n : E → F) := by
      refine lipschitzWith_of_nnnorm_fderiv_le ((u n).memCkHolder.contDiff.differentiable
        (by simp)) fun z => NNReal.coe_le_coe.mp ?_
      rw [coe_nnnorm, ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      exact ((u n).norm_iteratedFDeriv_le (by omega) z).trans (hnorm n)
    exact (hlip.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right le_rfl dist_nonneg)

private theorem equicontinuous_zero_deriv_of_norm_le {k : ℕ} {α : ℝ≥0} (hα : 0 < α)
    {u : ℕ → CkHolderSpace k α E F} {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ n, ‖u n‖ ≤ M) :
    UniformEquicontinuous (fun n => iteratedFDeriv ℝ 0 (u n : E → F)) := by
  have heq := equicontinuous_of_norm_le hα hM hnorm
  rw [Metric.uniformEquicontinuous_iff] at heq ⊢
  intro ε hε; obtain ⟨δ, hδ, hδ0⟩ := heq ε hε
  refine ⟨δ, hδ, fun x y hxy n => ?_⟩
  rw [iteratedFDeriv_zero_eq_comp, dist_eq_norm, Function.comp_apply, Function.comp_apply,
    ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
  exact hδ0 x y hxy n

private theorem of_tendsto_iteratedFDeriv_of_norm_le {k : ℕ} {α : ℝ≥0}
    {u : ℕ → CkHolderSpace k α E F} {v : E → F} {M : ℝ} (hM : 0 ≤ M)
    (hcd : ContDiff ℝ k v) (hnorm : ∀ n, ‖u n‖ ≤ M)
    (htend : ∀ m ≤ k, ∀ x : E,
      Tendsto (fun n => iteratedFDeriv ℝ m (u n) x) atTop (𝓝 (iteratedFDeriv ℝ m v x))) :
    ∃ w : CkHolderSpace k α E F, (∀ x, w x = v x) ∧ ‖w‖ ≤ M := by
  classical
  have hpt (m : ℕ) (hm : m ≤ k) (x : E) : ‖iteratedFDeriv ℝ m v x‖ ≤ M :=
    le_of_tendsto (tendsto_norm.comp (htend m hm x))
      (Eventually.of_forall fun n => ((u n).norm_iteratedFDeriv_le hm x).trans (hnorm n))
  have hholM : HolderWith ⟨M, hM⟩ α (iteratedFDeriv ℝ k v) := by
    refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun x _ y _ => ?_)
    refine le_of_tendsto ((htend k le_rfl x).dist (htend k le_rfl y))
      (Eventually.of_forall fun n => ?_)
    rw [dist_eq_norm]; exact ((u n).norm_iteratedFDeriv_sub_le x y).trans
      (mul_le_mul_of_nonneg_right (hnorm n) (Real.rpow_nonneg dist_nonneg _))
  let w : CkHolderSpace k α E F := ofBounds v hcd (fun _ => M) hpt hholM
  let q : E → E → ℝ := fun y z =>
    if y = z then 0 else dist (iteratedFDeriv ℝ k v y) (iteratedFDeriv ℝ k v z) / dist y z ^ (α : ℝ)
  have hbase (x : Fin (k + 1) → E) (y z : E) :
      (∑ i : Fin (k + 1), ‖iteratedFDeriv ℝ i.1 w (x i)‖) + q y z ≤ M := by
    have hq_tend : Tendsto (fun n => if y = z then 0 else dist (iteratedFDeriv ℝ k (u n) y)
        (iteratedFDeriv ℝ k (u n) z) / dist y z ^ (α : ℝ)) atTop (𝓝 (q y z)) := by
      by_cases hyz : y = z
      · simp only [hyz, ↓reduceIte, q, tendsto_const_nhds]
      · simp only [hyz, ↓reduceIte, q]
        exact ((htend k le_rfl y).dist (htend k le_rfl z)).div_const _
    refine le_of_tendsto ((tendsto_finsetSum _ fun i _ =>
      tendsto_norm.comp (htend i.1 (Nat.lt_succ_iff.mp i.2) (x i))).add hq_tend)
      (Eventually.of_forall fun n => ?_)
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (k + 1)) _ =>
      ((u n).iteratedFDerivBCF i.1 (Nat.lt_succ_iff.mp i.2)).norm_coe_le_norm (x i)
    have h2 : (if y = z then 0 else dist (iteratedFDeriv ℝ k (u n) y)
        (iteratedFDeriv ℝ k (u n) z) / dist y z ^ (α : ℝ)) ≤
        (nnHolderNorm α (iteratedFDeriv ℝ k (u n : E → F)) : ℝ) := by
      split_ifs with hyz
      · exact NNReal.zero_le_coe
      · exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hyz) _)).mpr
          ((u n).memCkHolder.holder.holderWith.dist_le y z)
    exact (add_le_add h1 h2).trans ((norm_def (u n)).symm.trans_le (hnorm n))
  have hstep : ∀ r ≤ k + 1, ∀ (x : Fin (k + 1) → E) (y z : E),
      (∑ i : Fin (k + 1), if i.1 < r then
        ‖w.iteratedFDerivBCF i.1 (Nat.lt_succ_iff.mp i.2)‖
      else ‖iteratedFDeriv ℝ i.1 w (x i)‖) + q y z ≤ M := by
    intro r; induction r with
    | zero => intro _ x y z; simpa only [Nat.not_lt_zero, ↓reduceIte] using hbase x y z
    | succ r ihr =>
      intro hr x y z; have hrk : r ≤ k := Nat.lt_succ_iff.mp hr
      let ir : Fin (k + 1) := ⟨r, hr⟩
      let tn : Fin (k + 1) → ℝ := fun i => if i.1 < r + 1 then
        ‖w.iteratedFDerivBCF i.1 (Nat.lt_succ_iff.mp i.2)‖ else ‖iteratedFDeriv ℝ i.1 w (x i)‖
      let rest := (∑ i ∈ Finset.univ.erase ir, tn i) + q y z
      have hbd (z₀ : E) : ‖(w.iteratedFDerivBCF r hrk) z₀‖ ≤ M - rest := by
        have hih := ihr (Nat.le_succ_of_le hrk) (Function.update x ir z₀) y z
        have hsp := Finset.add_sum_erase Finset.univ (fun i : Fin (k + 1) =>
          if i.1 < r then ‖w.iteratedFDerivBCF i.1 (Nat.lt_succ_iff.mp i.2)‖
          else ‖iteratedFDeriv ℝ i.1 w (Function.update x ir z₀ i)‖) (Finset.mem_univ ir)
        have hre : (∑ i ∈ Finset.univ.erase ir, if i.1 < r then
            ‖w.iteratedFDerivBCF i.1 (Nat.lt_succ_iff.mp i.2)‖
            else ‖iteratedFDeriv ℝ i.1 w (Function.update x ir z₀ i)‖) =
            ∑ i ∈ Finset.univ.erase ir, tn i :=
          Finset.sum_congr rfl fun i hi => by
            have hne := (Finset.mem_erase.mp hi).1
            have hlt_iff : i.1 < r + 1 ↔ i.1 < r := by
              have hne' : i.1 ≠ r := fun h => hne (Fin.ext h); omega
            dsimp only [tn]; simp only [hlt_iff, Function.update_of_ne hne]
        have hnir : ¬ (ir.1 < r) := by simp [ir]
        rw [← hsp, hre] at hih
        simp only [hnir, ↓reduceIte, ir, Function.update_self] at hih
        dsimp only [rest]; rw [iteratedFDerivBCF_apply]; linarith
      have hbcf := (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (hbd 0))).mpr hbd
      have hsp2 := Finset.add_sum_erase Finset.univ tn (Finset.mem_univ ir)
      have hs2 : tn ir = ‖w.iteratedFDerivBCF r hrk‖ := by simp [tn, ir]
      rw [← hsp2, hs2]; dsimp [rest] at hbcf; linarith
  have hS (y z : E) : (∑ i : Fin (k + 1),
      ‖w.iteratedFDerivBCF i.1 (Nat.lt_succ_iff.mp i.2)‖) + q y z ≤ M := by
    simpa only [Fin.is_lt, ↓reduceIte] using hstep (k + 1) le_rfl (fun _ => 0) y z
  set S := ∑ i : Fin (k + 1), ‖w.iteratedFDerivBCF i.1 (Nat.lt_succ_iff.mp i.2)‖
  have hSM : S ≤ M := by simpa only [q, ↓reduceIte, add_zero] using hS 0 0
  have hholW : HolderWith ⟨M - S, sub_nonneg.mpr hSM⟩ α (iteratedFDeriv ℝ k (w : E → F)) := by
    refine holderOnWith_univ.mp (holderOnWith_of_dist_le fun y _ z _ => ?_)
    by_cases hyz : y = z
    · subst hyz; simp only [dist_self]
      exact mul_nonneg NNReal.zero_le_coe (Real.rpow_nonneg le_rfl _)
    · have hSy := hS y z; dsimp only [q] at hSy; simp only [hyz, ↓reduceIte] at hSy
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hyz) _)).mp (le_sub_left_of_add_le hSy)
  have hnnW : (nnHolderNorm α (iteratedFDeriv ℝ k (w : E → F)) : ℝ) ≤ M - S := by
    exact_mod_cast hholW.nnholderNorm_le
  refine ⟨w, fun _ => rfl, ?_⟩; rw [norm_def w]; linarith

private theorem fderiv_tendsto_of_norm_le [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {k : ℕ} {α : ℝ≥0} (hα : 0 < α) {u : ℕ → CkHolderSpace (k + 1) α E F} {v : E → F}
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ n, ‖u n‖ ≤ M)
    (htend : ∀ x : E, Tendsto (fun n => u n x) atTop (𝓝 (v x))) (x₀ : E) :
    DifferentiableAt ℝ v x₀ ∧
      Tendsto (fun n => fderiv ℝ (u n : E → F) x₀) atTop (𝓝 (fderiv ℝ v x₀)) := by
  classical
  have heq_fd : UniformEquicontinuous (fun n => fderiv ℝ (u n : E → F)) :=
    equicontinuous_of_norm_le hα hM (u := fun n => fderivL (u n))
      fun n => (norm_fderivL_le (u n)).trans (hnorm n)
  let R : ℝ := ‖x₀‖ + 1; let K : Set E := Metric.closedBall 0 R
  have hxK : x₀ ∈ K := mem_closedBall_zero_iff.mpr (by dsimp [K, R]; linarith)
  let fK (n : ℕ) : K →ᵇ (E →L[ℝ] F) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => fderiv ℝ (u n : E → F) z.1)
    (((u n).memCkHolder.fderiv.contDiff.continuous).comp continuous_subtype_val) M fun z => by
      simpa only [← norm_iteratedFDeriv_one (𝕜 := ℝ)] using
        ((u n).norm_iteratedFDeriv_le (by omega) z.1).trans (hnorm n)
  have hA_unif : UniformEquicontinuous (fun (g : Set.range fK) (z : K) => g.1 z) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε; obtain ⟨δ, hδ, hδF⟩ := Metric.uniformEquicontinuous_iff.mp heq_fd ε hε
    exact ⟨δ, hδ, fun a b hab g => by obtain ⟨n, hn⟩ := g.2; rw [← hn]; exact hδF a.1 b.1 hab n⟩
  have hA_eq : Equicontinuous (fun (g : Set.range fK) (z : K) => g.1 z) := hA_unif.equicontinuous
  have hcomp := BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E →L[ℝ] F) M)
    (isCompact_closedBall 0 M) (Set.range fK) (fun g z hg => by
      rcases hg with ⟨n, rfl⟩
      exact mem_closedBall_zero_iff.mpr (by
        change ‖fderiv ℝ (u n : E → F) z.1‖ ≤ M; rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact ((u n).norm_iteratedFDeriv_le (m := 1)
          (Nat.succ_le_succ (Nat.zero_le k)) z.1).trans (hnorm n))) hA_eq
  have extract (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
      ∃ ms : ℕ → ℕ, ∃ g : K →ᵇ (E →L[ℝ] F),
        Tendsto (fun m => fK (ns (ms m))) atTop (𝓝 g) ∧ HasFDerivAt v (g ⟨x₀, hxK⟩) x₀ := by
    obtain ⟨g, _, ms, hms_mono, hgms⟩ :=
      hcomp.tendsto_subseq (fun m => subset_closure ⟨ns m, rfl⟩)
    have hgunif : TendstoUniformlyOn (fun m => fderiv ℝ (u (ns (ms m)) : E → F))
        (fun y => if hy : y ∈ K then g ⟨y, hy⟩ else 0) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      have hbm := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hgms
      rw [Metric.tendstoUniformly_iff] at hbm
      filter_upwards [hbm ε hε] with m hm y hy; simpa [hy, fK] using hm ⟨y, hy⟩
    have hd := hasFDerivAt_of_tendstoUniformlyOn (s := Metric.ball (0 : E) R) isOpen_ball
      (hgunif.mono Metric.ball_subset_closedBall) (fun m y _ =>
        ((u (ns (ms m))).memCkHolder.contDiff.differentiable (by simp) y).hasFDerivAt)
      (fun y _ => (htend y).comp (hns.comp hms_mono.tendsto_atTop))
      (mem_ball_zero_iff.mpr (by dsimp [R]; linarith))
    exact ⟨ms, g, hgms, by rw [dite_eq_left hxK] at hd; exact hd⟩
  obtain ⟨_, _, _, hd0⟩ := extract id tendsto_id
  refine ⟨hd0.differentiableAt, Filter.tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨ms, g, hgms, hdv⟩ := extract ns hns
  refine ⟨ms, ?_⟩; rw [hdv.fderiv]
  exact (BoundedContinuousFunction.evalCLM ℝ ⟨x₀, hxK⟩).continuous.continuousAt.tendsto.comp hgms

private theorem of_tendsto_zero_of_norm_le {α : ℝ≥0} (hα : 0 < α)
    {u : ℕ → CkHolderSpace 0 α E F} {v : E → F} {M : ℝ} (hM : 0 ≤ M)
    (hnorm : ∀ n, ‖u n‖ ≤ M) (htend : ∀ x : E, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    ∃ w : CkHolderSpace 0 α E F, (∀ x, w x = v x) ∧ ‖w‖ ≤ M ∧
      ∀ m ≤ 0, ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (u n)) (iteratedFDeriv ℝ m w) atTop K := by
  obtain ⟨w₀, hw₀, hw₀norm⟩ := holderSpace_of_tendsto_of_norm_le hα
    (u := fun n => toHolderSpaceEquiv (u n)) hM
    (fun n => by simpa only [LinearIsometryEquiv.norm_map] using hnorm n) htend
  let w : CkHolderSpace 0 α E F := toHolderSpaceEquiv.symm w₀
  have hwnorm : ‖w‖ ≤ M := by simpa only [w, LinearIsometryEquiv.norm_map] using hw₀norm
  refine ⟨w, hw₀, hwnorm, fun m hm K hK => ?_⟩; rw [Nat.le_zero.mp hm]
  refine tendstoUniformlyOn_of_equicontinuous hK (equicontinuous_zero_deriv_of_norm_le hα hM hnorm)
    (w.memCkHolder.contDiff.continuous_iteratedFDeriv le_rfl).continuousOn fun x _ => ?_
  simp_rw [iteratedFDeriv_zero_eq_comp]; simp only [Function.comp_apply]
  have hwx : w x = v x := hw₀ x; rw [hwx]
  exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.tendsto.comp (htend x)

private theorem of_tendsto_succ_of_fderiv {k : ℕ} {α : ℝ≥0} (hα : 0 < α)
    {u : ℕ → CkHolderSpace (k + 1) α E F} {v : E → F} {M : ℝ} (hM : 0 ≤ M)
    (hnorm : ∀ n, ‖u n‖ ≤ M) (htend : ∀ x : E, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hdiff_v : Differentiable ℝ v)
    (hfd_rec : ∃ w₁ : CkHolderSpace k α E (E →L[ℝ] F), (∀ x, w₁ x = fderiv ℝ v x) ∧ ‖w₁‖ ≤ M ∧
      ∀ m ≤ k, ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (fderivL (u n)))
          (iteratedFDeriv ℝ m w₁) atTop K) :
    ∃ w : CkHolderSpace (k + 1) α E F, (∀ x, w x = v x) ∧ ‖w‖ ≤ M ∧
      ∀ m ≤ k + 1, ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (u n)) (iteratedFDeriv ℝ m w) atTop K := by
  obtain ⟨w₁, hw₁, _, hw₁_unif⟩ := hfd_rec
  have hcd_v : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) v := by
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = ((k : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    exact ⟨hdiff_v, fun h => absurd h (by simp), by
      rw [show fderiv ℝ v = w₁ from (funext hw₁).symm]; exact w₁.memCkHolder.contDiff⟩
  have htend_m : ∀ m ≤ k + 1, ∀ x : E, Tendsto (fun n => iteratedFDeriv ℝ m (u n) x)
      atTop (𝓝 (iteratedFDeriv ℝ m v x)) := fun m hm x => by
    cases m with
    | zero =>
      simp_rw [iteratedFDeriv_zero_eq_comp]; simp only [Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.tendsto.comp
        (htend x)
    | succ m' =>
      have hm' : m' ≤ k := Nat.le_of_succ_le_succ hm
      have hunif_x := hw₁_unif m' hm' {x} isCompact_singleton
      rw [Metric.tendstoUniformlyOn_iff] at hunif_x
      have hpt_m' : Tendsto (fun n => iteratedFDeriv ℝ m' (fderivL (u n)) x)
          atTop (𝓝 (iteratedFDeriv ℝ m' w₁ x)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_x ε hε)
        exact ⟨N, fun n hn => by rw [dist_comm]; exact hN n hn x rfl⟩
      have hsucc (g : E → F) : iteratedFDeriv ℝ (m' + 1) g x =
          (continuousMultilinearCurryRightEquiv' ℝ m' E F).symm
            (iteratedFDeriv ℝ m' (fderiv ℝ g) x) :=
        iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := g) (n := m')
      have heq_w₁ : iteratedFDeriv ℝ m' (w₁ : E → E →L[ℝ] F) =
          iteratedFDeriv ℝ m' (fderiv ℝ v) := by rw [funext hw₁]
      have hfn : (fun n => iteratedFDeriv ℝ (m' + 1) (u n) x) = fun n =>
          (continuousMultilinearCurryRightEquiv' ℝ m' E F).symm
            (iteratedFDeriv ℝ m' (fderivL (u n)) x) := funext fun n => hsucc (u n)
      rw [hfn, hsucc v, ← heq_w₁]
      let e := (continuousMultilinearCurryRightEquiv' ℝ m' E F).symm
      exact e.continuous.continuousAt.tendsto.comp hpt_m'
  obtain ⟨w, hw, hw_norm⟩ := of_tendsto_iteratedFDeriv_of_norm_le hM hcd_v hnorm htend_m
  refine ⟨w, hw, hw_norm, fun m hm K hK => ?_⟩
  cases m with
  | zero =>
    refine tendstoUniformlyOn_of_equicontinuous hK
      (equicontinuous_zero_deriv_of_norm_le hα hM hnorm)
      (w.memCkHolder.contDiff.continuous_iteratedFDeriv
        (by exact_mod_cast Nat.zero_le _)).continuousOn fun x _ => ?_
    simpa only [show (w : E → F) = v from funext hw] using htend_m 0 (Nat.zero_le _) x
  | succ m' =>
    have hm' : m' ≤ k := Nat.le_of_succ_le_succ hm
    have hunif := hw₁_unif m' hm' K hK; rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with n hn x hxK
    have heq_w : iteratedFDeriv ℝ m' (w₁ : E → E →L[ℝ] F) =
        iteratedFDeriv ℝ m' (fderiv ℝ (w : E → F)) := by rw [funext hw, funext hw₁]
    change dist (iteratedFDeriv ℝ (m' + 1) (w : E → F) x) (iteratedFDeriv ℝ (m' + 1) (u n) x) < ε
    rw [iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := w) (n := m'),
      iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := u n) (n := m'), ← heq_w]
    dsimp only [Function.comp_apply]
    rw [(continuousMultilinearCurryRightEquiv' ℝ m' E F).symm.isometry.dist_eq]; exact hn x hxK

end CkHolderSpace
end LimitClosureAndCompactness
section LimitClosureMain

namespace CkHolderSpace

private theorem of_tendsto_of_norm_le_aux.{u_E, u_F} (k : ℕ) {α : ℝ≥0} (hα : 0 < α)
    {E : Type u_E} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type (max u_E u_F)} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {u : ℕ → CkHolderSpace k α E F} {v : E → F} {M : ℝ} (hM : 0 ≤ M)
    (hnorm : ∀ n, ‖u n‖ ≤ M) (htend : ∀ x : E, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    ∃ w : CkHolderSpace k α E F, (∀ x, w x = v x) ∧ ‖w‖ ≤ M ∧
      ∀ m ≤ k, ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (u n)) (iteratedFDeriv ℝ m w) atTop K := by
  induction k generalizing F with
  | zero => exact of_tendsto_zero_of_norm_le hα hM hnorm htend
  | succ k ih =>
    have hpt_fd := fderiv_tendsto_of_norm_le hα hM hnorm htend
    exact of_tendsto_succ_of_fderiv hα hM hnorm htend (fun x => (hpt_fd x).1)
      (ih (fun n => (norm_fderivL_le (u n)).trans (hnorm n))
        (fun x => by simpa only [fderivL_apply] using (hpt_fd x).2))

/-- Pointwise limit of a norm-bounded sequence in `CkHolderSpace k α E F` (`0 < α`,
`FiniteDimensional` spaces) belongs to `CkHolderSpace k α E F` with the same norm bound, and every
derivative up to order `k` converges uniformly on compact sets. -/
theorem of_tendsto_of_norm_le.{u_E, u_F} {E : Type u_E} {F : Type u_F}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {α : ℝ≥0} (hα : 0 < α) {u : ℕ → CkHolderSpace k α E F} {v : E → F}
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ n, ‖u n‖ ≤ M)
    (htend : ∀ x : E, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    ∃ w : CkHolderSpace k α E F, (∀ x, w x = v x) ∧ ‖w‖ ≤ M ∧
      ∀ m ≤ k, ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (u n)) (iteratedFDeriv ℝ m w) atTop K := by
  cases k with
  | zero => exact of_tendsto_zero_of_norm_le hα hM hnorm htend
  | succ k =>
    have hpt_fd := fderiv_tendsto_of_norm_le hα hM hnorm htend
    exact of_tendsto_succ_of_fderiv hα hM hnorm htend (fun x => (hpt_fd x).1)
      (of_tendsto_of_norm_le_aux.{u_E, u_F} k hα hM
        (fun n => (norm_fderivL_le (u n)).trans (hnorm n))
        (fun x => by simpa only [fderivL_apply] using (hpt_fd x).2))

/-- Uniform limit of a norm-bounded sequence in `CkHolderSpace k α E F` (`0 < α`,
`FiniteDimensional` spaces) belongs to `CkHolderSpace k α E F` with the same norm bound. -/
theorem of_tendstoUniformly_of_norm_le.{u_E, u_F} {E : Type u_E} {F : Type u_F}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {α : ℝ≥0} (hα : 0 < α) {u : ℕ → CkHolderSpace k α E F} {v : E → F}
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ n, ‖u n‖ ≤ M)
    (htend : TendstoUniformly (fun n => (u n : E → F)) v atTop) :
    ∃ w : CkHolderSpace k α E F, (∀ x, w x = v x) ∧ ‖w‖ ≤ M ∧
      ∀ m ≤ k, ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (u n)) (iteratedFDeriv ℝ m w) atTop K :=
  of_tendsto_of_norm_le hα hM hnorm fun x => htend.tendsto_at x

/-- Arzelà–Ascoli compactness in `CkHolderSpace k α E F` (`0 < α`, `FiniteDimensional` spaces):
every norm-bounded sequence has a subsequence converging uniformly on compact sets together with all
derivatives up to order `k` to a `CkHolderSpace k α E F` limit with the same norm bound. -/
theorem exists_subseq_tendstoUniformlyOn_of_norm_le.{u_E, u_F} {E : Type u_E} {F : Type u_F}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} {α : ℝ≥0} (hα : 0 < α) {u : ℕ → CkHolderSpace k α E F}
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (w : CkHolderSpace k α E F), StrictMono φ ∧ ‖w‖ ≤ M ∧
      ∀ m ≤ k, ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn (fun n => iteratedFDeriv ℝ m (u (φ n)))
          (iteratedFDeriv ℝ m w) atTop K := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let S : Set F := Metric.closedBall 0 M
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : F) M)
  let g : ℕ → (ℕ → S) := fun n j =>
    ⟨u n (d j), mem_closedBall_zero_iff.mpr ((norm_apply_le (u n) (d j)).trans (hnorm n))⟩
  obtain ⟨a, _, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (g n))
  have heq := equicontinuous_of_norm_le hα hM hnorm
  have hconv : ∀ x : E, ∃ y : F, Tendsto (fun n => u (φ n) x) atTop (𝓝 y) := fun x => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨δ, hδ, hδu⟩ := Metric.uniformEquicontinuous_iff.mp heq (ε / 3) (by positivity)
    obtain ⟨j, hj⟩ := hd.exists_dist_lt x hδ
    have hcau : CauchySeq (fun n => u (φ n) (d j)) :=
      ((continuous_subtype_val.continuousAt.tendsto.comp
        ((continuous_apply j).continuousAt.tendsto.comp hφ_tend)).cauchySeq)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcau (ε / 3) (by positivity)
    refine ⟨N, fun p hp q hq => ?_⟩
    have h1 := hδu x (d j) hj (φ p); have h2 := hN p hp q hq
    have h3 : dist (u (φ q) (d j)) (u (φ q) x) < ε / 3 := by
      rw [dist_comm]; exact hδu x (d j) hj (φ q)
    linarith [dist_triangle4 (u (φ p) x) (u (φ p) (d j)) (u (φ q) (d j)) (u (φ q) x)]
  choose v hv using hconv
  obtain ⟨w, _, hw_norm, hw_unif⟩ := of_tendsto_of_norm_le hα hM (fun n => hnorm (φ n)) hv
  exact ⟨φ, w, hφ_mono, hw_norm, hw_unif⟩

end CkHolderSpace
end LimitClosureMain
section Products

namespace CkHolderSpace

private def uLiftUpL.{u_p, u_1} (F : Type u_1) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] ULift.{u_p} F := LinearMap.mkContinuous
  { toFun := ULift.up, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  1 fun x => by change ‖ULift.up.{u_p, u_1} x‖ ≤ 1 * ‖x‖; rw [one_mul, ULift.norm_up]

private def uLiftDownL.{u_p, u_1} (F : Type u_1) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ULift.{u_p} F →L[ℝ] F := LinearMap.mkContinuous
  { toFun := ULift.down, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  1 fun x => by change ‖x.down‖ ≤ 1 * ‖x‖; rw [one_mul, ULift.norm_down]

private theorem norm_uLiftUpL_le.{u_p, u_1} {F : Type u_1} [NormedAddCommGroup F]
    [NormedSpace ℝ F] : ‖uLiftUpL.{u_p, u_1} F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem norm_uLiftDownL_le.{u_p, u_1} {F : Type u_1} [NormedAddCommGroup F]
    [NormedSpace ℝ F] : ‖uLiftDownL.{u_p, u_1} F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private def compBilinearData.{u_p, u_1, u_2, u_3} :
    ∀ (k : ℕ) {α : ℝ≥0} (_ : α ≤ 1)
      {E : Type u_p} {F₁ : Type (max u_p u_1)} {F₂ : Type (max u_p u_2)} {G : Type (max u_p u_3)}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
      [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
      (B : F₁ →L[ℝ] F₂ →L[ℝ] G),
      { T : CkHolderSpace k α E F₁ →L[ℝ] CkHolderSpace k α E F₂ →L[ℝ] CkHolderSpace k α E G //
        (∀ f g x, T f g x = B (f x) (g x)) ∧
          ∀ f g, ‖T f g‖ ≤ (7 : ℝ) ^ k * ‖B‖ * ‖f‖ * ‖g‖ }
  | 0, α, _, E, F₁, F₂, G, _, _, _, _, _, _, _, _, B => by
    let T0 := ContinuousLinearMap.bilinearComp (holderSpace_compBilinear (α := α) (X := E) B)
      toHolderSpaceEquiv.toLinearIsometry.toContinuousLinearMap
      toHolderSpaceEquiv.toLinearIsometry.toContinuousLinearMap
    let T : CkHolderSpace 0 α E F₁ →L[ℝ] CkHolderSpace 0 α E F₂ →L[ℝ] CkHolderSpace 0 α E G :=
      (ContinuousLinearMap.compL ℝ (CkHolderSpace 0 α E F₂) (HolderSpace α E G)
        (CkHolderSpace 0 α E G)
        toHolderSpaceEquiv.symm.toLinearIsometry.toContinuousLinearMap).comp T0
    refine ⟨T, fun f g x => by
      simp only [T, T0, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.bilinearComp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry]
      rfl, fun f g => ?_⟩
    have h1 := ((holderSpace_compBilinear (α := α) (X := E) B) (toHolderSpaceEquiv f)).le_opNorm
      (toHolderSpaceEquiv g)
    have h2 := (holderSpace_compBilinear (α := α) (X := E) B).le_opNorm (toHolderSpaceEquiv f)
    have hB := holderSpace_norm_compBilinear_le (α := α) (X := E) B
    change ‖toHolderSpaceEquiv.symm (holderSpace_compBilinear B (toHolderSpaceEquiv f)
      (toHolderSpaceEquiv g))‖ ≤ (7 : ℝ) ^ 0 * ‖B‖ * ‖f‖ * ‖g‖
    rw [LinearIsometryEquiv.norm_map, pow_zero, one_mul]
    rw [LinearIsometryEquiv.norm_map] at h1 h2
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg g)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB (norm_nonneg f)) (norm_nonneg g)))
  | k + 1, α, hα, E, F₁, F₂, G, _, _, _, _, _, _, _, _, B => by
    let ihR := compBilinearData k hα (E := E) (B.precompR E)
    let ihL := compBilinearData k hα (E := E) (B.precompL E)
    let drop₁ := embedOfLe (E := E) (F := F₁) (j := k) (k := k + 1) (β := α) (α := α)
      (Nat.le_succ k) hα fun h => absurd h (Nat.succ_ne_self k).symm
    let drop₂ := embedOfLe (E := E) (F := F₂) (j := k) (k := k + 1) (β := α) (α := α)
      (Nat.le_succ k) hα fun h => absurd h (Nat.succ_ne_self k).symm
    let h₀ (f : CkHolderSpace (k + 1) α E F₁) (g : CkHolderSpace (k + 1) α E F₂) : E →ᵇ G :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x => B (f x) (g x))
        (B.isBoundedBilinearMap.continuous.comp
          (f.memCkHolder.contDiff.continuous.prodMk g.memCkHolder.contDiff.continuous))
        (‖B‖ * ‖f.toBCF‖ * ‖g.toBCF‖) fun x =>
          ((B (f x)).le_opNorm (g x)).trans (mul_le_mul ((B.le_opNorm (f x)).trans
            (mul_le_mul_of_nonneg_left (f.toBCF.norm_coe_le_norm x) (norm_nonneg B)))
            (g.toBCF.norm_coe_le_norm x) (norm_nonneg _) (by positivity))
    let mk (f : CkHolderSpace (k + 1) α E F₁) (g : CkHolderSpace (k + 1) α E F₂) :
        CkHolderSpace (k + 1) α E G :=
      ofFDeriv (h₀ f g) (ihR.1 (drop₁ f) (fderivL g) + ihL.1 (fderivL f) (drop₂ g)) fun x => by
        have hdf : HasFDerivAt (h₀ f g)
            ((B.precompR E (f x)) (fderiv ℝ (g : E → F₂) x) +
              (B.precompL E (fderiv ℝ (f : E → F₁) x)) (g x)) x :=
          B.hasFDerivAt_of_bilinear
            (f.memCkHolder.contDiff.differentiable (by simp) x).hasFDerivAt
            (g.memCkHolder.contDiff.differentiable (by simp) x).hasFDerivAt
        simpa only [coe_add, Pi.add_apply, ihR.2.1, ihL.2.1, drop₁, drop₂, embedOfLe_apply,
          fderivL_apply] using hdf
    have hnorm (f : CkHolderSpace (k + 1) α E F₁) (g : CkHolderSpace (k + 1) α E F₂) :
        ‖mk f g‖ ≤ (7 : ℝ) ^ (k + 1) * ‖B‖ * ‖f‖ * ‖g‖ := by
      have hh₀ : ‖h₀ f g‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ :=
        (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left f.norm_toBCF_le (norm_nonneg B))
            g.norm_toBCF_le (norm_nonneg _) (by positivity))
      have hr : ‖ihR.1 (drop₁ f) (fderivL g)‖ ≤ (7 : ℝ) ^ k * ‖B‖ * (3 * ‖f‖) * ‖g‖ :=
        (ihR.2.2 _ _).trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
          (B.norm_precompR_le E) (by positivity)) (norm_embedOfLe_le _ _ _ f)
          (norm_nonneg _) (by positivity)) (norm_fderivL_le g) (norm_nonneg _) (by positivity))
      have hl : ‖ihL.1 (fderivL f) (drop₂ g)‖ ≤ (7 : ℝ) ^ k * ‖B‖ * ‖f‖ * (3 * ‖g‖) :=
        (ihL.2.2 _ _).trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
          (B.norm_precompL_le E) (by positivity)) (norm_fderivL_le f)
          (norm_nonneg _) (by positivity)) (norm_embedOfLe_le _ _ _ g)
          (norm_nonneg _) (by positivity))
      dsimp only [mk]; rw [norm_ofFDeriv_eq]
      have h3 : (7 : ℝ) ^ k * ‖B‖ * (3 * ‖f‖) * ‖g‖ + (7 : ℝ) ^ k * ‖B‖ * ‖f‖ * (3 * ‖g‖) =
          6 * (7 : ℝ) ^ k * (‖B‖ * ‖f‖ * ‖g‖) := by ring
      have hpow : (1 : ℝ) + 6 * (7 : ℝ) ^ k ≤ (7 : ℝ) ^ (k + 1) := by
        have h1 : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num); rw [pow_succ]; linarith
      calc _ ≤ ‖B‖ * ‖f‖ * ‖g‖ + (‖ihR.1 (drop₁ f) (fderivL g)‖ + ‖ihL.1 (fderivL f) (drop₂ g)‖) :=
            add_le_add hh₀ (norm_add_le _ _)
        _ ≤ ‖B‖ * ‖f‖ * ‖g‖ + 6 * (7 : ℝ) ^ k * (‖B‖ * ‖f‖ * ‖g‖) := by linarith
        _ = (1 + 6 * (7 : ℝ) ^ k) * (‖B‖ * ‖f‖ * ‖g‖) := by ring
        _ ≤ (7 : ℝ) ^ (k + 1) * ‖B‖ * ‖f‖ * ‖g‖ :=
          (mul_le_mul_of_nonneg_right hpow
            (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))).trans_eq
            (by ring)
    let Llin := LinearMap.mk₂ ℝ mk
      (fun f₁ f₂ g => ext fun x => by
        change B ((f₁ + f₂) x) (g x) = B (f₁ x) (g x) + B (f₂ x) (g x)
        simp only [coe_add, Pi.add_apply, map_add, add_apply])
      (fun c f g => ext fun x => by
        change B ((c • f) x) (g x) = c • B (f x) (g x)
        simp only [coe_smul, Pi.smul_apply, map_smul, smul_apply])
      (fun f g₁ g₂ => ext fun x => by
        change B (f x) ((g₁ + g₂) x) = B (f x) (g₁ x) + B (f x) (g₂ x)
        simp only [coe_add, Pi.add_apply, map_add])
      (fun c f g => ext fun x => by
        change B (f x) ((c • g) x) = c • B (f x) (g x)
        simp only [coe_smul, Pi.smul_apply, map_smul])
    have hnorm' : ∀ f g, ‖Llin f g‖ ≤ (7 : ℝ) ^ (k + 1) * ‖B‖ * ‖f‖ * ‖g‖ := hnorm
    let T := Llin.mkContinuous₂ ((7 : ℝ) ^ (k + 1) * ‖B‖) hnorm'
    refine ⟨T, fun f g x => by dsimp only [T]; rw [LinearMap.mkContinuous₂_apply]; rfl,
      fun f g => by dsimp only [T]; rw [LinearMap.mkContinuous₂_apply]; exact hnorm' f g⟩

private def liftBilinear.{u_p, u_1, u_2, u_3} {F₁ : Type u_1} {F₂ : Type u_2} {G : Type u_3}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : F₁ →L[ℝ] F₂ →L[ℝ] G) :
    ULift.{u_p} F₁ →L[ℝ] ULift.{u_p} F₂ →L[ℝ] ULift.{u_p} G :=
  (ContinuousLinearMap.compL ℝ (ULift.{u_p} F₂) G (ULift.{u_p} G) (uLiftUpL.{u_p, u_3} G)).comp
    (B.bilinearComp (uLiftDownL.{u_p, u_1} F₁) (uLiftDownL.{u_p, u_2} F₂))

private theorem norm_liftBilinear_le.{u_p, u_1, u_2, u_3}
    {F₁ : Type u_1} {F₂ : Type u_2} {G : Type u_3}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : F₁ →L[ℝ] F₂ →L[ℝ] G) :
    ‖liftBilinear.{u_p, u_1, u_2, u_3} B‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  change ‖ULift.up.{u_p, u_3} (B x.down y.down)‖ ≤ ‖B‖ * ‖x‖ * ‖y‖
  rw [ULift.norm_up, ← ULift.norm_down x, ← ULift.norm_down y]
  exact ((B x.down).le_opNorm y.down).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm x.down) (norm_nonneg _))

/-- Continuous bilinear pairing `CkHolderSpace k α E F₁ →L[ℝ] CkHolderSpace k α E F₂ →L[ℝ]
CkHolderSpace k α E G` induced by `B : F₁ →L[ℝ] F₂ →L[ℝ] G` when `α ≤ 1`. -/
def compBilinear.{u_p, u_1, u_2, u_3} (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1)
    {E : Type u_p} {F₁ : Type u_1} {F₂ : Type u_2} {G : Type u_3}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) :
    CkHolderSpace k α E F₁ →L[ℝ] CkHolderSpace k α E F₂ →L[ℝ] CkHolderSpace k α E G :=
  (ContinuousLinearMap.compL ℝ (CkHolderSpace k α E F₂) (CkHolderSpace k α E (ULift.{u_p} G))
    (CkHolderSpace k α E G) (postCompL (uLiftDownL.{u_p, u_3} G))).comp
    ((compBilinearData.{u_p, u_1, u_2, u_3} k hα
      (liftBilinear.{u_p, u_1, u_2, u_3} B)).1.bilinearComp
      (postCompL (uLiftUpL.{u_p, u_1} F₁)) (postCompL (uLiftUpL.{u_p, u_2} F₂)))

@[simp] theorem compBilinear_apply.{u_p, u_1, u_2, u_3} (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1)
    {E : Type u_p} {F₁ : Type u_1} {F₂ : Type u_2} {G : Type u_3}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) (f : CkHolderSpace k α E F₁) (g : CkHolderSpace k α E F₂)
    (x : E) : compBilinear k hα B f g x = B (f x) (g x) := by
  simp only [compBilinear, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.bilinearComp_apply, postCompL_apply,
    (compBilinearData.{u_p, u_1, u_2, u_3} k hα (liftBilinear.{u_p, u_1, u_2, u_3} B)).2.1]
  rfl

/-- Norm bound `‖compBilinear k hα B f g‖ ≤ 7 ^ k * ‖B‖ * ‖f‖ * ‖g‖`. -/
theorem norm_compBilinear_le.{u_p, u_1, u_2, u_3} (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1)
    {E : Type u_p} {F₁ : Type u_1} {F₂ : Type u_2} {G : Type u_3}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F₁ →L[ℝ] F₂ →L[ℝ] G) (f : CkHolderSpace k α E F₁) (g : CkHolderSpace k α E F₂) :
    ‖compBilinear k hα B f g‖ ≤ (7 : ℝ) ^ k * ‖B‖ * ‖f‖ * ‖g‖ := by
  let D := compBilinearData.{u_p, u_1, u_2, u_3} k hα (E := E)
    (liftBilinear.{u_p, u_1, u_2, u_3} B)
  let uf := postCompL (k := k) (α := α) (E := E) (uLiftUpL.{u_p, u_1} F₁) f
  let ug := postCompL (k := k) (α := α) (E := E) (uLiftUpL.{u_p, u_2} F₂) g
  have hf : ‖uf‖ ≤ ‖f‖ := (norm_postCompL_le _ f).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right norm_uLiftUpL_le (norm_nonneg f))
  have hg : ‖ug‖ ≤ ‖g‖ := (norm_postCompL_le _ g).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right norm_uLiftUpL_le (norm_nonneg g))
  have hout : ‖compBilinear k hα B f g‖ ≤ ‖D.1 uf ug‖ :=
    (norm_postCompL_le (uLiftDownL.{u_p, u_3} G) (D.1 uf ug)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right norm_uLiftDownL_le (norm_nonneg _))
  exact hout.trans ((D.2.2 uf ug).trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (norm_liftBilinear_le B) (by positivity)) hf (norm_nonneg _) (by positivity))
    hg (norm_nonneg _) (by positivity)))

/-- Pointwise multiplication as a continuous bilinear map on `CkHolderSpace k α E A` when
`A` is a normed `ℝ`-algebra and `α ≤ 1`. -/
def mul (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℝ A] :
    CkHolderSpace k α E A →L[ℝ] CkHolderSpace k α E A →L[ℝ] CkHolderSpace k α E A :=
  compBilinear k hα (ContinuousLinearMap.mul ℝ A)

@[simp] theorem mul_apply (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℝ A]
    (f g : CkHolderSpace k α E A) (x : E) : mul k hα f g x = f x * g x :=
  compBilinear_apply k hα (ContinuousLinearMap.mul ℝ A) f g x

/-- Product bound `‖mul k hα f g‖ ≤ 7 ^ k * ‖f‖ * ‖g‖` in `CkHolderSpace k α E A`. -/
theorem norm_mul_le (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℝ A]
    (f g : CkHolderSpace k α E A) : ‖mul k hα f g‖ ≤ (7 : ℝ) ^ k * ‖f‖ * ‖g‖ := by
  have hm := ContinuousLinearMap.opNorm_mul_le (𝕜 := ℝ) (R := A)
  refine (norm_compBilinear_le k hα (ContinuousLinearMap.mul ℝ A) f g).trans ?_
  simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity)) (norm_nonneg f)) (norm_nonneg g)

end CkHolderSpace
end Products
end
end AnalysisBase.Holder
