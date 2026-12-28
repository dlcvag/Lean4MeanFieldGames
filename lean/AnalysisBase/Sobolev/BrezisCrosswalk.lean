/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.WholeSpace
import AnalysisBase.Interface.Sobolev.Morrey
import AnalysisBase.Domains.CollarReflectionDeriv
import AnalysisBase.Sobolev.OpenWeakBridge
import AnalysisBase.Sobolev.OpenWeakChainRule
import AnalysisBase.Sobolev.DiffeoPullbackSobolev

/-!
# Brezis, Chapter 9: results already proved through the interface layer

Restatements, under their own names, of the whole-space Sobolev inequality, Morrey's Hölder
estimate and Poincaré's inequality on a slab, which are proved in
`AnalysisBase.Interface.Sobolev.WholeSpace`. They are Theorems 9.9, 9.12 and Corollary 9.19 of
Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace AnalysisBase.Sobolev

/-- **Sobolev–Gagliardo–Nirenberg inequality on `W^{1,p}(E)`** (Brezis, Theorem 9.9). For
`1 ≤ p < n` and `1/p⋆ + 1/n = 1/p`, every `u ∈ W^{1,p}(E)` obeys `‖u‖_{p⋆} ≤ C ‖∇u‖_p`. -/
theorem w1p_eLpNorm_le_gradient_wholeSpace
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {p pstar : ENNReal} [Fact (1 ≤ p)]
    (hpstar : pstar ≠ ⊤) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (u : W1p mu ⊤ p) :
    eLpNorm (TauCeti.W1p.value u : E → ℝ) pstar mu ≤
      SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖TauCeti.W1p.gradient u‖ₑ :=
  gagliardo_nirenberg_sobolev_wholeSpace hpstar hexp u

/-- **Morrey's Hölder estimate on `W^{1,p}(E)`** (Brezis, Theorem 9.12, inequality (25)). For
`n < p < ∞` and `u ∈ W^{1,p}(E)`, there is a function `g`, equal to `u` almost everywhere, that is
Hölder continuous of exponent `1 - n / p` with constant `C ‖∇u‖_p`, where `C` depends only on `p`,
`n` and `μ`. -/
theorem w1p_holderWith_ae_eq_value_wholeSpace
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ E : ℝ≥0) < p)
    (u : W1p mu ⊤ (p : ℝ≥0∞)) :
    ∃ g : E → ℝ,
      HolderWith (Real.toNNReal (2 ^ (finrank ℝ E + 1) / (finrank ℝ E * mu.real (Metric.ball 0 1)) *
          (finrank ℝ E * mu.real (Metric.ball 0 1) * (p - 1) / (p - finrank ℝ E)) ^
            (1 - 1 / (p : ℝ)) *
            2 ^ (1 - finrank ℝ E / (p : ℝ))) * ‖TauCeti.W1p.gradient u‖₊)
        (1 - finrank ℝ E / p) g ∧
      TauCeti.W1p.value u =ᵐ[mu] g :=
  exists_holderWith_ae_eq_value hp u

/-- **Poincaré's inequality on `W^{1,p}_0(Ω)` for `Ω` in a slab** (Brezis, Corollary 9.19, for the
bounded open sets, all of which lie in a slab). For `1 ≤ p ≤ ∞` and `Ω` contained in
`{a ≤ x i ≤ b}`, every `u ∈ W^{1,p}_0(Ω)` obeys `‖u‖_p ≤ (b - a) ‖∇u‖_p`. -/
theorem w1p0_norm_value_le_gradient_of_subset_slab
    {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {p : ENNReal} [Fact (1 ≤ p)]
    {i : Fin (n + 1)} {a b : ℝ} (hab : a ≤ b)
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i ∈ Icc a b)
    {u : W1p volume Omega p} (hu : u ∈ w1p0Submodule volume Omega p) :
    ‖TauCeti.W1p.value u‖ ≤ (b - a) * ‖TauCeti.W1p.gradient u‖ :=
  poincare_w1p0_of_subset_slab hab hOmega hu

/-- **Poincaré's inequality on `W^{1,p}_0(Ω)` for bounded `Ω`** (Brezis, Corollary 9.19). For
`1 ≤ p ≤ ∞` and bounded open `Ω ⊆ ℝ^(n+1)` there is `C` with `‖u‖_p ≤ C ‖∇u‖_p` for every
`u ∈ W^{1,p}_0(Ω)`. Brezis has `p < ∞`; the slab theorem gives `p = ∞` as well. -/
theorem w1p0_norm_value_le_gradient_of_isBounded
    {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {p : ENNReal} [Fact (1 ≤ p)]
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ C : ℝ, ∀ u : W1p volume Omega p, u ∈ w1p0Submodule volume Omega p →
      ‖TauCeti.W1p.value u‖ ≤ C * ‖TauCeti.W1p.gradient u‖ := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  refine ⟨max R 0 - -max R 0, fun u hu => ?_⟩
  refine w1p0_norm_value_le_gradient_of_subset_slab (i := 0) (a := -max R 0) (b := max R 0)
    (by linarith) (fun x hx => ?_) hu
  have h1 : ‖x‖ ≤ max R 0 := by
    have := hR hx
    rw [mem_closedBall_zero_iff] at this
    exact this.trans (le_max_left _ _)
  have h2 : |x 0| ≤ ‖x‖ := by
    simpa using PiLp.norm_apply_le x 0
  exact abs_le.mp (h2.trans h1)

/-- **Morrey's embedding into `L^∞`** (Brezis, Theorem 9.12, inequality (24)). For `n < p < ∞`
there is `C` such that every `u ∈ W^{1,p}(E)` agrees almost everywhere with a function `g` with
`|g x| ≤ C ‖u‖_{W^{1,p}}` for all `x`. -/
theorem w1p_exists_bound_ae_eq_value_wholeSpace
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : (finrank ℝ E : ℝ≥0) < p) :
    ∃ C : ℝ, ∀ u : W1p mu ⊤ (p : ℝ≥0∞), ∃ g : E → ℝ,
      TauCeti.W1p.value u =ᵐ[mu] g ∧ ∀ x, |g x| ≤ C * ‖u‖ := by
  refine ⟨‖(morreyEmbedding (mu := mu) hp)‖, fun u => ⟨morreyEmbedding hp u,
    value_ae_eq_morreyEmbedding hp u, fun x => ?_⟩⟩
  have h1 : |(morreyEmbedding hp u) x| ≤ ‖morreyEmbedding hp u‖ := by
    have h3 := (morreyEmbedding hp u).toBoundedContinuousFunction.norm_coe_le_norm x
    have h2 := TauCeti.HolderSpace.norm_toBoundedContinuousFunction_le (morreyEmbedding hp u)
    rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply, Real.norm_eq_abs] at h3
    exact h3.trans h2
  exact h1.trans ((morreyEmbedding hp).le_opNorm u)

/-- **Morrey's estimate at `p = ∞`** (Brezis, Theorem 9.12, inequality (25), `α = 1`). There is `C`
such that every `u ∈ W^{1,∞}(E)` agrees almost everywhere with a function `g` with
`|g x - g y| ≤ C ‖∇u‖_∞ |x - y|` for all `x`, `y`. -/
theorem w1p_exists_lipschitz_ae_eq_value_wholeSpace
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] :
    ∃ C : ℝ, ∀ u : W1p mu ⊤ ⊤, ∃ g : E → ℝ,
      TauCeti.W1p.value u =ᵐ[mu] g ∧
        ∀ x y, |g x - g y| ≤ C * ‖TauCeti.W1p.gradient u‖ * dist x y := by
  obtain ⟨C, hCpos, hC⟩ := w1p_exists_dist_preciseRepresentative_le (mu := mu) (p := ⊤)
    (by simp)
  refine ⟨C, fun u => ⟨TauCeti.MeasureTheory.preciseRepresentative mu (TauCeti.W1p.value u),
    ?_, fun x y => ?_⟩⟩
  · simpa using w1p_ae_eq_preciseRepresentative u
  · have h := hC u (x := x) (y := y) (by simp)
    have hexp : (((1 : ℝ≥0∞) - (finrank ℝ E : ℝ≥0∞) / ⊤).toNNReal : ℝ) = 1 := by simp
    rw [hexp, Real.rpow_one] at h
    have hle : (eLpNorm (TauCeti.W1p.gradient u) ⊤
        (mu.restrict (Metric.ball x (2 * dist x y)))).toReal ≤ ‖TauCeti.W1p.gradient u‖ := by
      rw [Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      exact eLpNorm_mono_measure _ (Measure.restrict_mono (Set.subset_univ _) le_rfl)
    rw [Real.dist_eq] at h
    refine h.trans ?_
    gcongr


/-- `innerSL` is injective. -/
private theorem innerSL_injective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Function.Injective (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := fun a b h => by
  have h1 : inner ℝ a (a - b) = inner ℝ b (a - b) := by
    simpa using congrArg (fun f : E →L[ℝ] ℝ => f (a - b)) h
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, h1, sub_self]

/-- **Differentiation of a composition** (Brezis, Proposition 9.5), on `W^{1,p}(Ω)` for
`1 ≤ p ≤ ∞`. If `F ∈ C¹(ℝ)`, `F 0 = 0` and `|F'| ≤ M`, then for `u ∈ W^{1,p}(Ω)` there is
`v ∈ W^{1,p}(Ω)` whose value is `F ∘ u` and whose weak gradient is `F'(u) ∇u`. -/
theorem w1p_exists_comp_contDiff
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    {M : ℝ} (hM : ∀ t, |deriv F t| ≤ M) (u : W1p mu Omega p) :
    ∃ v : W1p mu Omega p,
      (TauCeti.W1p.value v : E → ℝ) =ᵐ[mu.restrict Omega] (fun x => F (TauCeti.W1p.value u x)) ∧
      (TauCeti.W1p.gradient v : E → E) =ᵐ[mu.restrict Omega]
        (fun x => deriv F (TauCeti.W1p.value u x) • TauCeti.W1p.gradient u x) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨hu, hg, hw⟩ := OpenWeak.memW1pOn_of_w1p u
  have hw' := OpenWeak.HasWeakDerivOn.comp_contDiff Omega.isOpen hw hF hM
  have hFm : AEStronglyMeasurable (fun x => F (TauCeti.W1p.value u x)) (mu.restrict Omega) :=
    hF.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hmem : OpenWeak.MemW1pOn mu (Omega : Set E) p (fun x => F (TauCeti.W1p.value u x))
      (fun x => deriv F (TauCeti.W1p.value u x) •
        innerSL ℝ (TauCeti.W1p.gradient u x)) := by
    refine ⟨hu.of_le_mul (c := M) hFm ?_, hg.of_le_mul (c := M) ?_ ?_, hw'⟩
    · filter_upwards with x
      have := OpenWeak.abs_sub_le_of_abs_deriv_le hF hM (TauCeti.W1p.value u x) 0
      simpa [hF0] using this
    · exact ((hF.continuous_deriv le_rfl).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _)).smul hg.aestronglyMeasurable
    · filter_upwards with x
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  obtain ⟨v, hv1, hv2⟩ := OpenWeak.exists_w1p_of_memW1pOn hmem
  refine ⟨v, hv1, ?_⟩
  filter_upwards [hv2] with x hx
  refine innerSL_injective ?_
  rw [hx]
  simp

/-- **Change of variables** (Brezis, Proposition 9.6), on `W^{1,p}` for `1 ≤ p ≤ ∞`. Let `Ψ` be
a bijection of the open set `U` onto the open set `V`, of class `C¹` on `U`, with inverse `g` of
class `C¹` on `V`, and with bounded derivatives `‖DΨ‖ ≤ M` on `U` and `‖Dg‖ ≤ K` on `V`. For
`u ∈ W^{1,p}(V)` there is `w ∈ W^{1,p}(U)` with value `u ∘ Ψ` and weak gradient
`(DΨ)ᵀ (∇u ∘ Ψ)`, that is `∂_{y_j}(u ∘ Ψ) = Σ_i (∂_{x_i} u ∘ Ψ) ∂_{y_j} Ψ_i`. -/
theorem w1p_exists_comp_c1Diffeo
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {U V : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {Ψ g : E → E}
    (hΨ : ContDiffOn ℝ 1 Ψ U) (hg : ContDiffOn ℝ 1 g V)
    (hgΨ : ∀ x ∈ (U : Set E), g (Ψ x) = x) (hΨg : ∀ y ∈ (V : Set E), Ψ (g y) = y)
    (hΨmaps : ∀ x ∈ (U : Set E), Ψ x ∈ (V : Set E)) (hgmaps : ∀ y ∈ (V : Set E), g y ∈ (U : Set E))
    {M K : ℝ≥0} (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Ψ x‖ ≤ M)
    (hK : ∀ y ∈ (V : Set E), ‖fderiv ℝ g y‖ ≤ K) (u : W1p mu V p) :
    ∃ w : W1p mu U p,
      (TauCeti.W1p.value w : E → ℝ) =ᵐ[mu.restrict U] (fun x => TauCeti.W1p.value u (Ψ x)) ∧
      (TauCeti.W1p.gradient w : E → E) =ᵐ[mu.restrict U]
        (fun x => (fderiv ℝ Ψ x).adjoint (TauCeti.W1p.gradient u (Ψ x))) := by
  -- the derivatives are inverse to each other
  have hcomp : ∀ x ∈ (U : Set E), (fderiv ℝ g (Ψ x)).comp (fderiv ℝ Ψ x) =
      ContinuousLinearMap.id ℝ E := by
    intro x hx
    have hΨd : DifferentiableAt ℝ Ψ x :=
      (hΨ.differentiableOn one_ne_zero).differentiableAt (U.isOpen.mem_nhds hx)
    have hgd : DifferentiableAt ℝ g (Ψ x) :=
      (hg.differentiableOn one_ne_zero).differentiableAt (V.isOpen.mem_nhds (hΨmaps x hx))
    have h1 := (hgd.hasFDerivAt.comp x hΨd.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (g ∘ Ψ) x = ContinuousLinearMap.id ℝ E := by
      have : (g ∘ Ψ) =ᶠ[nhds x] id := by
        filter_upwards [U.isOpen.mem_nhds hx] with y hy using hgΨ y hy
      rw [this.fderiv_eq]
      exact fderiv_id
    rw [← h1, h2]
  have hdetprod : ∀ x ∈ (U : Set E),
      (fderiv ℝ g (Ψ x)).det * (fderiv ℝ Ψ x).det = 1 := fun x hx => by
    have h := congrArg ContinuousLinearMap.det (hcomp x hx)
    simp only [ContinuousLinearMap.det] at h
    rw [show (((fderiv ℝ g (Ψ x)).comp (fderiv ℝ Ψ x) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (fderiv ℝ g (Ψ x) : E →ₗ[ℝ] E) ∘ₗ (fderiv ℝ Ψ x : E →ₗ[ℝ] E) from rfl,
      LinearMap.det_comp] at h
    simpa using h
  have hdet0 : ∀ x ∈ (U : Set E), (fderiv ℝ Ψ x).det ≠ 0 := fun x hx h0 => by
    have := hdetprod x hx
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  set K' : ℝ≥0 := max K 1 with hK'
  have hK'pos : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c : ℝ≥0 := (K' ^ Module.finrank ℝ E)⁻¹ with hc
  have hcpos : 0 < c := inv_pos.2 (pow_pos hK'pos _)
  have hdet : ∀ x ∈ (U : Set E), (c : ℝ) ≤ |(fderiv ℝ Ψ x).det| := by
    intro x hx
    have h1 : |(fderiv ℝ g (Ψ x)).det| ≤ (K' : ℝ) ^ Module.finrank ℝ E :=
      (AnalysisBase.Domains.abs_det_le_opNorm_pow _).trans (by
        gcongr
        exact (hK _ (hΨmaps x hx)).trans (by simp [hK']))
    have h2 : |(fderiv ℝ g (Ψ x)).det| * |(fderiv ℝ Ψ x).det| = 1 := by
      rw [← abs_mul, hdetprod x hx, abs_one]
    have h3 : 0 < |(fderiv ℝ Ψ x).det| := abs_pos.2 (hdet0 x hx)
    have hT : (0 : ℝ) < (K' : ℝ) ^ Module.finrank ℝ E := pow_pos (by exact_mod_cast hK'pos) _
    rw [hc]
    push_cast
    rw [inv_le_iff_one_le_mul₀' hT, ← h2]
    exact mul_le_mul_of_nonneg_right h1 h3.le
  have hdiffeo : OpenWeak.C1DiffeoOn Ψ (U : Set E) (V : Set E) :=
    { isOpen_source := U.isOpen
      contDiffOn := hΨ
      injOn := fun a ha b hb hab => by rw [← hgΨ a ha, ← hgΨ b hb, hab]
      image_eq := Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hΨmaps x hx)
        (fun y hy => ⟨g y, hgmaps y hy, hΨg y hy⟩)
      det_ne_zero := hdet0 }
  obtain ⟨hmem, -, -⟩ := OpenWeak.MemW1pOn.comp_c1Diffeo hdiffeo hcpos hM hdet
    (OpenWeak.memW1pOn_of_w1p u)
  obtain ⟨w, hw1, hw2⟩ := OpenWeak.exists_w1p_of_memW1pOn hmem
  refine ⟨w, hw1, ?_⟩
  filter_upwards [hw2] with x hx
  refine innerSL_injective ?_
  rw [hx]
  ext v
  simp [ContinuousLinearMap.adjoint_inner_left]

end AnalysisBase.Sobolev
