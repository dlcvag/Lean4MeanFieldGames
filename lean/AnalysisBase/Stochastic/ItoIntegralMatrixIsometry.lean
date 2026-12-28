/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoDensity
import AnalysisBase.Stochastic.BrownianCrossVariation

/-! # The Itô isometry for a sum of integrals against the coordinates of a Brownian motion

Øksendal, *Stochastic Differential Equations*, Section 3.3, integrates processes against an
`m`-dimensional Brownian motion `B = (B_1, …, B_m)` coordinate by coordinate, and the `L²`
estimates of the existence and uniqueness theorem for SDEs (Theorem 5.2.1) use the Itô isometry
for sums `∑_j ∫_S^T v_j dB_j`. This file proves it from the one-dimensional isometry
(Corollary 3.1.7) and the orthogonality of the integrals against distinct coordinates.

For generators `e 1_{[a, b)}` and `f 1_{[c, d)}` with `a ≤ c`, and coordinates `j ≠ k`, the
increment `B_j(b) - B_j(a)` splits at `c` into an `ℱ_c`-measurable part, whose product with
`e f` is independent of `B_k(d) - B_k(c)`, and an increment `B_j(x) - B_j(c)` after `c`. Splitting
again at the smaller of `x` and `d`, the product of the increments of the two coordinates over a
common interval is a function of the increment of the vector, independent of the past, and has
mean `E[ΔB_j] E[ΔB_k] = 0`, since the coordinates are independent. So the integrals of two
elementary processes against `B_j` and `B_k` are orthogonal in `L²(P)`; by continuity of the
integral and density of the elementary processes in `V(S, T)` (Øksendal, Steps 1–3 of
Section 3.1), so are the integrals of any two processes of `V(S, T)`.

## Main results

* `AnalysisBase.Stochastic.integral_itoIntegral_mul_itoIntegral_of_ne`:
  `E[(∫_S^T f dB_j)(∫_S^T g dB_k)] = 0` for `j ≠ k` and `f, g ∈ V(S, T)`.
* `AnalysisBase.Stochastic.integral_sq_sum_itoIntegral`: the Itô isometry for a sum over the
  coordinates, `E[(∑_j ∫_S^T v_j dB_j)²] = ∑_j E[∫_S^T v_j² dt]`. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal RealInnerProductSpace

namespace AnalysisBase.Stochastic

section Coordinates

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {m : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}

/-- A bounded random variable times increments of two real Brownian motions for `ℱ` is
integrable. -/
private lemma integrable_mul_inc_mul_inc_of_two {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsFilteredPreBrownianReal X ℱ P) (hY : IsFilteredPreBrownianReal Y ℱ P) {Z : Ω → ℝ}
    (hZ : AEStronglyMeasurable Z P) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) (r s t u : ℝ≥0) :
    Integrable (fun ω ↦ Z ω * ((X s ω - X r ω) * (Y u ω - Y t ω))) P :=
  ((hX.memLp_inc r s).integrable_mul (hY.memLp_inc t u)).bdd_mul hZ
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

/-- An `ℱ_u`-measurable random variable is independent of the product of the increments of two
coordinates over `[u, w]`. -/
private lemma indepFun_mul_coord_inc_of_le (hB : IsFilteredPreBrownianMotion B ℱ P)
    {l l' : Fin m} {u w : ℝ≥0} (huw : u ≤ w) {Z : Ω → ℝ} (hZ : Measurable[ℱ u] Z) :
    Z ⟂ᵢ[P] fun ω ↦ (B w ω l - B u ω l) * (B w ω l' - B u ω l') := by
  have hg : Measurable fun x : EuclideanSpace ℝ (Fin m) ↦ x l * x l' :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable.mul
      (EuclideanSpace.proj (𝕜 := ℝ) l').continuous.measurable
  have heq : (fun ω ↦ (B w ω l - B u ω l) * (B w ω l' - B u ω l')) =
      (fun x : EuclideanSpace ℝ (Fin m) ↦ x l * x l') ∘ fun ω ↦ B w ω - B u ω := by
    funext ω
    simp
  rw [heq]
  exact (hB.indepFun_inc huw hZ).comp measurable_id hg

/-- The product of the increments of two distinct coordinates over `[u, w]` is centred. -/
private lemma integral_mul_coord_inc_of_ne (hB : IsFilteredPreBrownianMotion B ℱ P)
    {l l' : Fin m} (hll' : l ≠ l') (u w : ℝ≥0) :
    ∫ ω, (B w ω l - B u ω l) * (B w ω l' - B u ω l') ∂P = 0 := by
  have hl := hB.isFilteredPreBrownianReal_coord l
  have hl' := hB.isFilteredPreBrownianReal_coord l'
  rw [(hB.indepFun_coord_inc_of_ne hll' u w u w).integral_fun_mul_eq_mul_integral
    (hl.measurable_inc u w).aestronglyMeasurable (hl'.measurable_inc u w).aestronglyMeasurable,
    integral_sub (hl.integrable_eval w) (hl.integrable_eval u), hl.integral_eval,
    hl.integral_eval, sub_zero, zero_mul]

/-- `E[Z (B_j(x) - B_j(c)) (B_k(y) - B_k(c))] = 0` for `c ≤ x ≤ y`, `j ≠ k` and a bounded
`ℱ_c`-measurable `Z`. -/
private lemma integral_mul_coord_inc_mul_coord_inc_of_le (hB : IsFilteredPreBrownianMotion B ℱ P)
    {j k : Fin m} (hjk : j ≠ k) {c x y : ℝ≥0} (hcx : c ≤ x) (hxy : x ≤ y) {Z : Ω → ℝ}
    (hZ : Measurable[ℱ c] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) :
    ∫ ω, Z ω * ((B x ω j - B c ω j) * (B y ω k - B c ω k)) ∂P = 0 := by
  have hj := hB.isFilteredPreBrownianReal_coord j
  have hk := hB.isFilteredPreBrownianReal_coord k
  have hZm : AEStronglyMeasurable Z P := (hZ.mono (ℱ.le c) le_rfl).aestronglyMeasurable
  have h1 : Integrable (fun ω ↦ Z ω * ((B x ω j - B c ω j) * (B x ω k - B c ω k))) P :=
    integrable_mul_inc_mul_inc_of_two hj hk hZm hC c x c x
  have h2 : Integrable (fun ω ↦ Z ω * (B x ω j - B c ω j) * (B y ω k - B x ω k)) P :=
    (integrable_mul_inc_mul_inc_of_two hj hk hZm hC c x x y).congr
      (Filter.Eventually.of_forall fun ω ↦ by beta_reduce; ring)
  have hZx : Measurable[ℱ x] fun ω ↦ Z ω * (B x ω j - B c ω j) :=
    (hZ.mono (ℱ.mono hcx) le_rfl).mul
      ((hj.adapted x).sub ((hj.adapted c).mono (ℱ.mono hcx) le_rfl))
  calc ∫ ω, Z ω * ((B x ω j - B c ω j) * (B y ω k - B c ω k)) ∂P
      = ∫ ω, (Z ω * ((B x ω j - B c ω j) * (B x ω k - B c ω k)) +
          Z ω * (B x ω j - B c ω j) * (B y ω k - B x ω k)) ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by beta_reduce; ring)
    _ = 0 := by
      rw [integral_add h1 h2,
        (indepFun_mul_coord_inc_of_le (l := j) (l' := k) hB hcx
          hZ).integral_fun_mul_eq_mul_integral hZm
          ((hj.measurable_inc c x).mul (hk.measurable_inc c x)).aestronglyMeasurable,
        integral_mul_coord_inc_of_ne hB hjk c x, mul_zero, zero_add]
      exact hk.integral_mul_inc hxy hZx

/-- `E[Z (B_j(x) - B_j(c)) (B_k(y) - B_k(c))] = 0` for `c ≤ x`, `c ≤ y`, `j ≠ k` and a bounded
`ℱ_c`-measurable `Z`. -/
private lemma integral_mul_coord_inc_mul_coord_inc (hB : IsFilteredPreBrownianMotion B ℱ P)
    {j k : Fin m} (hjk : j ≠ k) {c x y : ℝ≥0} (hcx : c ≤ x) (hcy : c ≤ y) {Z : Ω → ℝ}
    (hZ : Measurable[ℱ c] Z) {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) :
    ∫ ω, Z ω * ((B x ω j - B c ω j) * (B y ω k - B c ω k)) ∂P = 0 := by
  rcases le_total x y with hxy | hyx
  · exact integral_mul_coord_inc_mul_coord_inc_of_le hB hjk hcx hxy hZ hC
  · refine (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)).trans
      (integral_mul_coord_inc_mul_coord_inc_of_le hB hjk.symm hcy hyx hZ hC)
    beta_reduce
    ring

/-- `E[e₁ (B_j(b) - B_j(a)) e₂ (B_k(d) - B_k(c))] = 0` for `a ≤ c ≤ d`, `j ≠ k`, a bounded
`ℱ_a`-measurable `e₁` and a bounded `ℱ_c`-measurable `e₂`. -/
private lemma integral_gen_mul_gen_of_le (hB : IsFilteredPreBrownianMotion B ℱ P) {j k : Fin m}
    (hjk : j ≠ k) {a b c d : ℝ≥0} (hac : a ≤ c) (hcd : c ≤ d) {e₁ e₂ : Ω → ℝ}
    (he₁ : Measurable[ℱ a] e₁) (he₂ : Measurable[ℱ c] e₂) {C₁ C₂ : ℝ}
    (hC₁ : ∀ ω, |e₁ ω| ≤ C₁) (hC₂ : ∀ ω, |e₂ ω| ≤ C₂) :
    ∫ ω, e₁ ω * (B b ω j - B a ω j) * (e₂ ω * (B d ω k - B c ω k)) ∂P = 0 := by
  have hj := hB.isFilteredPreBrownianReal_coord j
  have hk := hB.isFilteredPreBrownianReal_coord k
  have hZ : Measurable[ℱ c] fun ω ↦ e₁ ω * e₂ ω := (he₁.mono (ℱ.mono hac) le_rfl).mul he₂
  have hC : ∀ ω, |e₁ ω * e₂ ω| ≤ C₁ * C₂ := fun ω ↦ by
    rw [abs_mul]
    exact mul_le_mul (hC₁ ω) (hC₂ ω) (abs_nonneg _) ((abs_nonneg _).trans (hC₁ ω))
  have hZm : AEStronglyMeasurable (fun ω ↦ e₁ ω * e₂ ω) P :=
    (hZ.mono (ℱ.le c) le_rfl).aestronglyMeasurable
  have hsplit : ∀ ω, B b ω j - B a ω j =
      (B (min b c) ω j - B a ω j) + (B (max b c) ω j - B c ω j) := by
    intro ω
    rcases le_total b c with h | h
    · rw [min_eq_left h, max_eq_right h]
      ring
    · rw [min_eq_right h, max_eq_left h]
      ring
  have hZ1 : Measurable[ℱ c] fun ω ↦ e₁ ω * e₂ ω * (B (min b c) ω j - B a ω j) :=
    hZ.mul (((hj.adapted _).mono (ℱ.mono (min_le_right b c)) le_rfl).sub
      ((hj.adapted a).mono (ℱ.mono hac) le_rfl))
  have h1 : Integrable
      (fun ω ↦ e₁ ω * e₂ ω * (B (min b c) ω j - B a ω j) * (B d ω k - B c ω k)) P :=
    (integrable_mul_inc_mul_inc_of_two hj hk hZm hC a (min b c) c d).congr
      (Filter.Eventually.of_forall fun ω ↦ by beta_reduce; ring)
  have h2 : Integrable
      (fun ω ↦ e₁ ω * e₂ ω * ((B (max b c) ω j - B c ω j) * (B d ω k - B c ω k))) P :=
    integrable_mul_inc_mul_inc_of_two hj hk hZm hC c (max b c) c d
  calc ∫ ω, e₁ ω * (B b ω j - B a ω j) * (e₂ ω * (B d ω k - B c ω k)) ∂P
      = ∫ ω, (e₁ ω * e₂ ω * (B (min b c) ω j - B a ω j) * (B d ω k - B c ω k) +
          e₁ ω * e₂ ω * ((B (max b c) ω j - B c ω j) * (B d ω k - B c ω k))) ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          beta_reduce
          rw [hsplit ω]
          ring)
    _ = 0 := by
      rw [integral_add h1 h2, hk.integral_mul_inc hcd hZ1,
        integral_mul_coord_inc_mul_coord_inc hB hjk (le_max_right b c) hcd hZ hC, add_zero]

variable {S T : ℝ≥0}

/-- For generators `γ, η` and coordinates `j ≠ k`,
`E[γ.e (B_j(γ.b) - B_j(γ.a)) η.e (B_k(η.b) - B_k(η.a))] = 0`. -/
private lemma integral_gen_mul_gen (hB : IsFilteredPreBrownianMotion B ℱ P) {j k : Fin m}
    (hjk : j ≠ k) (γ η : ElementaryGen ℱ S T) :
    ∫ ω, γ.e ω * (B γ.b ω j - B γ.a ω j) * (η.e ω * (B η.b ω k - B η.a ω k)) ∂P = 0 := by
  obtain ⟨Cγ, hCγ⟩ := γ.bounded_e
  obtain ⟨Cη, hCη⟩ := η.bounded_e
  rcases le_total γ.a η.a with h | h
  · exact integral_gen_mul_gen_of_le hB hjk h η.a_le_b γ.measurable_e η.measurable_e hCγ hCη
  · refine (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)).trans
      (integral_gen_mul_gen_of_le (b := η.b) hB hjk.symm h γ.a_le_b η.measurable_e
        γ.measurable_e hCη hCγ)
    beta_reduce
    ring

/-- The inner product in `L²(P)` of the integrals of two generators against two coordinates. -/
private lemma inner_integral_coord (hB : IsFilteredPreBrownianMotion B ℱ P)
    (γ η : ElementaryGen ℱ S T) (j k : Fin m) :
    ⟪γ.integral (fun t ω ↦ B t ω j) P, η.integral (fun t ω ↦ B t ω k) P⟫ =
      ∫ ω, γ.e ω * (B γ.b ω j - B γ.a ω j) * (η.e ω * (B η.b ω k - B η.a ω k)) ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [γ.integral_ae_eq (hB.isFilteredPreBrownianReal_coord j),
    η.integral_ae_eq (hB.isFilteredPreBrownianReal_coord k)] with ω hγ hη
  rw [hγ, hη]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The integrals of two elementary processes against distinct coordinates are orthogonal in
`L²(P)`. -/
private lemma inner_elementaryIntegral_coord (hB : IsFilteredPreBrownianMotion B ℱ P)
    {j k : Fin m} (hjk : j ≠ k) (φ ψ : ElementaryGen ℱ S T →₀ ℝ) :
    ⟪elementaryIntegral (fun t ω ↦ B t ω j) ℱ P S T φ,
      elementaryIntegral (fun t ω ↦ B t ω k) ℱ P S T ψ⟫ = 0 := by
  simp only [elementaryIntegral, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right, inner_integral_coord hB,
    integral_gen_mul_gen hB hjk, mul_zero, Finset.sum_const_zero]

/-- The integrals of two classes of the closure of the elementary processes against distinct
coordinates are orthogonal in `L²(P)`. -/
theorem inner_itoIntegralCLM_coord (hB : IsFilteredPreBrownianMotion B ℱ P) {j k : Fin m}
    (hjk : j ≠ k) (F G : elementaryClosure ℱ P S T) :
    ⟪itoIntegralCLM (fun t ω ↦ B t ω j) ℱ P S T F,
      itoIntegralCLM (fun t ω ↦ B t ω k) ℱ P S T G⟫ = 0 := by
  have hj := hB.isFilteredPreBrownianReal_coord j
  have hk := hB.isFilteredPreBrownianReal_coord k
  refine (denseRange_elementaryEmbedding_codRestrict ℱ P S T).induction_on₂
    (p := fun F G ↦ ⟪itoIntegralCLM (fun t ω ↦ B t ω j) ℱ P S T F,
      itoIntegralCLM (fun t ω ↦ B t ω k) ℱ P S T G⟫ = 0) ?_ ?_ F G
  · exact isClosed_eq (((itoIntegralCLM _ ℱ P S T).continuous.comp continuous_fst).inner
      ((itoIntegralCLM _ ℱ P S T).continuous.comp continuous_snd)) continuous_const
  · intro φ ψ
    exact (congrArg₂ (fun x y : Lp ℝ 2 P ↦ ⟪x, y⟫) (itoIntegralCLM_elementaryEmbedding hj φ)
      (itoIntegralCLM_elementaryEmbedding hk ψ)).trans (inner_elementaryIntegral_coord hB hjk φ ψ)

end Coordinates

/-- The Itô integral of a square integrable process whose class lies in the closure of the
elementary processes is `itoIntegralCLM` at that class. -/
private lemma itoIntegral_eq_itoIntegralCLM_of_mem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P))
    (hcl : hf.toLp _ ∈ elementaryClosure ℱ P S T) :
    itoIntegral B ℱ P S T f = itoIntegralCLM B ℱ P S T ⟨hf.toLp _, hcl⟩ := by
  rw [itoIntegral, dite_eq_left hf, dite_eq_left hcl]

/-- **The integrals against distinct coordinates are orthogonal**: for an `m`-dimensional
Brownian motion `B` for `ℱ` and `f, g ∈ V(S, T)`, `E[(∫_S^T f dB_j)(∫_S^T g dB_k)] = 0` for
`j ≠ k`. -/
theorem integral_itoIntegral_mul_itoIntegral_of_ne {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {S T : ℝ≥0} {f g : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P))
    (hgm : Measurable (Function.uncurry g)) (hga : Adapted ℱ g)
    (hg : MemLp (Function.uncurry g) 2 ((timeVolume S T).prod P)) {j k : Fin m} (hjk : j ≠ k) :
    ∫ ω, itoIntegral (fun t ω ↦ B t ω j) ℱ P S T f ω *
      itoIntegral (fun t ω ↦ B t ω k) ℱ P S T g ω ∂P = 0 := by
  have := (hB.isFilteredPreBrownianReal_coord j).isGaussianProcess.isProbabilityMeasure
  have hfcl : hf.toLp _ ∈ elementaryClosure ℱ P S T :=
    (elementaryClosure_eq_itoClass ℱ P S T).ge (mem_itoClass.2 ⟨f, hfm, hfa, hf.coeFn_toLp⟩)
  have hgcl : hg.toLp _ ∈ elementaryClosure ℱ P S T :=
    (elementaryClosure_eq_itoClass ℱ P S T).ge (mem_itoClass.2 ⟨g, hgm, hga, hg.coeFn_toLp⟩)
  rw [itoIntegral_eq_itoIntegralCLM_of_mem hf hfcl, itoIntegral_eq_itoIntegralCLM_of_mem hg hgcl]
  refine Eq.trans ?_ (inner_itoIntegralCLM_coord hB hjk ⟨hf.toLp _, hfcl⟩ ⟨hg.toLp _, hgcl⟩)
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- **The Itô isometry for a sum over the coordinates** (Øksendal, Section 3.3):
`E[(∑_j ∫_S^T v_j dB_j)²] = ∑_j E[∫_S^T v_j² dt]` for `v_j ∈ V(S, T)`. -/
theorem integral_sq_sum_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) {S T : ℝ≥0} {v : Fin m → ℝ≥0 → Ω → ℝ}
    (hvm : ∀ j, Measurable (Function.uncurry (v j))) (hva : ∀ j, Adapted ℱ (v j))
    (hv : ∀ j, MemLp (Function.uncurry (v j)) 2 ((timeVolume S T).prod P)) :
    ∫ ω, (∑ j, itoIntegral (fun t ω ↦ B t ω j) ℱ P S T (v j) ω) ^ 2 ∂P =
      ∑ j, ∫ ω, ∫ t, v j t ω ^ 2 ∂(timeVolume S T) ∂P := by
  have hint : ∀ j k, Integrable (fun ω ↦ itoIntegral (fun t ω ↦ B t ω j) ℱ P S T (v j) ω *
      itoIntegral (fun t ω ↦ B t ω k) ℱ P S T (v k) ω) P := fun j k ↦
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  calc ∫ ω, (∑ j, itoIntegral (fun t ω ↦ B t ω j) ℱ P S T (v j) ω) ^ 2 ∂P
      = ∫ ω, ∑ j, ∑ k, itoIntegral (fun t ω ↦ B t ω j) ℱ P S T (v j) ω *
          itoIntegral (fun t ω ↦ B t ω k) ℱ P S T (v k) ω ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          beta_reduce
          rw [sq, Finset.sum_mul_sum])
    _ = ∑ j, ∑ k, ∫ ω, itoIntegral (fun t ω ↦ B t ω j) ℱ P S T (v j) ω *
          itoIntegral (fun t ω ↦ B t ω k) ℱ P S T (v k) ω ∂P := by
        rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
        exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hint j k
    _ = ∑ j, ∫ ω, ∫ t, v j t ω ^ 2 ∂(timeVolume S T) ∂P := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ integral_itoIntegral_mul_itoIntegral_of_ne hB
            (hvm j) (hva j) (hv j) (hvm k) (hva k) (hv k) (Ne.symm hkj))
          (fun h ↦ absurd (Finset.mem_univ j) h),
          ← integral_sq_itoIntegral (hB.isFilteredPreBrownianReal_coord j) (hvm j) (hva j) (hv j)]
        simp only [sq]

end AnalysisBase.Stochastic
