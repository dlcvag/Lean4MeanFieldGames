/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.TransitionDensity
import AnalysisBase.Interface.PiWithDensity
import AnalysisBase.Stochastic.BrownianMotionGaussian

/-!
# The finite-dimensional laws of Brownian motion

Øksendal, *Stochastic Differential Equations*, (2.2.1)–(2.2.2), describes the finite-dimensional
laws of an `n`-dimensional Brownian motion `B` started at `x` through the transition density
`p(t, x, y) = (2πt)^{-n/2} exp(-|x - y|² / 2t)`: for `0 = t₀ < t₁ < ⋯ < t_k` and Borel sets
`F₁, …, F_k`,
`P(B_{t₁} ∈ F₁, …, B_{t_k} ∈ F_k) = ∫_{F₁ × ⋯ × F_k} p(t₁, x, x₁) ⋯ p(t_k - t_{k-1}, x_{k-1}, x_k)`.
The book takes this as the definition. Here Brownian motion is defined in coordinates
(`AnalysisBase.Stochastic.IsPreBrownianMotion`), and the formula is proved.

The density is a product of one-dimensional Gaussian densities, one for each coordinate. So a random
vector whose coordinates are independent Gaussians of variance `v` has the density `p(v, m, ·)`,
which gives the laws of `B_t` and of the increments `B_u - B_s`. The increments over consecutive
intervals are independent, so their joint law is the product of these densities. The values
`B_{t₁}, …, B_{t_k}` are the positions of the walk started at `x` with these increments as steps.
This walk preserves Lebesgue measure on `(ℝⁿ)ᵏ`, as an induction on `k` shows, and changing
variables gives the formula. No determinant is computed.

## Main definitions

* `AnalysisBase.Stochastic.partialSumsFrom`: the walk started at `x` with steps `z₀, …, z_{k-1}`.

## Main results

* `AnalysisBase.Stochastic.lintegral_transitionDensity`: `∫ p(t, x, y) dy = 1` for `t > 0`.
* `AnalysisBase.Stochastic.IsPreBrownianMotion.map_eval_eq_withDensity`: for `t > 0`, the law of
  `B_t` has the density `p(t, x, ·)`.
* `AnalysisBase.Stochastic.IsPreBrownianMotion.map_sub_eq_withDensity`: for `s < u`, the law of
  `B_u - B_s` has the density `p(u - s, 0, ·)`.
* `AnalysisBase.Stochastic.IsPreBrownianMotion.measure_forall_mem_eq_lintegral`: Øksendal's
  (2.2.2).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace AnalysisBase.Stochastic

section TransitionDensity

/-- For `v > 0` the transition density is a product of one-dimensional Gaussian densities:
`p(v, m, y) = ∏ᵢ (2πv)^{-1/2} exp(-(yᵢ - mᵢ)² / 2v)`. -/
theorem transitionDensity_eq_prod_gaussianPDFReal (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0)
    (m y : EuclideanSpace ℝ (Fin n)) :
    transitionDensity n v m y = ∏ i, gaussianPDFReal (m i) v (y i) := by
  have hv' : (0 : ℝ) < v := by positivity
  have h2 : (0 : ℝ) < 2 * π * v := by positivity
  simp only [transitionDensity, gaussianPDFReal, Finset.prod_mul_distrib, ← Real.exp_sum,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2.le, ← Real.rpow_natCast, ← Real.rpow_mul h2.le]
    ring_nf
  · congr 1
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_div, Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    ring

/-- The transition density is invariant under translations: `p(t, 0, y - x) = p(t, x, y)`. -/
theorem transitionDensity_zero_sub (n : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    transitionDensity n t 0 (y - x) = transitionDensity n t x y := by
  simp only [transitionDensity, zero_sub, neg_sub]

/-- The law of a vector of independent Gaussian coordinates `N(mᵢ, v)`, `v > 0`, moved to the
Euclidean space, has the density `p(v, m, ·)` with respect to Lebesgue measure. -/
theorem map_toLp_pi_gaussianReal (n : ℕ) {v : ℝ≥0} (hv : v ≠ 0) (m : EuclideanSpace ℝ (Fin n)) :
    (Measure.pi fun i ↦ gaussianReal (m i) v).map (WithLp.toLp 2) =
      volume.withDensity fun y ↦ ENNReal.ofReal (transitionDensity n v m y) := by
  have : ∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF (m i) v)) := fun i ↦ by
    rw [← gaussianReal_of_var_ne_zero _ hv]
    infer_instance
  have hpi : (Measure.pi fun i ↦ gaussianReal (m i) v) =
      (volume : Measure (Fin n → ℝ)).withDensity fun z ↦ ∏ i, gaussianPDF (m i) v (z i) := by
    simp_rw [gaussianReal_of_var_ne_zero _ hv]
    exact Upstream.pi_withDensity (fun _ ↦ volume) fun i ↦ measurable_gaussianPDF _ _
  have hmeas : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    WithLp.measurable_toLp 2 _
  rw [hpi]
  ext s hs
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs,
    ← (PiLp.volume_preserving_toLp (Fin n)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  refine setLIntegral_congr_fun (hmeas hs) fun z _ ↦ ?_
  rw [transitionDensity_eq_prod_gaussianPDFReal n hv, ENNReal.ofReal_prod_of_nonneg
    fun i _ ↦ (gaussianPDFReal_pos _ _ _ hv).le]
  rfl

/-- **The transition density is a probability density** (Øksendal, Section 2.2, before (2.2.2)):
`∫ p(t, x, y) dy = 1` for `t > 0`. -/
theorem lintegral_transitionDensity (n : ℕ) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y, ENNReal.ofReal (transitionDensity n t x y) = 1 := by
  lift t to ℝ≥0 using ht.le
  have h := map_toLp_pi_gaussianReal n (ne_of_gt (by exact_mod_cast ht)) x
  have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) ↦ μ Set.univ) h
  simp only [Measure.map_apply (WithLp.measurable_toLp 2 _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  exact h1.symm

/-- A random vector of `ℝⁿ` whose coordinates are independent, with laws `N(mᵢ, v)` for some
`v > 0`, has the density `p(v, m, ·)` with respect to Lebesgue measure. -/
theorem map_eq_withDensity_transitionDensity_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} {m : EuclideanSpace ℝ (Fin n)}
    {v : ℝ≥0} (hv : v ≠ 0) (hlaw : ∀ i, HasLaw (fun ω ↦ X ω i) (gaussianReal (m i) v) P)
    (hind : iIndepFun (fun i ω ↦ X ω i) P) :
    P.map X = volume.withDensity fun y ↦ ENNReal.ofReal (transitionDensity n v m y) := by
  rw [← map_toLp_pi_gaussianReal n hv m, ← (hind.hasLaw_pi hlaw).map_eq,
    AEMeasurable.map_map_of_aemeasurable (WithLp.measurable_toLp 2 _).aemeasurable
      (hind.hasLaw_pi hlaw).aemeasurable]
  rfl

end TransitionDensity

section PartialSums

variable {E : Type*} [AddCommGroup E]

/-- The **walk started at `x` with steps `z = (z₀, …, z_{k-1})`**: the sequence of its positions
`x + z₀, x + z₀ + z₁, …, x + z₀ + ⋯ + z_{k-1}`, that is, the partial sums of `z` started at `x`. -/
def partialSumsFrom : {k : ℕ} → E → (Fin k → E) → Fin k → E
  | 0, _, _ => Fin.elim0
  | _ + 1, x, z => Fin.cons (x + z 0) (partialSumsFrom (x + z 0) (Fin.tail z))

/-- The walk takes its first step, and then walks on from where it is. -/
theorem partialSumsFrom_succ {k : ℕ} (x : E) (z : Fin (k + 1) → E) :
    partialSumsFrom x z = Fin.cons (x + z 0) (partialSumsFrom (x + z 0) (Fin.tail z)) :=
  rfl

/-- The walk `partialSumsFrom x z` moves by `z j` at step `j`: subtracting from each position the
one before it, with `x` before the first, gives back the steps. -/
theorem partialSumsFrom_sub_cons {k : ℕ} (x : E) (z : Fin k → E) (j : Fin k) :
    partialSumsFrom x z j - (Fin.cons x (partialSumsFrom x z) : Fin (k + 1) → E) j.castSucc =
      z j := by
  induction k generalizing x with
  | zero => exact j.elim0
  | succ k ih =>
    cases j using Fin.cases with
    | zero => simp [partialSumsFrom_succ]
    | succ j =>
      rw [← Fin.succ_castSucc, Fin.cons_succ, partialSumsFrom_succ, Fin.cons_succ]
      exact ih _ _ j

/-- **Telescoping**: the walk started at `b 0` whose steps are the differences `b (j + 1) - b j`
visits `b 1, …, b k`. -/
theorem partialSumsFrom_sub_eq {k : ℕ} (b : Fin (k + 1) → E) :
    partialSumsFrom (b 0) (fun j ↦ b j.succ - b j.castSucc) = fun j ↦ b j.succ := by
  induction k with
  | zero => funext j; exact j.elim0
  | succ k ih =>
    rw [partialSumsFrom_succ]
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      have h := congrFun (ih (Fin.tail b)) j
      simp only [Fin.tail, Fin.succ_castSucc] at h
      simp only [Fin.cons_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one, add_sub_cancel]
      rw [← h]
      rfl

variable [MeasurableSpace E] [MeasurableAdd₂ E]

/-- `Fin.cons` of two measurable maps is measurable. -/
private lemma measurable_finCons {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {k : ℕ}
    {f : α → β} {g : α → Fin k → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ (Fin.cons (f a) (g a) : Fin (k + 1) → β) := by
  refine Measurable.of_eval fun j ↦ ?_
  cases j using Fin.cases with
  | zero => simpa using hf
  | succ j =>
    simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp hg

/-- The walk depends measurably on its starting point and its steps together. -/
theorem measurable_partialSumsFrom (k : ℕ) :
    Measurable fun p : E × (Fin k → E) ↦ partialSumsFrom p.1 p.2 := by
  induction k with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ k ih =>
    have h0 : Measurable fun p : E × (Fin (k + 1) → E) ↦ p.1 + p.2 0 :=
      measurable_fst.add ((measurable_pi_apply 0).comp measurable_snd)
    have h1 : Measurable fun p : E × (Fin (k + 1) → E) ↦ Fin.tail p.2 :=
      Measurable.of_eval fun j : Fin k ↦ (measurable_pi_apply j.succ).comp measurable_snd
    exact measurable_finCons h0 (ih.comp (h0.prodMk h1))

variable (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]

/-- **The walk preserves the product measure.** For a translation invariant measure `μ`, the walk
started at any `x` maps the product measure `μ ^ k` of the steps to itself. -/
theorem measurePreserving_partialSumsFrom (k : ℕ) (x : E) :
    MeasurePreserving (partialSumsFrom x) (Measure.pi fun _ : Fin k ↦ μ)
      (Measure.pi fun _ : Fin k ↦ μ) := by
  induction k generalizing x with
  | zero =>
    have h : (partialSumsFrom x : (Fin 0 → E) → Fin 0 → E) = id :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [h]
    exact MeasurePreserving.id _
  | succ k ih =>
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0
    have hskew : MeasurePreserving
        (fun p : E × (Fin k → E) ↦ (x + p.1, partialSumsFrom (x + p.1) p.2))
        (μ.prod (Measure.pi fun _ : Fin k ↦ μ)) (μ.prod (Measure.pi fun _ : Fin k ↦ μ)) := by
      refine (measurePreserving_add_left μ x).skew_product
        (g := fun a ↦ partialSumsFrom (x + a)) ?_ (ae_of_all _ fun a ↦ (ih (x + a)).map_eq)
      exact (measurable_partialSumsFrom k).comp
        ((measurable_const.add measurable_fst).prodMk measurable_snd)
    have h := (he.symm _).comp (hskew.comp he)
    convert h using 1
    funext z
    simp [partialSumsFrom_succ]

variable [MeasurableSub₂ E]

/-- **Change of variables along the walk.** If the steps have the density `h` with respect to
`μ ^ k`, the positions of the walk started at `x` have the density `y ↦ h(y₁ - x, y₂ - y₁, …)`. -/
theorem map_partialSumsFrom_withDensity (k : ℕ) (x : E) {h : (Fin k → E) → ℝ≥0∞}
    (hh : Measurable h) :
    ((Measure.pi fun _ : Fin k ↦ μ).withDensity h).map (partialSumsFrom x) =
      (Measure.pi fun _ : Fin k ↦ μ).withDensity fun y ↦
        h fun j ↦ y j - (Fin.cons x y : Fin (k + 1) → E) j.castSucc := by
  have hΦ := measurePreserving_partialSumsFrom μ k x
  have hΨ : Measurable fun y : Fin k → E ↦
      fun j ↦ y j - (Fin.cons x y : Fin (k + 1) → E) j.castSucc :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply j).sub
      ((measurable_pi_apply j.castSucc).comp (measurable_finCons measurable_const measurable_id))
  ext s hs
  have key := hΦ.setLIntegral_comp_preimage hs (hh.comp hΨ)
  simp only [Function.comp_apply, partialSumsFrom_sub_cons] at key
  rw [Measure.map_apply hΦ.measurable hs, withDensity_apply _ (hΦ.measurable hs),
    withDensity_apply _ hs, key]

end PartialSums

section BrownianMotion

/-- The value of a pre-Brownian motion at a fixed time is almost everywhere measurable. -/
private lemma IsPreBrownianMotion.aemeasurable_eval {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (t : ℝ≥0) : AEMeasurable (B t) P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t).aemeasurable

/-- **The law of Brownian motion at a fixed time** (Øksendal (2.2.2) with `k = 1`): for `t > 0`,
`B_t` has the density `y ↦ p(t, x, y)` with respect to Lebesgue measure. -/
theorem IsPreBrownianMotion.map_eval_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {t : ℝ≥0} (ht : 0 < t) :
    P.map (B t) = volume.withDensity fun y ↦ ENNReal.ofReal (transitionDensity n t x y) := by
  refine map_eq_withDensity_transitionDensity_of_iIndepFun ht.ne' (fun i ↦ ?_) ?_
  · have h := (hB.isPreBrownianReal_coord i).hasLaw_eval t
    have h2 : HasLaw (fun y : ℝ ↦ y + x i) (gaussianReal (x i) t) (gaussianReal 0 t) :=
      ⟨(measurable_add_const _).aemeasurable, by rw [gaussianReal_map_add_const, zero_add]⟩
    refine (h2.comp h).congr (ae_of_all _ fun ω ↦ ?_)
    simp
  · exact hB.iIndepFun_coord.comp (fun _ f ↦ f t) fun _ ↦ measurable_pi_apply t

/-- **The law of an increment of Brownian motion**: for `s < u`, `B_u - B_s` has the density
`y ↦ p(u - s, 0, y)` with respect to Lebesgue measure (Øksendal, Section 2.2). -/
theorem IsPreBrownianMotion.map_sub_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) {s u : ℝ≥0} (hsu : s < u) :
    P.map (fun ω ↦ B u ω - B s ω) =
      volume.withDensity fun y ↦ ENNReal.ofReal (transitionDensity n ((u : ℝ) - s) 0 y) := by
  have hv : nndist (u : ℝ) (s : ℝ) ≠ 0 := by
    rw [Ne, nndist_eq_zero]
    exact_mod_cast hsu.ne'
  have hcoe : ((nndist (u : ℝ) (s : ℝ) : ℝ≥0) : ℝ) = (u : ℝ) - s := by
    rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hsu.le))]
  rw [← hcoe]
  refine map_eq_withDensity_transitionDensity_of_iIndepFun (m := 0) hv (fun i ↦ ?_) ?_
  · have h := (hB.isPreBrownianReal_coord i).hasLaw_sub u s
    refine h.congr (ae_of_all _ fun ω ↦ ?_)
    simp
  · exact hB.iIndepFun_coord.comp (fun _ f ↦ f u - f s)
      fun _ ↦ (measurable_pi_apply u).sub (measurable_pi_apply s)

/-- **The finite-dimensional laws of Brownian motion** (Øksendal (2.2.2)), for times
`0 = t₀ < t₁ < ⋯ < t_k`, written `t 0 < t 1 < ⋯ < t k`, and Borel sets `F₁, …, F_k`, written
`F 0, …, F (k - 1)`:
`P(B_{t₁} ∈ F₁, …, B_{t_k} ∈ F_k) = ∫_{F₁ × ⋯ × F_k} p(t₁, x, x₁) p(t₂ - t₁, x₁, x₂) ⋯
p(t_k - t_{k-1}, x_{k-1}, x_k) dx₁ ⋯ dx_k`. The point `x₀` of the first factor is the starting
point `x`, which `Fin.cons x y` puts in front of `y = (x₁, …, x_k)`. -/
theorem IsPreBrownianMotion.measure_forall_mem_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    {P : Measure Ω} (hB : IsPreBrownianMotion B x P) {k : ℕ} {t : Fin (k + 1) → ℝ≥0}
    (ht : StrictMono t) (ht0 : t 0 = 0) {F : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hF : ∀ j, MeasurableSet (F j)) :
    P {ω | ∀ j, B (t j.succ) ω ∈ F j} =
      ∫⁻ y in Set.univ.pi F, ∏ j : Fin k, ENNReal.ofReal (transitionDensity n
        (t j.succ - t j.castSucc : ℝ)
        ((Fin.cons x y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) j.castSucc) (y j)) := by
  -- the increments `Z j = B_{t_{j+1}} - B_{t_j}` and their densities
  set Z : Fin k → Ω → EuclideanSpace ℝ (Fin n) := fun j ω ↦ B (t j.succ) ω - B (t j.castSucc) ω
    with hZ
  have hZm : ∀ j, AEMeasurable (Z j) P := fun j ↦
    (hB.aemeasurable_eval _).sub (hB.aemeasurable_eval _)
  have hf : ∀ j : Fin k, Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (transitionDensity n ((t j.succ : ℝ) - t j.castSucc) 0 y) := fun j ↦ by
    unfold transitionDensity
    fun_prop
  -- the increments are independent, so their joint law is the product of their laws
  have hlawZ : P.map (fun ω j ↦ Z j ω) =
      (Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin n)))).withDensity
        fun z ↦ ∏ j, ENNReal.ofReal (transitionDensity n ((t j.succ : ℝ) - t j.castSucc) 0
          (z j)) := by
    have hlawj : ∀ j : Fin k, P.map (Z j) = volume.withDensity fun y ↦
        ENNReal.ofReal (transitionDensity n ((t j.succ : ℝ) - t j.castSucc) 0 y) :=
      fun j ↦ hB.map_sub_eq_withDensity (ht j.castSucc_lt_succ)
    rw [(hB.hasIndepIncrements k t ht.monotone).map_fun_eq_pi_map hZm]
    simp_rw [hlawj]
    exact Upstream.pi_withDensity (fun _ ↦ volume) hf
  -- the values `B_{t_j}` are the positions of the walk started at `x` with steps `Z j`
  have hY : (fun ω j ↦ B (t j.succ) ω) =ᵐ[P] fun ω ↦ partialSumsFrom x fun j ↦ Z j ω := by
    filter_upwards [hB.ae_eq_start] with ω hω
    have h := partialSumsFrom_sub_eq fun i ↦ B (t i) ω
    simp only [ht0, hω] at h
    exact h.symm
  have hZm' : AEMeasurable (fun ω (j : Fin k) ↦ Z j ω) P := AEMeasurable.of_eval hZm
  have hYm : AEMeasurable (fun ω (j : Fin k) ↦ B (t j.succ) ω) P :=
    AEMeasurable.of_eval fun j ↦ hB.aemeasurable_eval _
  have hprod : Measurable fun z : Fin k → EuclideanSpace ℝ (Fin n) ↦
      ∏ j, ENNReal.ofReal (transitionDensity n ((t j.succ : ℝ) - t j.castSucc) 0 (z j)) :=
    Finset.measurable_prod _ fun j _ ↦ (hf j).comp (measurable_pi_apply j)
  have hlawY : P.map (fun ω j ↦ B (t j.succ) ω) =
      (Measure.pi fun _ : Fin k ↦ (volume : Measure (EuclideanSpace ℝ (Fin n)))).withDensity
        fun y ↦ ∏ j, ENNReal.ofReal (transitionDensity n ((t j.succ : ℝ) - t j.castSucc) 0
          (y j - (Fin.cons x y : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) j.castSucc)) := by
    have hcomp : (fun ω ↦ partialSumsFrom x fun j ↦ Z j ω) =
        partialSumsFrom x ∘ fun ω (j : Fin k) ↦ Z j ω := rfl
    rw [Measure.map_congr hY, hcomp, ← AEMeasurable.map_map_of_aemeasurable
      ((measurePreserving_partialSumsFrom volume k x).measurable.aemeasurable) hZm', hlawZ,
      map_partialSumsFrom_withDensity volume k x hprod]
  -- the event is the preimage of a box
  have hset : {ω | ∀ j, B (t j.succ) ω ∈ F j} =
      (fun ω j ↦ B (t j.succ) ω) ⁻¹' Set.univ.pi F := by
    ext ω
    simp
  rw [hset, ← Measure.map_apply_of_aemeasurable hYm (MeasurableSet.univ_pi hF), hlawY,
    withDensity_apply _ (MeasurableSet.univ_pi hF)]
  refine setLIntegral_congr_fun (MeasurableSet.univ_pi hF) fun y _ ↦ ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [transitionDensity_zero_sub]

end BrownianMotion

end AnalysisBase.Stochastic
