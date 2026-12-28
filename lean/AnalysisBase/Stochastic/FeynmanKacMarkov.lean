/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.DynkinFormula
import AnalysisBase.Stochastic.StrongMarkovProperty

/-! # The Markov property in the Feynman–Kac formula

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 8.2.1 a). Let `X y` be the Itô
diffusions with the same coefficients started at `y`, let `f` be bounded and measurable, let `q` be
continuous and bounded below, and let `v(t, y) = E^y[exp(-∫_0^t q(X_s) ds) f(X_t)]`. Then `v(t, ·)`
is measurable, and `E^x[v(t, X_r)] = E^x[exp(-∫_0^t q(X_{r+s}) ds) f(X_{r+t})]`.

**Proof.** The functional `exp(-∫_0^t q(w_s) ds) f(w_t)` is in general not measurable on the space
of all paths `w`, with the product σ-algebra, since it depends on uncountably many values of `w`.
So it is approximated. Let `G_k(w)` be the same functional with `w_s` in the integral replaced by
`w` at the grid point `⌊(k+1)s⌋/(k+1)`.

* `G_k` depends on countably many values of `w`, and is measurable. With `C ≤ q` and `|f| ≤ M` it is
  bounded by `exp(|C| t) M`, for every `k`. If `w` is continuous, then `q(w)` is bounded on `[0, t]`
  and the grid points tend to `s`, so `G_k(w) → exp(-∫_0^t q(w_s) ds) f(w_t)` by dominated
  convergence (`exists_measurable_tendsto_exp_neg_mul`).
* The function `y ↦ E^y[G_k(X)]` is measurable, and tends to `v(t, y)` at every `y` by dominated
  convergence, since almost every path is continuous. So `v(t, ·)` is measurable.
* By the Markov property at the time `r`, the law of the path `s ↦ X_{r+s}` is the mixture of the
  laws of the diffusions started at `y`, with `y` distributed as `X_r`. So
  `E^x[E^{X_r}[G_k(X)]] = E^x[G_k(X_{r+·})]`. Let `k → ∞`, by dominated convergence on both sides.

## Main results

* `AnalysisBase.Stochastic.measurable_integral_exp_neg_mul_comp_of_isItoDiffusion`: `v(t, ·)` is
  measurable.
* `AnalysisBase.Stochastic.integral_integral_exp_neg_mul_comp_eq_of_isItoDiffusion`: the Markov
  property. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace AnalysisBase.Stochastic

/-! ### The functional of a path as a limit of measurable ones -/

/-- If `g ≥ C`, then `-∫_0^t g ds ≤ |C| t`. This holds also when `g` is not integrable, where the
integral is `0` by convention. -/
private lemma neg_integral_timeVolume_le {g : ℝ≥0 → ℝ} {C : ℝ} (hg : ∀ s, C ≤ g s) (t : ℝ≥0) :
    -∫ s, g s ∂(timeVolume 0 t) ≤ |C| * t := by
  by_cases hi : Integrable g (timeVolume 0 t)
  · have h : ∫ _s, -|C| ∂(timeVolume 0 t) ≤ ∫ s, g s ∂(timeVolume 0 t) :=
      integral_mono (integrable_const _) hi fun s ↦ (neg_abs_le C).trans (hg s)
    rw [integral_const, smul_eq_mul, measureReal_def, timeVolume_univ, NNReal.coe_zero, sub_zero,
      ENNReal.toReal_ofReal t.coe_nonneg] at h
    linarith [mul_comm (t : ℝ) |C|]
  · rw [integral_undef hi, neg_zero]
    positivity

/-- The grid point `⌊(k+1)s⌋/(k+1)` is at most `s`. -/
private lemma floor_mul_div_le (k : ℕ) (s : ℝ≥0) :
    (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) / (k + 1) ≤ s := by
  rw [div_le_iff₀ (by positivity), mul_comm s]
  exact Nat.floor_le zero_le

/-- The grid points `⌊(k+1)s⌋/(k+1)` tend to `s` as `k → ∞`. -/
private lemma tendsto_floor_mul_div (s : ℝ≥0) :
    Tendsto (fun k : ℕ ↦ (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) / (k + 1)) atTop (𝓝 s) := by
  have h : Tendsto (fun k : ℕ ↦ s - 1 / ((k : ℝ≥0) + 1)) atTop (𝓝 s) := by
    simpa only [tsub_zero] using
      (tendsto_const_nhds (x := s)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun k ↦ ?_)
    fun k ↦ floor_mul_div_le k s
  have hk : (0 : ℝ≥0) < k + 1 := by positivity
  change s - 1 / ((k : ℝ≥0) + 1) ≤ (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) / (k + 1)
  rw [tsub_le_iff_right, ← add_div, le_div_iff₀ hk, mul_comm s]
  exact (Nat.lt_floor_add_one _).le

/-- **The functional `exp(-∫_0^t q(w_s) ds) f(w_t)` of a path is a limit of measurable ones**: there
are functionals `G_k`, measurable for the product σ-algebra on the space of all paths and bounded by
one constant, such that `G_k(w) → exp(-∫_0^t q(w_s) ds) f(w_t)` for every continuous path `w`. -/
private lemma exists_measurable_tendsto_exp_neg_mul {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {f q : E → ℝ} (hf : Measurable f)
    (hfb : ∃ M, ∀ y, |f y| ≤ M) (hq : Continuous q) (hqb : ∃ C, ∀ y, C ≤ q y) (t : ℝ≥0) :
    ∃ (G : ℕ → (ℝ≥0 → E) → ℝ) (K : ℝ), (∀ k, Measurable (G k)) ∧ (∀ k w, |G k w| ≤ K) ∧
      ∀ w, Continuous w → Tendsto (fun k ↦ G k w) atTop
        (𝓝 (Real.exp (-∫ s, q (w s) ∂(timeVolume 0 t)) * f (w t))) := by
  obtain ⟨M, hM⟩ := hfb
  obtain ⟨C, hC⟩ := hqb
  have hfl : ∀ k : ℕ, Measurable fun s : ℝ≥0 ↦ ⌊((k : ℝ≥0) + 1) * s⌋₊ := fun k ↦
    Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  refine ⟨fun k w ↦ Real.exp (-∫ s, q (w ((⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) / (k + 1)))
    ∂(timeVolume 0 t)) * f (w t), Real.exp (|C| * t) * M, fun k ↦ ?_, fun k w ↦ ?_, fun w hw ↦ ?_⟩
  · -- the value of `w` at a point of the grid is jointly measurable, as the grid is countable
    have h1 : Measurable fun p : (ℝ≥0 → E) × ℕ ↦ p.1 ((p.2 : ℝ≥0) / (k + 1)) :=
      measurable_from_prod_countable_left fun j ↦ measurable_pi_apply ((j : ℝ≥0) / (k + 1))
    have h2 : Measurable (Function.uncurry fun (w : ℝ≥0 → E) (s : ℝ≥0) ↦
        q (w ((⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) / (k + 1)))) :=
      hq.measurable.comp (h1.comp (measurable_fst.prodMk ((hfl k).comp measurable_snd)))
    have h3 : Measurable fun w : ℝ≥0 → E ↦
        ∫ s, q (w ((⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) / (k + 1))) ∂(timeVolume 0 t) :=
      (StronglyMeasurable.integral_prod_right h2.stronglyMeasurable).measurable
    exact (Real.measurable_exp.comp h3.neg).mul (hf.comp (measurable_pi_apply t))
  · rw [abs_mul, Real.abs_exp]
    exact mul_le_mul (Real.exp_le_exp.2 (neg_integral_timeVolume_le (fun s ↦ hC _) t)) (hM _)
      (abs_nonneg _) (Real.exp_pos _).le
  · -- `q(w)` is bounded on `[0, t]`, where the grid points stay
    have hqw : Continuous fun s ↦ q (w s) := hq.comp hw
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      hqw.continuousOn
    have hmem : ∀ᵐ s : ℝ≥0 ∂(timeVolume 0 t), s ∈ Set.Icc 0 t := ae_restrict_mem measurableSet_Icc
    have h : Tendsto (fun k : ℕ ↦ ∫ s, q (w ((⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) / (k + 1)))
        ∂(timeVolume 0 t)) atTop (𝓝 (∫ s, q (w s) ∂(timeVolume 0 t))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ K) (fun k ↦ ?_)
        (integrable_const K) (fun k ↦ ?_)
        (.of_forall fun s ↦ (hqw.tendsto s).comp (tendsto_floor_mul_div s))
      · have hm : Measurable fun s : ℝ≥0 ↦ (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) / (k + 1) :=
          (measurable_of_countable fun j : ℕ ↦ (j : ℝ≥0) / (k + 1)).comp (hfl k)
        exact (hqw.measurable.comp hm).aestronglyMeasurable
      · filter_upwards [hmem] with s hs
        exact hK _ ⟨zero_le, (floor_mul_div_le k s).trans hs.2⟩
    exact ((Real.continuous_exp.tendsto _).comp h.neg).mul_const (f (w t))

/-- Let the functionals `G_k` of a path be measurable and bounded by one constant, and let
`G_k(w) → L(w)` for every continuous path `w`. Then `E[G_k(Z)] → E[L(Z)]` for every process `Z` with
almost every path continuous. -/
private lemma tendsto_integral_path_comp {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [MeasurableSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    {G : ℕ → (ℝ≥0 → E) → ℝ} {L : (ℝ≥0 → E) → ℝ} {K : ℝ} (hG : ∀ k, Measurable (G k))
    (hK : ∀ k w, |G k w| ≤ K)
    (hL : ∀ w, Continuous w → Tendsto (fun k ↦ G k w) atTop (𝓝 (L w))) {Z : ℝ≥0 → Ω → E}
    (hZ : ∀ s, Measurable (Z s)) (hZc : ∀ᵐ ω ∂P, Continuous fun s ↦ Z s ω) :
    Tendsto (fun k ↦ ∫ ω, G k (fun s ↦ Z s ω) ∂P) atTop (𝓝 (∫ ω, L (fun s ↦ Z s ω) ∂P)) := by
  have hm : Measurable fun ω s ↦ Z s ω := measurable_pi_iff.2 hZ
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ K)
    (fun k ↦ ((hG k).comp hm).aestronglyMeasurable) (integrable_const K)
    (fun k ↦ .of_forall fun ω ↦ hK k _) (hZc.mono fun ω hω ↦ hL _ hω)

/-! ### The Markov property -/

/-- **The Markov property for bounded measurable functionals of the path**:
`E^x[E^{X_r}[G(X)]] = E^x[G(X_{r+·})]`, for `G` bounded and measurable on the space of all paths. -/
private lemma integral_integral_path_comp_eq {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin m)} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {Y : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin n)}
    (hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P')
    {G : (ℝ≥0 → EuclideanSpace ℝ (Fin n)) → ℝ} (hG : Measurable G) {K : ℝ}
    (hK : ∀ w, |G w| ≤ K) (r : ℝ≥0) :
    ∫ ω, (∫ ω', G (fun s ↦ Y (X r ω) s ω') ∂P') ∂P = ∫ ω, G (fun s ↦ X (r + s) ω) ∂P := by
  have hP := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hP' := (hY 0).brownian.iIndepFun_coord.isProbabilityMeasure
  have hXm : ∀ s, Measurable (X s) := fun s ↦ hX.measurable.of_uncurry_left
  have hΦ : Measurable fun ω s ↦ X (r + s) ω := measurable_pi_iff.2 fun s ↦ hXm (r + s)
  have hYm : ∀ y, Measurable fun ω' s ↦ Y y s ω' := fun y ↦
    measurable_pi_iff.2 fun s ↦ (hY y).measurable.of_uncurry_left
  -- the law of the path after the time `r`
  have hlaw : P.map (fun ω s ↦ X (r + s) ω) =
      (P.map (X r)).bind fun y ↦ P'.map fun ω' s ↦ Y y s ω' := by
    have hu : (r : WithTop ℝ≥0).untopA = r := WithTop.untopD_coe _ _
    have hs : stoppedValue X (fun _ ↦ (r : WithTop ℝ≥0)) = X r := by
      funext ω
      change X (r : WithTop ℝ≥0).untopA ω = X r ω
      rw [hu]
    have h := map_path_eq_bind_of_isItoDiffusion hX hY (τ := fun _ ↦ (r : WithTop ℝ≥0))
      (A := Set.univ) aemeasurable_const (.of_forall fun _ _ ↦ WithTop.coe_ne_top)
      fun u ↦ ⟨Set.univ ∩ {_ω | (r : WithTop ℝ≥0) < u},
        MeasurableSet.univ.inter (MeasurableSet.const _), .rfl⟩
    simpa only [Measure.restrict_univ, hu, hs] using h
  let κ : Kernel (EuclideanSpace ℝ (Fin n)) (ℝ≥0 → EuclideanSpace ℝ (Fin n)) :=
    ⟨fun y ↦ P'.map fun ω' s ↦ Y y s ω', measurable_map_path_of_isItoDiffusion hY⟩
  have hκ : IsMarkovKernel κ :=
    ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure (P'.map fun ω' s ↦ Y y s ω'))⟩
  have hi : ∀ y, ∫ w, G w ∂(κ y) = ∫ ω', G (fun s ↦ Y y s ω') ∂P' := fun y ↦
    integral_map (hYm y).aemeasurable hG.aestronglyMeasurable
  have hGm : Measurable fun y ↦ ∫ ω', G (fun s ↦ Y y s ω') ∂P' :=
    measurable_integral_path_comp_of_isItoDiffusion hY hG ⟨K, hK⟩
  calc ∫ ω, (∫ ω', G (fun s ↦ Y (X r ω) s ω') ∂P') ∂P
      = ∫ y, (∫ ω', G (fun s ↦ Y y s ω') ∂P') ∂(P.map (X r)) :=
        (integral_map (hXm r).aemeasurable hGm.aestronglyMeasurable).symm
    _ = ∫ y, (∫ w, G w ∂(κ y)) ∂(P.map (X r)) := by simp only [hi]
    _ = ∫ w, G w ∂(P.map fun ω s ↦ X (r + s) ω) := by
        rw [hlaw]
        exact (integral_comp_of_forall_abs_le (κ := κ) hG hK).symm
    _ = ∫ ω, G (fun s ↦ X (r + s) ω) ∂P := integral_map hΦ.aemeasurable hG.aestronglyMeasurable

/-- **The Feynman–Kac expectation is measurable in the starting point**: for `f` bounded and
measurable and `q` continuous and bounded below, `y ↦ E^y[exp(-∫_0^t q(X_s) ds) f(X_t)]` is
measurable. -/
theorem measurable_integral_exp_neg_mul_comp_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {f q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hfb : ∃ M, ∀ y, |f y| ≤ M) (hq : Continuous q) (hqb : ∃ C, ∀ y, C ≤ q y)
    (t : ℝ≥0) :
    Measurable fun y ↦ ∫ ω, Real.exp (-∫ s, q (X y s ω) ∂(timeVolume 0 t)) * f (X y t ω) ∂P := by
  have hP := (hX 0).brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨G, K, hG, hK, hL⟩ := exists_measurable_tendsto_exp_neg_mul hf hfb hq hqb t
  refine measurable_of_tendsto_metrizable (f := fun k y ↦ ∫ ω, G k (fun s ↦ X y s ω) ∂P)
    (fun k ↦ measurable_integral_path_comp_of_isItoDiffusion hX (hG k) ⟨K, hK k⟩)
    (tendsto_pi_nhds.2 fun y ↦ ?_)
  exact tendsto_integral_path_comp hG hK hL (fun s ↦ (hX y).measurable.of_uncurry_left)
    (hX y).ae_continuous

/-- **The Markov property in the Feynman–Kac formula** (Øksendal, proof of Theorem 8.2.1 a)): let
`v(t, y) = E^y[exp(-∫_0^t q(X_s) ds) f(X_t)]`, for `f` bounded and measurable and `q` continuous and
bounded below. Then `E^x[v(t, X_r)] = E^x[exp(-∫_0^t q(X_{r+s}) ds) f(X_{r+t})]`. -/
theorem integral_integral_exp_neg_mul_comp_eq_of_isItoDiffusion {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P) {f q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hfb : ∃ M, ∀ y, |f y| ≤ M) (hq : Continuous q) (hqb : ∃ C, ∀ y, C ≤ q y)
    (r t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ ω, (∫ ω', Real.exp (-∫ s, q (X (X x r ω) s ω') ∂(timeVolume 0 t)) *
        f (X (X x r ω) t ω') ∂P) ∂P =
      ∫ ω, Real.exp (-∫ s, q (X x (r + s) ω) ∂(timeVolume 0 t)) * f (X x (r + t) ω) ∂P := by
  have hP := (hX 0).brownian.iIndepFun_coord.isProbabilityMeasure
  have hXm : ∀ y s, Measurable (X y s) := fun y s ↦ (hX y).measurable.of_uncurry_left
  obtain ⟨G, K, hG, hK, hL⟩ := exists_measurable_tendsto_exp_neg_mul hf hfb hq hqb t
  -- `E^x[E^{X_r}[G_k(X)]]` tends to the left side
  have h1 : Tendsto (fun k ↦ ∫ ω, (∫ ω', G k (fun s ↦ X (X x r ω) s ω') ∂P) ∂P) atTop
      (𝓝 (∫ ω, (∫ ω', Real.exp (-∫ s, q (X (X x r ω) s ω') ∂(timeVolume 0 t)) *
        f (X (X x r ω) t ω') ∂P) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K) (fun k ↦ ?_)
      (integrable_const K) (fun k ↦ .of_forall fun ω ↦ ?_)
      (.of_forall fun ω ↦ tendsto_integral_path_comp hG hK hL (hXm _) (hX _).ae_continuous)
    · have hm : Measurable fun y ↦ ∫ ω', G k (fun s ↦ X y s ω') ∂P :=
        measurable_integral_path_comp_of_isItoDiffusion hX (hG k) ⟨K, hK k⟩
      exact (hm.comp (hXm x r)).aestronglyMeasurable
    · refine (norm_integral_le_of_norm_le_const (.of_forall fun ω' ↦ hK k _)).trans ?_
      rw [probReal_univ, mul_one]
  -- `E^x[G_k(X_{r+·})]` tends to the right side
  have h2 : Tendsto (fun k ↦ ∫ ω, G k (fun s ↦ X x (r + s) ω) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-∫ s, q (X x (r + s) ω) ∂(timeVolume 0 t)) *
        f (X x (r + t) ω) ∂P)) :=
    tendsto_integral_path_comp (Z := fun s ω ↦ X x (r + s) ω) hG hK hL (fun s ↦ hXm x (r + s))
      ((hX x).ae_continuous.mono fun ω hω ↦ hω.comp (continuous_const.add continuous_id))
  exact tendsto_nhds_unique h1
    (h2.congr fun k ↦ (integral_integral_path_comp_eq (hX x) hX (hG k) (hK k) r).symm)

end AnalysisBase.Stochastic
