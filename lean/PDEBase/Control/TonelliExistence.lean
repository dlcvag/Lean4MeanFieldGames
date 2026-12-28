/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Reflexive
import AnalysisBase.Convex.WeakLowerSemicontinuityCaratheodory
import PDEBase.Control.ActionValueBasics

/-!
# Existence of minimizers for a Tonelli problem with terminal cost

The direct method of the calculus of variations (Evans, *Partial Differential Equations*,
Section 8.2.2, Theorem 2; Cannarsa–Sinestrari, Chapter 6, Section 6.1): the action of
`PDEBase.Control.ActionValueBasics` has a minimizer among the admissible velocities.

## Main declarations

* `PDEBase.Control.exists_subseq_weakly_tendsto_euclidean`: bounded sequences in
  `L^p(μ; ℝ^d)`, `1 < p < ∞`, have weakly convergent subsequences (coordinatewise).
* `PDEBase.Control.exists_minimizer`: existence of a minimizer.
-/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ENNReal

noncomputable section

namespace PDEBase.Control

variable {d : ℕ}

/-! ### Weak compactness in `L^p(μ; ℝ^d)` -/

section WeakCompactness

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `i`-th coordinate map `L^p(μ; ℝ^d) → L^p(μ; ℝ)`. -/
def coordProj (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin d) :
    Lp (Euc d) p μ →L[ℝ] Lp ℝ p μ :=
  (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).compLpL p μ

/-- The embedding of `L^p(μ; ℝ)` as the `i`-th coordinate of `L^p(μ; ℝ^d)`. -/
def coordEmb (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin d) :
    Lp ℝ p μ →L[ℝ] Lp (Euc d) p μ :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL p μ

lemma coeFn_coordProj (i : Fin d) (v : Lp (Euc d) p μ) :
    coordProj μ p i v =ᵐ[μ] fun s => v s i := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) v]
    with s hs
  simpa [coordProj] using hs

lemma coeFn_coordEmb (i : Fin d) (f : Lp ℝ p μ) :
    coordEmb μ p i f =ᵐ[μ] fun s => EuclideanSpace.single i (f s) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLpL
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))) f] with s hs
  rw [coordEmb, hs]
  ext j
  simp [ContinuousLinearMap.toSpanSingleton_apply, Pi.single_apply]

lemma sum_coordEmb_coordProj (v : Lp (Euc d) p μ) :
    ∑ i, coordEmb μ p i (coordProj μ p i v) = v := by
  have key : ∀ S : Finset (Fin d), (∑ i ∈ S, coordEmb μ p i (coordProj μ p i v) : Lp (Euc d) p μ)
      =ᵐ[μ] fun s => ∑ i ∈ S, EuclideanSpace.single i (v s i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero (Euc d) p μ] with s hs
      simpa using hs
    | insert j S hj ih =>
      rw [Finset.sum_insert hj]
      filter_upwards [Lp.coeFn_add (coordEmb μ p j (coordProj μ p j v))
        (∑ i ∈ S, coordEmb μ p i (coordProj μ p i v)), ih,
        coeFn_coordEmb j (coordProj μ p j v), coeFn_coordProj j v] with s h1 h2 h3 h4
      rw [Finset.sum_insert hj, h1, Pi.add_apply, h2, h3, h4]
  refine Lp.ext ?_
  filter_upwards [key Finset.univ] with s hs
  rw [hs]
  ext j
  simp [Pi.single_apply]

/-- Bounded sequences in `L^p(μ; ℝ^d)`, `1 < p < ∞`, on a finite separable measure space have
weakly convergent subsequences. The coordinates are treated one at a time with
`AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp`. -/
theorem exists_subseq_weakly_tendsto_euclidean [IsFiniteMeasure μ] [IsSeparable μ]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → Lp (Euc d) p μ}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (u₀ : Lp (Euc d) p μ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ g : StrongDual ℝ (Lp (Euc d) p μ), Tendsto (fun n => g (u (φ n))) atTop (𝓝 (g u₀)) := by
  have key : ∀ S : Finset (Fin d), ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ S, ∃ x : Lp ℝ p μ,
      ∀ f : StrongDual ℝ (Lp ℝ p μ),
        Tendsto (fun n => f (coordProj μ p i (u (φ n)))) atTop (𝓝 (f x)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | insert j S hj ih =>
      obtain ⟨φ, hφ, hS⟩ := ih
      have hb : Bornology.IsBounded (Set.range fun n => coordProj μ p j (u (φ n))) := by
        have h1 : Bornology.IsBounded (Set.range (u ∘ φ)) :=
          hu.subset (by rintro _ ⟨n, rfl⟩; exact ⟨φ n, rfl⟩)
        have h2 := (coordProj μ p j).lipschitzWith.isBounded_image h1
        refine h2.subset ?_
        rintro _ ⟨n, rfl⟩
        exact ⟨u (φ n), ⟨n, rfl⟩, rfl⟩
      obtain ⟨x, ψ, hψ, hx⟩ := AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp hp hp_top hb
      refine ⟨φ ∘ ψ, hφ.comp hψ, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨x, hx⟩
      · obtain ⟨y, hy⟩ := hS i hi
        exact ⟨y, fun f => (hy f).comp hψ.tendsto_atTop⟩
  obtain ⟨φ, hφ, hS⟩ := key Finset.univ
  choose x hx using fun i : Fin d => hS i (Finset.mem_univ i)
  refine ⟨∑ i, coordEmb μ p i (x i), φ, hφ, fun g => ?_⟩
  have e : ∀ v : Lp (Euc d) p μ, g v = ∑ i, g (coordEmb μ p i (coordProj μ p i v)) := by
    intro v
    conv_lhs => rw [← sum_coordEmb_coordProj v]
    exact map_sum g _ _
  rw [map_sum]
  simp_rw [e (u (φ _))]
  refine tendsto_finsetSum _ fun i _ => ?_
  exact hx i (g.comp (coordEmb μ p i))

end WeakCompactness

/-! ### Convergence of the paths -/

section Paths

variable {r t T : ℝ}

/-- Weak convergence in `L^r(t, T; ℝ^d)` implies convergence of the integrals `∫_t^s`. -/
theorem tendsto_integral_of_weak (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)]
    {u : ℕ → Lp (Euc d) (ENNReal.ofReal r) (volume.restrict (Ioc t T))}
    {u₀ : Lp (Euc d) (ENNReal.ofReal r) (volume.restrict (Ioc t T))}
    (hweak : ∀ g : StrongDual ℝ (Lp (Euc d) (ENNReal.ofReal r) (volume.restrict (Ioc t T))),
      Tendsto (fun n => g (u n)) atTop (𝓝 (g u₀)))
    {s : ℝ} (hts : t ≤ s) (hsT : s ≤ T) :
    Tendsto (fun n => ∫ σ in t..s, u n σ) atTop (𝓝 (∫ σ in t..s, u₀ σ)) := by
  haveI hconj : ENNReal.HolderConjugate (ENNReal.ofReal r)
      (ENNReal.ofReal (Real.conjExponent r)) :=
    (Real.HolderConjugate.conjExponent hr).ennrealOfReal
  have hq1 : Fact (1 ≤ ENNReal.ofReal (Real.conjExponent r)) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.ofReal (Real.conjExponent r)) (ENNReal.ofReal r)⟩
  let g : Lp ℝ (ENNReal.ofReal (Real.conjExponent r)) (volume.restrict (Ioc t T)) :=
    indicatorConstLp _ (measurableSet_Ioc (a := t) (b := s))
      (measure_ne_top (volume.restrict (Ioc t T)) _) (1 : ℝ)
  let B : Euc d →L[ℝ] ℝ →L[ℝ] Euc d :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Euc d →L[ℝ] Euc d).flip
  let Φ : Lp (Euc d) (ENNReal.ofReal r) (volume.restrict (Ioc t T)) →L[ℝ] Euc d :=
    (B.lpPairing (volume.restrict (Ioc t T)) (ENNReal.ofReal r)
      (ENNReal.ofReal (Real.conjExponent r))).flip g
  have hΦ : ∀ u : Lp (Euc d) (ENNReal.ofReal r) (volume.restrict (Ioc t T)),
      Φ u = ∫ σ in t..s, u σ := by
    intro u
    have h1 : Φ u = ∫ x, g x • u x ∂(volume.restrict (Ioc t T)) := by
      show B.lpPairing _ _ _ u g = _
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      rfl
    rw [h1]
    have h2 : ∫ x, g x • u x ∂(volume.restrict (Ioc t T)) =
        ∫ x, (Ioc t s).indicator (fun x => u x) x ∂(volume.restrict (Ioc t T)) := by
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn
        (p := ENNReal.ofReal (Real.conjExponent r))
        (hs := measurableSet_Ioc (a := t) (b := s))
        (hμs := measure_ne_top (volume.restrict (Ioc t T)) _) (c := (1 : ℝ))] with x hx
      have hx' : (g : ℝ → ℝ) x = (Ioc t s).indicator (fun _ => (1 : ℝ)) x := hx
      by_cases hxs : x ∈ Ioc t s
      · simp [hx', hxs]
      · simp [hx', hxs]
    rw [h2, MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Ioc_right hsT), intervalIntegral.integral_of_le hts]
  have hcoord : ∀ i : Fin d, Tendsto (fun n => Φ (u n) i) atTop (𝓝 (Φ u₀ i)) := fun i =>
    hweak ((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).comp Φ)
  have h3 : Tendsto (fun n => (Φ (u n)).ofLp) atTop (𝓝 (Φ u₀).ofLp) := tendsto_pi_nhds.2 hcoord
  have h4 := ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto _).comp h3
  simp only [Function.comp_def, WithLp.toLp_ofLp] at h4
  simpa only [hΦ] using h4

end Paths

/-! ### Existence of a minimizer -/

section Existence

variable {r t T : ℝ}

lemma path_congr {x : Euc d} {ω ω' : ℝ → Euc d}
    (h : ω =ᵐ[volume.restrict (Ioc t T)] ω') {s : ℝ} (hs : s ∈ Icc t T) :
    path x t ω s = path x t ω' s := by
  unfold path
  congr 1
  rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
  refine integral_congr_ae ?_
  exact h.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl))

/-- The action only depends on the velocity almost everywhere on `(t, T]`. -/
lemma action_congr {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {g : Euc d → ℝ} {x : Euc d}
    {ω ω' : ℝ → Euc d} (htT : t ≤ T) (h : ω =ᵐ[volume.restrict (Ioc t T)] ω') :
    action L c g T t x ω = action L c g T t x ω' := by
  unfold action
  rw [path_congr h ⟨htT, le_rfl⟩]
  congr 1
  rw [intervalIntegral.integral_of_le htT, intervalIntegral.integral_of_le htT]
  refine integral_congr_ae ?_
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with s hs hsm
  rw [path_congr h ⟨hsm.1.le, hsm.2⟩, hs]

/-- Dominated convergence for interval integrals of uniformly bounded continuous functions. -/
lemma tendsto_intervalIntegral_of_continuousOn {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (htT : t ≤ T)
    {C : ℝ} (hF : ∀ n, ContinuousOn (F n) (Icc t T)) (hb : ∀ n, ∀ s ∈ Icc t T, |F n s| ≤ C)
    (hlim : ∀ s ∈ Icc t T, Tendsto (fun n => F n s) atTop (𝓝 (f s))) :
    Tendsto (fun n => ∫ s in t..T, F n s) atTop (𝓝 (∫ s in t..T, f s)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
    intervalIntegrable_const ?_
  · rw [uIoc_of_le htT]
    exact ((hF n).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le htT] at hs
    simpa using hb n s ⟨hs.1.le, hs.2⟩
  · refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le htT] at hs
    exact hlim s ⟨hs.1.le, hs.2⟩

/-- The `L`-part of the running cost is interval integrable along any continuous curve. -/
lemma intervalIntegrable_L {L : Euc d → Euc d → ℝ} {a b B A : ℝ} (hL : IsTonelli r L a b B A)
    (htT : t ≤ T) {ω : ℝ → Euc d} (h : Admissible r T t ω) {y : ℝ → Euc d}
    (hy : ContinuousOn y (Icc t T)) :
    IntervalIntegrable (fun s => L (y s) (ω s)) volume t T := by
  have := intervalIntegrable_running hL (c := fun _ _ => (0 : ℝ)) (M := 0) (Ac := 0)
    ⟨by show Continuous fun _ : Euc d × ℝ => (0 : ℝ); exact continuous_const, by simp, by simp⟩
    htT h hy
  simpa using this

/-- Coercivity with half of the coefficient `a` kept: for every admissible `ω`,
`g x + (a / 2) ∫ ‖ω‖ ^ r - (T - t) (b + M + C(r, a / 2) K ^ r') ≤ action`. -/
lemma action_ge_half {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {g : Euc d → ℝ}
    {a b B A M Ac : ℝ} {K : NNReal} (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hg : LipschitzWith K g) (htT : t ≤ T) {ω : ℝ → Euc d} (h : Admissible r T t ω)
    (x : Euc d) :
    g x + (a / 2) * (∫ s in t..T, ‖ω s‖ ^ r) -
        (T - t) * (b + M + youngConst r (a / 2) * (K : ℝ) ^ (r / (r - 1))) ≤
      action L c g T t x ω := by
  have hr := hL.one_lt
  have h0 := action_coercive hL hc hg htT h x
  have hI : 0 ≤ ∫ s in t..T, ‖ω s‖ ^ r :=
    intervalIntegral.integral_nonneg htT fun s _ => by positivity
  set z := (∫ s in t..T, ‖ω s‖ ^ r) ^ (1 / r) with hz
  have hzz : z ^ r = ∫ s in t..T, ‖ω s‖ ^ r := by
    rw [hz, ← Real.rpow_mul hI, one_div_mul_cancel (by linarith), Real.rpow_one]
  have hz0 : 0 ≤ z := by positivity
  have hTt : 0 ≤ T - t := by linarith
  have hb0 : 0 ≤ (K : ℝ) * (T - t) ^ (1 - 1 / r) := by
    have := K.2
    positivity
  have hy := young_scaled hr (half_pos hL.a_pos) hb0 hz0
  rw [hzz] at hy
  have hbq : ((K : ℝ) * (T - t) ^ (1 - 1 / r)) ^ (r / (r - 1)) =
      (K : ℝ) ^ (r / (r - 1)) * (T - t) := by
    rw [Real.mul_rpow K.coe_nonneg (by positivity), ← Real.rpow_mul hTt]
    have : (1 - 1 / r) * (r / (r - 1)) = 1 := by
      have : r - 1 ≠ 0 := by linarith
      field_simp
    rw [this, Real.rpow_one]
  rw [hbq] at hy
  have hdisp : (K : ℝ) * ‖path x t ω T - x‖ ≤ K * ((T - t) ^ (1 - 1 / r) * z) :=
    mul_le_mul_of_nonneg_left (norm_path_sub_le hr htT h x) K.2
  nlinarith [hy, h0, hdisp]

/-- **Existence of a minimizer** (direct method). For `t ≤ T` and `x`, some admissible velocity
has an action no larger than that of every admissible velocity. Convexity of `L` in `v`, its
Lipschitz continuity in `x`, and the bound on `c` are the hypotheses used; the Lipschitz
constant of `c` is not. -/
theorem exists_minimizer {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {g : Euc d → ℝ}
    {a b B A M Ac : ℝ} {K : NNReal} (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hg : LipschitzWith K g) (htT : t ≤ T) (x : Euc d) :
    ∃ ω : ℝ → Euc d, Admissible r T t ω ∧
      ∀ ω' : ℝ → Euc d, Admissible r T t ω' → action L c g T t x ω ≤ action L c g T t x ω' := by
  have hr := hL.one_lt
  have hr0 : (0 : ℝ) < r := by linarith
  have hTt : 0 ≤ T - t := by linarith
  haveI : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr.le⟩
  haveI : IsSeparable (volume.restrict (Ioc t T)) := isSeparable_of_sigmaFinite _
  obtain ⟨V, hV⟩ : ∃ V, V = value r L c g T t x := ⟨_, rfl⟩
  have hVle : ∀ ω : ℝ → Euc d, Admissible r T t ω → V ≤ action L c g T t x ω := fun ω hω =>
    hV ▸ value_le_action hL hc hg htT hω x
  have hVup : V ≤ g x + (T - t) * (B + M) := hV ▸ (value_growth hL hc hg htT x).2
  -- a minimizing sequence
  have hex : ∀ n : ℕ, ∃ f : ℝ → Euc d, Admissible r T t f ∧
      action L c g T t x f < V + 1 / ((n : ℝ) + 1) := by
    intro n
    haveI : Nonempty {ω : ℝ → Euc d // Admissible r T t ω} := nonempty_admissible
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h1 : (⨅ ω : {ω : ℝ → Euc d // Admissible r T t ω}, action L c g T t x ω.1) <
        V + 1 / ((n : ℝ) + 1) := by
      have : value r L c g T t x < V + 1 / ((n : ℝ) + 1) := by rw [← hV]; linarith
      exact this
    obtain ⟨ω, hω⟩ := exists_lt_of_ciInf_lt h1
    exact ⟨ω.1, ω.2, hω⟩
  choose f hf hact using hex
  -- boundedness in `L^r`
  have hbound : ∀ n, ∫ s in t..T, ‖f n s‖ ^ r ≤
      (2 / a) * ((T - t) * (b + M + youngConst r (a / 2) * (K : ℝ) ^ (r / (r - 1))) +
        (T - t) * (B + M) + 1) := by
    intro n
    have h1 := action_ge_half hL hc hg htT (hf n) x
    have h2 := hact n
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have ha := hL.a_pos
    have h4 : (a / 2) * (∫ s in t..T, ‖f n s‖ ^ r) ≤
        (T - t) * (b + M + youngConst r (a / 2) * (K : ℝ) ^ (r / (r - 1))) +
          (T - t) * (B + M) + 1 := by linarith
    calc (∫ s in t..T, ‖f n s‖ ^ r) = (2 / a) * ((a / 2) * (∫ s in t..T, ‖f n s‖ ^ r)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  obtain ⟨R, hR⟩ : ∃ R, R = (2 / a) * ((T - t) * (b + M + youngConst r (a / 2) *
      (K : ℝ) ^ (r / (r - 1))) + (T - t) * (B + M) + 1) := ⟨_, rfl⟩
  rw [← hR] at hbound
  have hfm : ∀ n, MemLp (f n) (ENNReal.ofReal r) (volume.restrict (Ioc t T)) := hf
  let u : ℕ → Lp (Euc d) (ENNReal.ofReal r) (volume.restrict (Ioc t T)) :=
    fun n => MemLp.toLp (f n) (hfm n)
  have hube : ∀ n, ‖u n‖ ≤ R ^ (1 / r) := by
    intro n
    have hp1 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
    have hp2 : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
    have hnorm : ‖u n‖ = (∫ s, ‖f n s‖ ^ r ∂(volume.restrict (Ioc t T))) ^ (1 / r) := by
      show ‖MemLp.toLp (f n) (hfm n)‖ = _
      rw [Lp.norm_toLp, MemLp.eLpNorm_eq_integral_rpow_norm hp1 hp2 (hfm n),
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hr0.le, one_div]
    rw [hnorm, ← intervalIntegral.integral_of_le htT]
    exact Real.rpow_le_rpow (intervalIntegral.integral_nonneg htT fun s _ => by positivity)
      (hbound n) (by positivity)
  have hbdd : Bornology.IsBounded (Set.range u) :=
    (isBounded_iff_forall_norm_le).2 ⟨R ^ (1 / r), by rintro _ ⟨n, rfl⟩; exact hube n⟩
  obtain ⟨u₀, φ, hφ, hweak⟩ := exists_subseq_weakly_tendsto_euclidean
    (μ := volume.restrict (Ioc t T)) (ENNReal.one_lt_ofReal.2 hr) ENNReal.ofReal_ne_top hbdd
  -- the weakly convergent subsequence and its paths
  let ω : ℕ → ℝ → Euc d := fun n => ⇑(u (φ n))
  have hadm : ∀ n, Admissible r T t (ω n) := fun n => Lp.memLp _
  have hadm₀ : Admissible r T t ⇑u₀ := Lp.memLp _
  have hωf : ∀ n, ω n =ᵐ[volume.restrict (Ioc t T)] f (φ n) := fun n =>
    MemLp.coeFn_toLp (hfm (φ n))
  have hactω : ∀ n, action L c g T t x (ω n) < V + 1 / ((φ n : ℝ) + 1) := fun n => by
    rw [action_congr htT (hωf n)]
    exact hact (φ n)
  have hIω : ∀ n, ∫ s in t..T, ‖ω n s‖ ^ r ≤ R := by
    intro n
    have h1 := hbound (φ n)
    rw [intervalIntegral.integral_of_le htT] at h1 ⊢
    refine le_trans (le_of_eq (integral_congr_ae ?_)) h1
    filter_upwards [hωf n] with s hs
    rw [hs]
  have hγ_cont : ∀ n, ContinuousOn (path x t (ω n)) (Icc t T) := fun n =>
    continuousOn_path_Icc hr htT (hadm n) x
  have hγ0_cont : ContinuousOn (path x t ⇑u₀) (Icc t T) := continuousOn_path_Icc hr htT hadm₀ x
  have hpt : ∀ s ∈ Icc t T,
      Tendsto (fun n => path x t (ω n) s) atTop (𝓝 (path x t ⇑u₀ s)) := fun s hs =>
    (tendsto_integral_of_weak (u := fun n => u (φ n)) hr hweak hs.1 hs.2).const_add x
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (T - t) ^ (1 - 1 / r) * R ^ (1 / r) := ⟨_, rfl⟩
  have hγb : ∀ n, ∀ s ∈ Icc t T, ‖path x t (ω n) s - x‖ ≤ ρ := fun n s hs => by
    refine (norm_path_sub_le_integral hr htT (hadm n) hs).trans
      ((integral_norm_le_holder hr htT (hadm n)).trans ?_)
    rw [hρ]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (intervalIntegral.integral_nonneg htT fun s _ => by positivity)
        (hIω n) (by positivity)) (by positivity)
  have hγ0b : ∀ s ∈ Icc t T, ‖path x t ⇑u₀ s - x‖ ≤ ρ := fun s hs =>
    le_of_tendsto (((hpt s hs).sub_const x).norm) (Eventually.of_forall fun n => hγb n s hs)
  have hdiff : ∀ n, ∀ s ∈ Icc t T, ‖path x t (ω n) s - path x t ⇑u₀ s‖ ≤ 2 * ρ := by
    intro n s hs
    have h1 := hγb n s hs
    have h2 := hγ0b s hs
    have h3 : path x t (ω n) s - path x t ⇑u₀ s =
        (path x t (ω n) s - x) - (path x t ⇑u₀ s - x) := by abel
    rw [h3]
    linarith [norm_sub_le (path x t (ω n) s - x) (path x t ⇑u₀ s - x)]
  have hA := hL.A_nonneg
  have he : Tendsto (fun n => ∫ s in t..T, A * ‖path x t (ω n) s - path x t ⇑u₀ s‖) atTop
      (𝓝 0) := by
    have := tendsto_intervalIntegral_of_continuousOn (t := t) (T := T)
      (F := fun n s => A * ‖path x t (ω n) s - path x t ⇑u₀ s‖) (f := fun _ => (0 : ℝ))
      (C := A * (2 * ρ)) htT
      (fun n => continuousOn_const.mul (((hγ_cont n).sub hγ0_cont).norm))
      (fun n s hs => by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hdiff n s hs) hA)
      (fun s hs => by
        have := (((hpt s hs).sub_const (path x t ⇑u₀ s)).norm).const_mul A
        simpa using this)
    simpa using this
  -- the pieces of the action
  have hcI : ∀ n, IntervalIntegrable (fun s => c (path x t (ω n) s) s) volume t T := fun n => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le htT]
    exact (hc.cont.comp_continuousOn ((hγ_cont n).prodMk continuousOn_id)).integrableOn_Icc
  have hcI₀ : IntervalIntegrable (fun s => c (path x t ⇑u₀ s) s) volume t T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le htT]
    exact (hc.cont.comp_continuousOn (hγ0_cont.prodMk continuousOn_id)).integrableOn_Icc
  have hcint : Tendsto (fun n => ∫ s in t..T, c (path x t (ω n) s) s) atTop
      (𝓝 (∫ s in t..T, c (path x t ⇑u₀ s) s)) :=
    tendsto_intervalIntegral_of_continuousOn (t := t) (T := T)
      (F := fun n s => c (path x t (ω n) s) s) (f := fun s => c (path x t ⇑u₀ s) s) (C := M) htT
      (fun n => hc.cont.comp_continuousOn ((hγ_cont n).prodMk continuousOn_id))
      (fun n s _ => hc.bound _ _)
      (fun s hs => (hc.cont.tendsto (path x t ⇑u₀ s, s)).comp
        ((hpt s hs).prodMk_nhds tendsto_const_nhds))
  have hgT : Tendsto (fun n => g (path x t (ω n) T)) atTop (𝓝 (g (path x t ⇑u₀ T))) :=
    (hg.continuous.tendsto _).comp (hpt T ⟨htT, le_rfl⟩)
  have hIL : ∀ n, IntervalIntegrable (fun s => L (path x t (ω n) s) (ω n s)) volume t T :=
    fun n => intervalIntegrable_L hL htT (hadm n) (hγ_cont n)
  have hIL' : ∀ n, IntervalIntegrable (fun s => L (path x t ⇑u₀ s) (ω n s)) volume t T :=
    fun n => intervalIntegrable_L hL htT (hadm n) hγ0_cont
  have hIL₀ : IntervalIntegrable (fun s => L (path x t ⇑u₀ s) (u₀ s)) volume t T :=
    intervalIntegrable_L hL htT hadm₀ hγ0_cont
  have hAint : IntervalIntegrable
      (fun s => A * ‖path x t (ω 0) s - path x t ⇑u₀ s‖) volume t T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le htT]
    exact (continuousOn_const.mul (((hγ_cont 0).sub hγ0_cont).norm)).integrableOn_Icc
  -- the difference `D n` of the `L`-integrals along the two curves
  let D : ℕ → ℝ := fun n => ∫ s in t..T,
    (L (path x t (ω n) s) (ω n s) - L (path x t ⇑u₀ s) (ω n s))
  have hD : ∀ n, ‖D n‖ ≤ ∫ s in t..T, A * ‖path x t (ω n) s - path x t ⇑u₀ s‖ := by
    intro n
    refine intervalIntegral.norm_integral_le_of_norm_le htT
      (Eventually.of_forall fun s _ => ?_) ?_
    · have := hL.lipschitz (path x t (ω n) s) (path x t ⇑u₀ s) (ω n s)
      rw [Real.norm_eq_abs]
      exact this
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le htT]
      exact (continuousOn_const.mul (((hγ_cont n).sub hγ0_cont).norm)).integrableOn_Icc
  have hDto : Tendsto D atTop (𝓝 0) := squeeze_zero_norm hD he
  let a' : ℕ → ℝ := fun n => ∫ s in t..T, L (path x t ⇑u₀ s) (ω n s)
  have hact_eq : ∀ n, a' n = action L c g T t x (ω n) - g (path x t (ω n) T) +
      (∫ s in t..T, c (path x t (ω n) s) s) - D n := by
    intro n
    have e1 : D n = (∫ s in t..T, L (path x t (ω n) s) (ω n s)) - a' n :=
      intervalIntegral.integral_sub (hIL n) (hIL' n)
    have e2 : action L c g T t x (ω n) = ((∫ s in t..T, L (path x t (ω n) s) (ω n s)) -
        ∫ s in t..T, c (path x t (ω n) s) s) + g (path x t (ω n) T) := by
      unfold action
      rw [intervalIntegral.integral_sub (hIL n) (hcI n)]
    linarith
  let b' : ℕ → ℝ := fun n => V + 1 / ((φ n : ℝ) + 1) - g (path x t (ω n) T) +
    (∫ s in t..T, c (path x t (ω n) s) s) - D n
  have hab : ∀ n, a' n ≤ b' n := fun n => by
    have := hact_eq n
    have := hactω n
    simp only [b']
    linarith
  have hε : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hb'to : Tendsto b' atTop
      (𝓝 (V + 0 - g (path x t ⇑u₀ T) + (∫ s in t..T, c (path x t ⇑u₀ s) s) - 0)) :=
    (((tendsto_const_nhds.add hε).sub hgT).add hcint).sub hDto
  have hlow : ∀ n, -b * (T - t) ≤ a' n := fun n => by
    have : ∫ s in t..T, (-b) ≤ a' n := by
      refine intervalIntegral.integral_mono_on htT intervalIntegrable_const (hIL' n) ?_
      intro s _
      have h1 := hL.lower (path x t ⇑u₀ s) (ω n s)
      have : 0 ≤ a * ‖ω n s‖ ^ r := by have := hL.a_pos; positivity
      linarith
    simpa [mul_comm] using this
  -- lower semicontinuity along the curve
  have hlsc := AnalysisBase.Convex.integral_le_liminf_of_weakly_tendsto_curve (E := Euc d)
    (t := t) (T := T)
    (L := L) hL.cont (fun z => hL.convex z) (b := b)
    (fun z v => by
      have h1 := hL.lower z v
      have : 0 ≤ a * ‖v‖ ^ r := by have := hL.a_pos; positivity
      linarith)
    hγ0_cont (p := ENNReal.ofReal r) (ω := fun n => u (φ n)) (ω₀ := u₀) hweak
    (fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le htT).1 (hIL' n))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le htT).1 hIL₀)
    (by
      have h1 : IsBoundedUnder (· ≤ ·) atTop b' := hb'to.isBoundedUnder_le
      refine h1.mono_le (Eventually.of_forall fun n => ?_)
      beta_reduce
      rw [← intervalIntegral.integral_of_le htT]
      exact hab n)
  have hlsc' : ∫ s in t..T, L (path x t ⇑u₀ s) (u₀ s) ≤ liminf a' atTop := by
    have e : a' = fun n => ∫ s in Ioc t T, L (path x t ⇑u₀ s) (ω n s) :=
      funext fun n => intervalIntegral.integral_of_le htT
    rw [e, intervalIntegral.integral_of_le htT]
    exact hlsc
  have hlim : liminf a' atTop ≤
      V + 0 - g (path x t ⇑u₀ T) + (∫ s in t..T, c (path x t ⇑u₀ s) s) - 0 := by
    calc liminf a' atTop ≤ liminf b' atTop :=
          liminf_le_liminf (Eventually.of_forall hab)
            (isBoundedUnder_of ⟨-b * (T - t), hlow⟩) hb'to.isBoundedUnder_le.isCoboundedUnder_flip
      _ = _ := hb'to.liminf_eq
  have hmin : action L c g T t x ⇑u₀ ≤ V := by
    have e : action L c g T t x ⇑u₀ = ((∫ s in t..T, L (path x t ⇑u₀ s) (u₀ s)) -
        ∫ s in t..T, c (path x t ⇑u₀ s) s) + g (path x t ⇑u₀ T) := by
      unfold action
      rw [intervalIntegral.integral_sub hIL₀ hcI₀]
    linarith
  exact ⟨u₀, hadm₀, fun ω' hω' => hmin.trans (hVle ω' hω')⟩

end Existence

end PDEBase.Control

end
