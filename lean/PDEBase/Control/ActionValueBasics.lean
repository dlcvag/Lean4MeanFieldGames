/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.Action

/-!
# The action and the value function of a Tonelli problem with terminal cost

We set up the variational problem of Cannarsa–Sinestrari (*Semiconcave Functions,
Hamilton–Jacobi Equations, and Optimal Control*, Chapter 6, Section 6.1) and Evans (*Partial
Differential Equations*, Sections 8.2.2 and 10.3) in `E = EuclideanSpace ℝ (Fin d)`.

The Lagrangian `L x v` is continuous, convex in `v`, with growth
`a ‖v‖ ^ r - b ≤ L x v ≤ B (1 + ‖v‖ ^ r)` (`r > 1`) and Lipschitz in `x` uniformly in `v`;
the running reward `c x s` is continuous, bounded and Lipschitz in `x`; the terminal cost `g`
is Lipschitz. A velocity `ω` is admissible from time `t` if it is in `L^r(t, T)`; its path is
`path x t ω s = x + ∫ σ in t..s, ω σ` and its action is
`action t x ω = ∫ s in t..T, (L (path s) (ω s) - c (path s) s) + g (path T)`.
`Euc` and `path` are defined in `PDEBase.Spec.Control.Path`, and `Admissible` in
`PDEBase.Spec.Control.Action`.

## Main declarations

* `PDEBase.Control.young_scaled`: the scaled Young inequality `β z ≤ κ z ^ r + C β ^ r'`.
* `PDEBase.Control.intervalIntegrable_running`: the running cost is interval integrable.
* `PDEBase.Control.norm_path_sub_le`: Hölder bound on the displacement.
* `PDEBase.Control.action_coercive`: the coercivity estimate for the action.
* `PDEBase.Control.value_le_action`, `PDEBase.Control.value_growth`,
  `PDEBase.Control.value_terminal`: the value function is real valued with two-sided growth,
  and equals `g` at the terminal time.

## Implementation notes

`∫` is `0` for non-integrable integrands, so every lemma about the action first derives
integrability of the running cost. The value is an infimum over the (nonempty) type of admissible
velocities; its lower bound is proved before `value` is used. The bounds for the value hold for
every `t ≤ T`, since the reward is bounded on all of `E × ℝ`.
-/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace PDEBase.Control

variable {d : ℕ}

/-! ### Definitions -/

/-- The action `∫ (L (γ, ω) - c (γ, s)) ds + g (γ T)` of the velocity `ω` started at `(t, x)`. -/
def action (L : Euc d → Euc d → ℝ) (c : Euc d → ℝ → ℝ) (g : Euc d → ℝ) (T t : ℝ) (x : Euc d)
    (ω : ℝ → Euc d) : ℝ :=
  (∫ s in t..T, (L (path x t ω s) (ω s) - c (path x t ω s) s)) + g (path x t ω T)

/-- The value function: the infimum of the action over admissible velocities. -/
def value (r : ℝ) (L : Euc d → Euc d → ℝ) (c : Euc d → ℝ → ℝ) (g : Euc d → ℝ) (T t : ℝ)
    (x : Euc d) : ℝ :=
  ⨅ ω : {ω : ℝ → Euc d // Admissible r T t ω}, action L c g T t x ω.1

/-- The constant `(r - 1) r ^ (-r / (r - 1)) κ ^ (-1 / (r - 1))` of the scaled Young inequality;
it is `sup_z (β z - κ z ^ r) / β ^ (r / (r - 1))`. -/
def youngConst (r κ : ℝ) : ℝ := (r - 1) * r ^ (-(r / (r - 1))) * κ ^ (-(1 / (r - 1)))

/-- The standing hypotheses on the Lagrangian `L x v` (position, velocity): continuity, convexity
in the velocity, the growth `a ‖v‖ ^ r - b ≤ L ≤ B (1 + ‖v‖ ^ r)`, and Lipschitz continuity in
the position, uniformly in the velocity (constant `A`). -/
structure IsTonelli (r : ℝ) (L : Euc d → Euc d → ℝ) (a b B A : ℝ) : Prop where
  one_lt : 1 < r
  a_pos : 0 < a
  b_pos : 0 < b
  B_pos : 0 < B
  A_nonneg : 0 ≤ A
  cont : Continuous (Function.uncurry L)
  convex : ∀ x, ConvexOn ℝ univ (L x)
  lower : ∀ x v, a * ‖v‖ ^ r - b ≤ L x v
  upper : ∀ x v, L x v ≤ B * (1 + ‖v‖ ^ r)
  lipschitz : ∀ x y v, |L x v - L y v| ≤ A * ‖x - y‖

/-- The standing hypotheses on the running reward `c x s`: continuity, the bound `|c| ≤ M`, and
Lipschitz continuity in the position (constant `Ac`). -/
structure IsReward (c : Euc d → ℝ → ℝ) (M Ac : ℝ) : Prop where
  cont : Continuous (Function.uncurry c)
  bound : ∀ x s, |c x s| ≤ M
  lipschitz : ∀ x y s, |c x s - c y s| ≤ Ac * ‖x - y‖

/-! ### The scaled Young inequality -/

lemma youngConst_eq {r κ : ℝ} (hr : 1 < r) (hκ : 0 < κ) :
    youngConst r κ = ((r - 1) / r) * (κ * r) ^ (-(1 / (r - 1))) := by
  have hr0 : 0 < r := by linarith
  have hr1 : r - 1 ≠ 0 := by linarith
  unfold youngConst
  rw [Real.mul_rpow hκ.le hr0.le]
  have h1 : r ^ (-(r / (r - 1))) = r ^ (-(1 / (r - 1))) * r⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hr0]
    congr 1
    field_simp
    ring
  rw [h1]
  have e : (r - 1) * r⁻¹ = (r - 1) / r := by field_simp
  linear_combination (r ^ (-(1 / (r - 1))) * κ ^ (-(1 / (r - 1)))) * e

lemma youngConst_pos {r κ : ℝ} (hr : 1 < r) (hκ : 0 < κ) : 0 < youngConst r κ := by
  have : 0 < r := by linarith
  have : 0 < r - 1 := by linarith
  unfold youngConst
  positivity

/-- The scaled Young inequality `β z ≤ κ z ^ r + C(r, κ) β ^ (r / (r - 1))`. -/
theorem young_scaled {r κ β z : ℝ} (hr : 1 < r) (hκ : 0 < κ) (hβ : 0 ≤ β) (hz : 0 ≤ z) :
    β * z ≤ κ * z ^ r + youngConst r κ * β ^ (r / (r - 1)) := by
  have hr0 : 0 < r := by linarith
  have hr1 : r - 1 ≠ 0 := by linarith
  have hs0 : 0 < r / (r - 1) := div_pos hr0 (by linarith)
  set s := r / (r - 1) with hs_def
  have hconj : r.HolderConjugate s := by
    simpa [Real.conjExponent, hs_def] using Real.HolderConjugate.conjExponent hr
  have hκr : 0 < κ * r := mul_pos hκ hr0
  set α : ℝ := (κ * r) ^ (1 / r) with hα
  have hαpos : 0 < α := Real.rpow_pos_of_pos hκr _
  have hαr : α ^ r = κ * r := by
    rw [hα, ← Real.rpow_mul hκr.le, one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hαs : α ^ s = (κ * r) ^ (1 / (r - 1)) := by
    rw [hα, ← Real.rpow_mul hκr.le]
    congr 1
    rw [hs_def]
    field_simp
  have hy := Real.young_inequality_of_nonneg (a := α * z) (b := β / α)
    (by positivity) (by positivity) hconj
  have e0 : α * z * (β / α) = β * z := by field_simp
  rw [e0, Real.mul_rpow hαpos.le hz, Real.div_rpow hβ hαpos.le, hαr, hαs] at hy
  have e1 : κ * r * z ^ r / r = κ * z ^ r := by field_simp
  have e2 : β ^ s / (κ * r) ^ (1 / (r - 1)) / s = youngConst r κ * β ^ s := by
    rw [youngConst_eq hr hκ, Real.rpow_neg hκr.le, hs_def]
    field_simp
  rw [e1, e2] at hy
  exact hy

/-! ### Admissible velocities, paths and integrability -/

section Basics

variable {r T t : ℝ} {ω : ℝ → Euc d}

lemma admissible_zero : Admissible r T t (0 : ℝ → Euc d) := by
  unfold Admissible
  exact MemLp.zero

lemma admissible_integrableOn (hr : 1 < r) (h : Admissible r T t ω) :
    IntegrableOn ω (Ioc t T) := by
  have h1 : (1 : ENNReal) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.le
  exact h.integrable h1

lemma admissible_intervalIntegrable (hr : 1 < r) (htT : t ≤ T) (h : Admissible r T t ω) :
    IntervalIntegrable ω volume t T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htT]
  exact admissible_integrableOn hr h

lemma admissible_integrableOn_rpow (hr : 1 < r) (h : Admissible r T t ω) :
    IntegrableOn (fun s => ‖ω s‖ ^ r) (Ioc t T) := by
  have hr0 : 0 < r := by linarith
  have := h.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hr0.le] at this

lemma admissible_intervalIntegrable_rpow (hr : 1 < r) (htT : t ≤ T) (h : Admissible r T t ω) :
    IntervalIntegrable (fun s => ‖ω s‖ ^ r) volume t T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htT]
  exact admissible_integrableOn_rpow hr h

/-- The path of an admissible velocity is continuous on `[t, T]`. -/
theorem continuousOn_path_Icc (hr : 1 < r) (htT : t ≤ T) (h : Admissible r T t ω)
    (x : Euc d) : ContinuousOn (path x t ω) (Icc t T) := by
  have hi : IntegrableOn ω (uIcc t T) := by
    rw [uIcc_of_le htT]
    exact (integrableOn_Icc_iff_integrableOn_Ioc).2 (admissible_integrableOn hr h)
  have := intervalIntegral.continuousOn_primitive_interval (a := t) (b := T) (μ := volume) hi
  rw [uIcc_of_le htT] at this
  exact continuousOn_const.add this

lemma path_self (x : Euc d) (t : ℝ) (ω : ℝ → Euc d) : path x t ω t = x := by simp [path]

/-- The running cost `s ↦ L (y s) (ω s) - c (y s) s` is interval integrable for every
admissible velocity and every curve `y` continuous on `[t, T]`. -/
theorem intervalIntegrable_running {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
    {a b B A M Ac : ℝ} (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (htT : t ≤ T)
    (h : Admissible r T t ω) {y : ℝ → Euc d} (hy : ContinuousOn y (Icc t T)) :
    IntervalIntegrable (fun s => L (y s) (ω s) - c (y s) s) volume t T := by
  have hr := hL.one_lt
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htT]
  have hω := admissible_integrableOn hr h
  have hn := admissible_integrableOn_rpow hr h
  have hg : Integrable (fun s => B * (1 + ‖ω s‖ ^ r) + b) (volume.restrict (Ioc t T)) :=
    (((integrable_const _).add hn).const_mul _).add (integrable_const _)
  have hmeas : AEStronglyMeasurable (fun s => L (y s) (ω s)) (volume.restrict (Ioc t T)) := by
    have hp : AEStronglyMeasurable y (volume.restrict (Ioc t T)) :=
      (hy.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact hL.cont.comp_aestronglyMeasurable₂ hp hω.aestronglyMeasurable
  have hLint : IntegrableOn (fun s => L (y s) (ω s)) (Ioc t T) := by
    refine hg.mono' hmeas (Filter.Eventually.of_forall fun s => ?_)
    have h1 := hL.lower (y s) (ω s)
    have h2 := hL.upper (y s) (ω s)
    have hX : 0 ≤ ‖ω s‖ ^ r := by positivity
    have hB := hL.B_pos
    have ha := hL.a_pos
    have hb := hL.b_pos
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hcint : IntegrableOn (fun s => c (y s) s) (Ioc t T) := by
    have : ContinuousOn (fun s => c (y s) s) (Icc t T) :=
      hc.cont.comp_continuousOn (hy.prodMk continuousOn_id)
    exact (this.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  exact hLint.sub hcint

/-- Specialization of `intervalIntegrable_running` to the path of the velocity. -/
theorem intervalIntegrable_running_path {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ}
    {a b B A M Ac : ℝ} (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (htT : t ≤ T)
    (h : Admissible r T t ω) (x : Euc d) :
    IntervalIntegrable (fun s => L (path x t ω s) (ω s) - c (path x t ω s) s) volume t T :=
  intervalIntegrable_running hL hc htT h (continuousOn_path_Icc hL.one_lt htT h x)

/-! ### Hölder -/

/-- Hölder: `∫_t^T ‖ω‖ ≤ (T - t) ^ (1 - 1 / r) (∫_t^T ‖ω‖ ^ r) ^ (1 / r)`. -/
theorem integral_norm_le_holder (hr : 1 < r) (htT : t ≤ T) (h : Admissible r T t ω) :
    ∫ s in t..T, ‖ω s‖ ≤
      (T - t) ^ (1 - 1 / r) * (∫ s in t..T, ‖ω s‖ ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have hconj : r.HolderConjugate (r / (r - 1)) := by
    simpa [Real.conjExponent] using Real.HolderConjugate.conjExponent hr
  rw [intervalIntegral.integral_of_le htT, intervalIntegral.integral_of_le htT]
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hconj (μ := volume.restrict (Ioc t T))
    (f := fun s => ‖ω s‖) (g := fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun s => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ => zero_le_one) h.norm (memLp_const 1)
  have hexp : 1 / (r / (r - 1)) = 1 - 1 / r := by
    have : r - 1 ≠ 0 := by linarith
    field_simp
  simpa [mul_comm, Real.one_rpow, Measure.real, htT, mul_one, hexp] using hH

/-- `‖γ s - x‖ ≤ ∫_t^T ‖ω‖` for `s ∈ [t, T]`. -/
lemma norm_path_sub_le_integral (hr : 1 < r) (htT : t ≤ T) (h : Admissible r T t ω)
    {x : Euc d} {s : ℝ} (hs : s ∈ Icc t T) : ‖path x t ω s - x‖ ≤ ∫ σ in t..T, ‖ω σ‖ := by
  have hi : IntervalIntegrable (fun σ => ‖ω σ‖) volume t T :=
    (admissible_intervalIntegrable hr htT h).norm
  have : path x t ω s - x = ∫ σ in t..s, ω σ := by simp [path]
  rw [this]
  refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (Filter.Eventually.of_forall fun σ => norm_nonneg _) hi

/-- Hölder's inequality for the displacement:
`‖γ T - x‖ ≤ (T - t) ^ (1 - 1 / r) (∫_t^T ‖ω‖ ^ r) ^ (1 / r)`. -/
theorem norm_path_sub_le (hr : 1 < r) (htT : t ≤ T) (h : Admissible r T t ω) (x : Euc d) :
    ‖path x t ω T - x‖ ≤
      (T - t) ^ (1 - 1 / r) * (∫ s in t..T, ‖ω s‖ ^ r) ^ (1 / r) :=
  (norm_path_sub_le_integral hr htT h ⟨htT, le_rfl⟩).trans (integral_norm_le_holder hr htT h)

/-! ### Coercivity -/

/-- Coercivity of the action:
`action ≥ g x - (T - t) (b + M) + a ∫ ‖ω‖ ^ r - K ‖γ T - x‖`. -/
theorem action_coercive {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {g : Euc d → ℝ}
    {a b B A M Ac : ℝ} {K : NNReal} (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hg : LipschitzWith K g) (htT : t ≤ T) (h : Admissible r T t ω) (x : Euc d) :
    g x - (T - t) * (b + M) + a * (∫ s in t..T, ‖ω s‖ ^ r) - K * ‖path x t ω T - x‖ ≤
      action L c g T t x ω := by
  have hr := hL.one_lt
  have hI := intervalIntegrable_running_path hL hc htT h x
  have hn := admissible_intervalIntegrable_rpow hr htT h
  have hlow : ∫ s in t..T, (a * ‖ω s‖ ^ r - (b + M)) ≤
      ∫ s in t..T, (L (path x t ω s) (ω s) - c (path x t ω s) s) := by
    apply intervalIntegral.integral_mono_on htT ((hn.const_mul _).sub intervalIntegrable_const) hI
    intro s _
    have h1 := hL.lower (path x t ω s) (ω s)
    have h2 := (abs_le.1 (hc.bound (path x t ω s) s)).2
    linarith
  have hcalc : ∫ s in t..T, (a * ‖ω s‖ ^ r - (b + M)) =
      a * (∫ s in t..T, ‖ω s‖ ^ r) - (T - t) * (b + M) := by
    rw [intervalIntegral.integral_sub (hn.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hterm : g x - K * ‖path x t ω T - x‖ ≤ g (path x t ω T) := by
    have h1 := hg.dist_le_mul (path x t ω T) x
    rw [Real.dist_eq, dist_eq_norm] at h1
    have := (abs_le.1 h1).1
    linarith
  unfold action
  linarith

/-- The set of actions of admissible velocities is bounded below by an explicit constant. -/
theorem action_ge_young {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {g : Euc d → ℝ}
    {a b B A M Ac : ℝ} {K : NNReal} (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hg : LipschitzWith K g) (htT : t ≤ T) (h : Admissible r T t ω) (x : Euc d) :
    g x - (T - t) * (b + M + youngConst r a * (K : ℝ) ^ (r / (r - 1))) ≤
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
  have hy := young_scaled hr hL.a_pos hb0 hz0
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

/-! ### The value function -/

lemma nonempty_admissible : Nonempty {ω : ℝ → Euc d // Admissible r T t ω} :=
  ⟨⟨0, admissible_zero⟩⟩

/-- The set of actions is bounded below (so `value` is a genuine infimum). -/
theorem bddBelow_action {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {g : Euc d → ℝ}
    {a b B A M Ac : ℝ} {K : NNReal} (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hg : LipschitzWith K g) (htT : t ≤ T) (x : Euc d) :
    BddBelow (Set.range fun ω : {ω : ℝ → Euc d // Admissible r T t ω} =>
      action L c g T t x ω.1) := by
  refine ⟨g x - (T - t) * (b + M + youngConst r a * (K : ℝ) ^ (r / (r - 1))), ?_⟩
  rintro _ ⟨ω, rfl⟩
  exact action_ge_young hL hc hg htT ω.2 x

/-- `value ≤ action` for every admissible velocity. -/
theorem value_le_action {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {g : Euc d → ℝ}
    {a b B A M Ac : ℝ} {K : NNReal} (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hg : LipschitzWith K g) (htT : t ≤ T) (h : Admissible r T t ω) (x : Euc d) :
    value r L c g T t x ≤ action L c g T t x ω :=
  ciInf_le (bddBelow_action hL hc hg htT x) (⟨ω, h⟩ : {ω : ℝ → Euc d // Admissible r T t ω})

/-- A common lower bound for all actions is a lower bound for the value. -/
theorem le_value {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {g : Euc d → ℝ} {x : Euc d}
    {m : ℝ} (h : ∀ ω : ℝ → Euc d, Admissible r T t ω → m ≤ action L c g T t x ω) :
    m ≤ value r L c g T t x := by
  have : Nonempty {ω : ℝ → Euc d // Admissible r T t ω} := nonempty_admissible
  exact le_ciInf fun ω => h ω.1 ω.2

/-- The action of the zero velocity (the constant path). -/
theorem action_zero_le {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {g : Euc d → ℝ}
    {a b B A M Ac : ℝ} (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (htT : t ≤ T)
    (x : Euc d) : action L c g T t x 0 ≤ g x + (T - t) * (B + M) := by
  have hI := intervalIntegrable_running_path hL hc htT
    (admissible_zero (r := r) (T := T) (t := t)) x
  have hpath : ∀ s, path x t (0 : ℝ → Euc d) s = x := by intro s; simp [path]
  have hmono : ∫ s in t..T, (L (path x t 0 s) ((0 : ℝ → Euc d) s) - c (path x t 0 s) s) ≤
      ∫ _ in t..T, (B + M) := by
    apply intervalIntegral.integral_mono_on htT hI intervalIntegrable_const
    intro s _
    have h1 := hL.upper (path x t 0 s) 0
    have h2 := (abs_le.1 (hc.bound (path x t 0 s) s)).1
    have hr0 : (0 : ℝ) < r := by linarith [hL.one_lt]
    simp only [Pi.zero_apply, norm_zero, Real.zero_rpow hr0.ne', add_zero, mul_one] at h1 ⊢
    linarith
  unfold action
  rw [hpath T]
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-- Two-sided growth of the value function: for `t ≤ T`,
`g x - (T - t) (b + M + C(r, a) K ^ (r / (r - 1))) ≤ value t x ≤ g x + (T - t) (B + M)`. -/
theorem value_growth {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {g : Euc d → ℝ}
    {a b B A M Ac : ℝ} {K : NNReal} (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hg : LipschitzWith K g) (htT : t ≤ T) (x : Euc d) :
    g x - (T - t) * (b + M + youngConst r a * (K : ℝ) ^ (r / (r - 1))) ≤
        value r L c g T t x ∧
      value r L c g T t x ≤ g x + (T - t) * (B + M) :=
  ⟨le_value fun _ hω => action_ge_young hL hc hg htT hω x,
    (value_le_action hL hc hg htT admissible_zero x).trans (action_zero_le hL hc htT x)⟩

/-- At the terminal time the value is the terminal cost. -/
theorem value_terminal (r : ℝ) (L : Euc d → Euc d → ℝ) (c : Euc d → ℝ → ℝ) (g : Euc d → ℝ)
    (T : ℝ) (x : Euc d) : value r L c g T T x = g x := by
  have : Nonempty {ω : ℝ → Euc d // Admissible r T T ω} := nonempty_admissible
  unfold value action
  simp [path]

end Basics

end PDEBase.Control

end
