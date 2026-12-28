/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.PeriodicActionCompactness

/-!
# Minimizers of the action with an initial cost, for a periodic Lagrangian

Appendix D of Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`appendix-minimizers.tex`, lines 46 to 157), in the setting of
`PDEBase.Control.PeriodicActionCompactness` (paths in `ℝⁿ`, lifts of torus paths; see there).

The torus problem with initial cost `g` periodic is the `ℝⁿ` problem with free starting point: a
torus path lifts to `ℝⁿ` ending at the chosen lift of `x₁`, and `g` takes the same value on all
lifts of the starting point. For the fixed-endpoint value `V`, the book's torus `V(x₀)` is the
infimum over the lifts of `x₀` of the `ℝⁿ` value; the theorems here are for the `ℝⁿ` value with
fixed lifts of both endpoints, which is what the proof of Theorem D.1 uses.

## Main declarations

* `PDEBase.Control.exists_minimizer_fixedEndpoints`: Lemma D.2.
* `PDEBase.Control.lowerSemicontinuous_fixedEndpointValue`: Lemma D.4.
* `PDEBase.Control.exists_minimizer_initialCost`: Theorem D.1.
-/

open MeasureTheory Set Filter Topology Metric intervalIntegral

noncomputable section

namespace PDEBase.Control

variable {n : ℕ} {L : Euc n → Euc n → ℝ} {θ : ℝ}

section Basics

/-- The constant-speed path from `x₀` to `x₁`. -/
def straightVelocity (T : ℝ) (x₀ x₁ : Euc n) : ℝ → Euc n := fun _ => (1 / T) • (x₁ - x₀)

lemma straight_admissible {T : ℝ} (hT : 0 < T) (x₀ x₁ : Euc n) :
    Admissible 2 T 0 (straightVelocity T x₀ x₁) := by
  unfold Admissible straightVelocity
  exact memLp_const _

lemma straight_endpoint {T : ℝ} (hT : 0 < T) (x₀ x₁ : Euc n) :
    path x₀ 0 (straightVelocity T x₀ x₁) T = x₁ := by
  simp only [path, straightVelocity, intervalIntegral.integral_const, sub_zero, smul_smul]
  rw [mul_one_div_cancel hT.ne', one_smul]
  abel

lemma lagAction_ge (hL : IsPeriodicTonelli L θ) {K : ℝ} (hK : ∀ y v, -K ≤ L y v) {T : ℝ}
    (hT : 0 ≤ T) {ω : ℝ → Euc n} (hω : Admissible 2 T 0 ω) (x : Euc n) :
    -(K * T) ≤ lagAction L T x ω := by
  have h := intervalIntegral.integral_mono_on hT (intervalIntegrable_const (c := -K))
    (intervalIntegrable_lag_path hL hT hω x) (fun s _ => hK _ _)
  simp at h
  unfold lagAction
  linarith

lemma nonempty_class (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) (x₀ x₁ : Euc n) :
    Nonempty {ω : ℝ → Euc n // Admissible 2 T 0 ω ∧ path x₀ 0 ω T = x₁ ∧
      IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T} :=
  ⟨⟨straightVelocity T x₀ x₁, straight_admissible hT x₀ x₁, straight_endpoint hT x₀ x₁,
    intervalIntegrable_lag_path hL hT.le (straight_admissible hT x₀ x₁) x₀⟩⟩

lemma fixedValue_le_action (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) {x₀ x₁ : Euc n}
    {ω : ℝ → Euc n} (hω : Admissible 2 T 0 ω) (hend : path x₀ 0 ω T = x₁) :
    fixedEndpointValue L T x₀ x₁ ≤ lagAction L T x₀ ω := by
  obtain ⟨K, hK, hb⟩ := hL.lower_bound
  refine ciInf_le (f := fun ω : {ω : ℝ → Euc n // Admissible 2 T 0 ω ∧ path x₀ 0 ω T = x₁ ∧
      IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T} =>
    lagAction L T x₀ ω.1) ⟨-(K * T), ?_⟩ ⟨ω, hω, hend, intervalIntegrable_lag_path hL hT.le hω x₀⟩
  rintro _ ⟨ω', rfl⟩
  exact lagAction_ge hL hb hT.le ω'.2.1 x₀

lemma neg_le_value (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) (x₀ x₁ : Euc n) :
    ∃ K : ℝ, 0 < K ∧ -(K * T) ≤ fixedEndpointValue L T x₀ x₁ := by
  obtain ⟨K, hK, hb⟩ := hL.lower_bound
  haveI := nonempty_class hL hT x₀ x₁
  exact ⟨K, hK, le_ciInf fun ω => lagAction_ge hL hb hT.le ω.2.1 x₀⟩

lemma exists_near_minimizer (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) (x₀ x₁ : Euc n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ω : ℝ → Euc n, Admissible 2 T 0 ω ∧ path x₀ 0 ω T = x₁ ∧
      lagAction L T x₀ ω < fixedEndpointValue L T x₀ x₁ + ε := by
  haveI := nonempty_class hL hT x₀ x₁
  have : fixedEndpointValue L T x₀ x₁ < fixedEndpointValue L T x₀ x₁ + ε := by linarith
  obtain ⟨ω, hω⟩ := exists_lt_of_ciInf_lt this
  exact ⟨ω.1, ω.2.1, ω.2.2.1, hω⟩

/-- The upper bound for `V` (book, lines 72 to 75), through the straight line: for any `x₀`, `x₁`
in `ℝⁿ`, with the constant `K` of the quadratic upper bound. -/
lemma value_le_straight (hL : IsPeriodicTonelli L θ) {K : ℝ}
    (hbu : ∀ y v, L y v ≤ θ⁻¹ * ‖v‖ ^ 2 + K) {T : ℝ} (hT : 0 < T) (x₀ x₁ : Euc n) :
    fixedEndpointValue L T x₀ x₁ ≤ (θ⁻¹ * (‖x₁ - x₀‖ / T) ^ 2 + K) * T := by
  refine (fixedValue_le_action hL hT (straight_admissible hT x₀ x₁) (straight_endpoint hT x₀ x₁)).trans ?_
  have hω := straight_admissible hT x₀ x₁
  have h := intervalIntegral.integral_mono_on hT.le
    (intervalIntegrable_lag_path hL hT.le hω x₀) (intervalIntegrable_const
      (c := θ⁻¹ * (‖x₁ - x₀‖ / T) ^ 2 + K)) (fun s _ => by
      have := hbu (path x₀ 0 (straightVelocity T x₀ x₁) s) (straightVelocity T x₀ x₁ s)
      have e : ‖straightVelocity T x₀ x₁ s‖ = ‖x₁ - x₀‖ / T := by
        simp only [straightVelocity, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hT)]
        field_simp
      rw [e] at this
      exact this)
  simp at h
  unfold lagAction
  linarith

/-- The book's bound `V(x₀) ≤ (n / (2 θ T²) + K₀) T` when `‖x₁ - x₀‖² ≤ n`, which holds when
representatives of `x₀` and `x₁` are taken in the unit cube (lines 72 to 75). -/
lemma value_le_of_sq_le (hL : IsPeriodicTonelli L θ) {K : ℝ}
    (hbu : ∀ y v, L y v ≤ θ⁻¹ * ‖v‖ ^ 2 + K) {T : ℝ} (hT : 0 < T) {x₀ x₁ : Euc n}
    (hx : ‖x₁ - x₀‖ ^ 2 ≤ n) :
    fixedEndpointValue L T x₀ x₁ ≤ (θ⁻¹ * (n / T ^ 2) + K) * T := by
  refine (value_le_straight hL hbu hT x₀ x₁).trans ?_
  have hθ := hL.theta_pos
  have : (‖x₁ - x₀‖ / T) ^ 2 ≤ n / T ^ 2 := by
    rw [div_pow]; gcongr
  have h2 : θ⁻¹ * (‖x₁ - x₀‖ / T) ^ 2 ≤ θ⁻¹ * (n / T ^ 2) := by gcongr
  nlinarith

lemma sq_le_of_mem_cube {x₀ x₁ : Euc n} (h₀ : ∀ i, x₀ i ∈ Icc (0 : ℝ) 1)
    (h₁ : ∀ i, x₁ i ∈ Icc (0 : ℝ) 1) : ‖x₁ - x₀‖ ^ 2 ≤ n := by
  rw [EuclideanSpace.norm_sq_eq]
  have : ∀ i, ‖(x₁ - x₀) i‖ ^ 2 ≤ 1 := by
    intro i
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have := h₀ i; have := h₁ i
    nlinarith [(h₀ i).1, (h₀ i).2, (h₁ i).1, (h₁ i).2]
  calc ∑ i, ‖(x₁ - x₀) i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => this i
    _ = n := by simp

lemma displacement_le {T : ℝ} (hT : 0 < T) {ω : ℝ → Euc n} (hω : Admissible 2 T 0 ω) (x : Euc n) :
    ‖path x 0 ω T - x‖ ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, ‖ω s‖ ^ 2 := by
  have h := norm_path_sub_le_set hT.le hω x (a := 0) (b := T) ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩
  rw [path_self, uIoc_of_le hT.le] at h
  have h2 := integral_norm_le_sqrt hω (subset_refl (Ioc (0 : ℝ) T))
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), sub_zero] at h2
  have hN : 0 ≤ ∫ s in Ioc (0 : ℝ) T, ‖ω s‖ ^ 2 := integral_nonneg fun s => by positivity
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (h.trans h2) 2
  have e : ((∫ s in Ioc (0 : ℝ) T, ‖ω s‖ ^ 2) ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) ^ 2 =
      T * ∫ s in (0 : ℝ)..T, ‖ω s‖ ^ 2 := by
    rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hN, Real.sq_sqrt hT.le,
      intervalIntegral.integral_of_le hT.le, mul_comm]
  rw [e] at h3
  exact h3

end Basics

/-! ### Lemma D.2 -/

lemma start_eq_of_uniform {T : ℝ} (hT : 0 ≤ T) {x : ℕ → Euc n} {ω : ℕ → ℝ → Euc n}
    {φ : ℕ → ℕ} {x' : Euc n} {ω₀ : ℝ → Euc n} {x₀ : Euc n}
    (hunif : TendstoUniformlyOn (fun j => path (x (φ j)) 0 (ω (φ j))) (path x' 0 ω₀) atTop
      (Icc 0 T))
    (hx : Tendsto (fun j => x (φ j)) atTop (𝓝 x₀)) : x' = x₀ := by
  have h := hunif.tendsto_at (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)
  simp only [path_self] at h
  exact tendsto_nhds_unique h hx

/-- **Lemma D.2** (Tran, `appendix-minimizers.tex`, lines 59 to 66, proof lines 100 to 117): a
minimizer with both endpoints fixed. The proof follows the book: a minimizing sequence, Lemma D.3
for the limit, and the uniform convergence for the endpoints. -/
theorem exists_minimizer_fixedEndpoints (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    (x₀ x₁ : Euc n) :
    ∃ ω : ℝ → Euc n, Admissible 2 T 0 ω ∧ path x₀ 0 ω T = x₁ ∧
      ∀ ω' : ℝ → Euc n, Admissible 2 T 0 ω' → path x₀ 0 ω' T = x₁ →
        lagAction L T x₀ ω ≤ lagAction L T x₀ ω' := by
  set V := fixedEndpointValue L T x₀ x₁ with hV
  have hex : ∀ k : ℕ, ∃ ω : ℝ → Euc n, Admissible 2 T 0 ω ∧ path x₀ 0 ω T = x₁ ∧
      lagAction L T x₀ ω < V + 1 / ((k : ℝ) + 1) := fun k =>
    exists_near_minimizer hL hT x₀ x₁ (by positivity)
  choose ω hω hend hlt using hex
  have hge : ∀ k, V ≤ lagAction L T x₀ (ω k) := fun k => fixedValue_le_action hL hT (hω k) (hend k)
  have hC : ∀ k, lagAction L T x₀ (ω k) ≤ V + 1 := fun k => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith [hlt k]
  obtain ⟨φ, x', ω₀, hφ, hadm, hend', hunif, hlsc⟩ :=
    exists_subseq_lsc hL hT (x := fun _ => x₀) (ω := ω) (x₁ := x₁) hω hend hC
  have hx' : x' = x₀ := start_eq_of_uniform (x := fun _ => x₀) (ω := ω) hT.le hunif
    (show Tendsto (fun j => (fun _ : ℕ => x₀) (φ j)) atTop (𝓝 x₀) from tendsto_const_nhds)
  subst hx'
  have hA : Tendsto (fun k => lagAction L T x' (ω k)) atTop (𝓝 V) := by
    have := (tendsto_const_nhds (x := V)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this hge
      (fun k => (hlt k).le)
  rw [hA.liminf_eq] at hlsc
  exact ⟨ω₀, hadm, hend', fun ω' h1 h2 =>
    hlsc.trans (fixedValue_le_action hL hT h1 h2)⟩

/-! ### Lemma D.4 -/

/-- **Lemma D.4** (Tran, `appendix-minimizers.tex`, lines 121 to 123): the fixed-endpoint value is
lower semicontinuous in the starting point. -/
theorem lowerSemicontinuous_fixedEndpointValue (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    (x₁ : Euc n) : LowerSemicontinuous fun x₀ => fixedEndpointValue L T x₀ x₁ := by
  intro x₀ y hy
  by_contra hcon
  have hfreq : ∃ᶠ x' in 𝓝 x₀, fixedEndpointValue L T x' x₁ ≤ y := by
    by_contra h
    rw [Filter.not_frequently] at h
    exact hcon (h.mono fun x' hx' => not_le.1 hx')
  obtain ⟨ys, hys, hle⟩ := Filter.exists_seq_forall_of_frequently hfreq
  have hex : ∀ k, ∃ ω : ℝ → Euc n, Admissible 2 T 0 ω ∧ path (ys k) 0 ω T = x₁ ∧
      ∀ ω' : ℝ → Euc n, Admissible 2 T 0 ω' → path (ys k) 0 ω' T = x₁ →
        lagAction L T (ys k) ω ≤ lagAction L T (ys k) ω' := fun k =>
    exists_minimizer_fixedEndpoints hL hT (ys k) x₁
  choose ω hω hend hmin using hex
  have hAle : ∀ k, lagAction L T (ys k) (ω k) ≤ y := fun k => by
    haveI := nonempty_class hL hT (ys k) x₁
    have : lagAction L T (ys k) (ω k) ≤ fixedEndpointValue L T (ys k) x₁ :=
      le_ciInf fun ω' => hmin k ω'.1 ω'.2.1 ω'.2.2.1
    exact this.trans (hle k)
  obtain ⟨φ, x', ω₀, hφ, hadm, hend', hunif, hlsc⟩ :=
    exists_subseq_lsc hL hT (x := ys) (ω := ω) (x₁ := x₁) hω hend hAle
  have hx' : x' = x₀ := start_eq_of_uniform hT.le hunif (hys.comp hφ.tendsto_atTop)
  subst hx'
  obtain ⟨K, hK, hb⟩ := hL.lower_bound
  have hbdd : IsBoundedUnder (· ≥ ·) atTop fun k => lagAction L T (ys k) (ω k) :=
    isBoundedUnder_of ⟨-(K * T), fun k => lagAction_ge hL hb hT.le (hω k) (ys k)⟩
  have hl : liminf (fun k => lagAction L T (ys k) (ω k)) atTop ≤ y :=
    liminf_le_of_frequently_le (Eventually.of_forall hAle).frequently hbdd
  have := fixedValue_le_action hL hT hadm hend'
  linarith

/-! ### Theorem D.1 -/

/-- **Theorem D.1** (Tran, `appendix-minimizers.tex`, lines 50 to 53, proof lines 150 to 157): the
action plus a Lipschitz initial cost has a minimizer among paths ending at `x₁`. As in the book,
`V + g` is lower semicontinuous (Lemma D.4) and attains its minimum, and Lemma D.2 gives the path.
On `ℝⁿ` the compactness of the torus is replaced by the quadratic growth of `V` from the
coercivity of the action, so the minimum of `V + g` is attained on a closed ball. Periodicity of
`g` makes this the torus problem; the proof does not use it. -/
theorem exists_minimizer_initialCost (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T)
    (x₁ : Euc n) {g : Euc n → ℝ} {Kg : NNReal} (hg : LipschitzWith Kg g)
    (_hgper : AnalysisBase.Domains.IsPeriodic g) :
    ∃ (x₀ : Euc n) (ω : ℝ → Euc n), Admissible 2 T 0 ω ∧ path x₀ 0 ω T = x₁ ∧
      ∀ (x : Euc n) (ω' : ℝ → Euc n), Admissible 2 T 0 ω' → path x 0 ω' T = x₁ →
        lagAction L T x₀ ω + g x₀ ≤ lagAction L T x ω' + g x := by
  obtain ⟨K, hK, hb⟩ := hL.quadratic_bounds
  have hθ := hL.theta_pos
  set V : Euc n → ℝ := fun x => fixedEndpointValue L T x x₁ with hV
  have hlsc : LowerSemicontinuous fun x => V x + g x :=
    (lowerSemicontinuous_fixedEndpointValue hL hT x₁).add hg.continuous.lowerSemicontinuous
  -- coercivity of `V`
  set a₁ : ℝ := θ / (4 * T) with ha₁
  have ha₁0 : 0 < a₁ := by positivity
  have hVlow : ∀ x, a₁ * ‖x₁ - x‖ ^ 2 - K * T ≤ V x := by
    intro x
    haveI := nonempty_class hL hT x x₁
    refine le_ciInf fun ω => ?_
    have h1 := coercive hL (fun y v => (hb y v).1) hT.le ω.2.1 x
    have h2 := displacement_le hT ω.2.1 x
    rw [ω.2.2.1] at h2
    have h3 : a₁ * ‖x₁ - x‖ ^ 2 ≤ θ / 4 * ∫ s in (0 : ℝ)..T, ‖ω.1 s‖ ^ 2 := by
      rw [ha₁, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [h2, hθ]
    show a₁ * ‖x₁ - x‖ ^ 2 - K * T ≤ lagAction L T x ω.1
    linarith
  have hVx₁ : V x₁ ≤ K * T := by
    have := value_le_straight hL (fun y v => (hb y v).2) hT x₁ x₁
    simpa using this
  -- the radius
  set R : ℝ := (Kg + 2 * K * T + 1) / a₁ + 1 with hR
  have hR1 : 1 ≤ R := by have : 0 ≤ (Kg + 2 * K * T + 1) / a₁ := by positivity
                         linarith
  have hout : ∀ x, R < ‖x₁ - x‖ → V x₁ + g x₁ < V x + g x := by
    intro x hx
    set r := ‖x₁ - x‖ with hr
    have hgx : g x₁ - Kg * r ≤ g x := by
      have := hg.dist_le_mul x₁ x
      rw [Real.dist_eq, dist_eq_norm] at this
      have := (abs_le.1 this).2
      linarith
    have hA : (Kg + 2 * K * T + 1) / a₁ * a₁ = Kg + 2 * K * T + 1 := by field_simp
    have hr1 : 1 ≤ r := hR1.trans hx.le
    have h5 : a₁ * r > Kg + 2 * K * T + 1 := by
      have : (Kg + 2 * K * T + 1) / a₁ < r - 1 := by linarith
      have := mul_lt_mul_of_pos_right this ha₁0
      nlinarith
    have h6 : a₁ * r ^ 2 - K * T ≤ V x := hVlow x
    have hr0 : 0 < r := by linarith
    have h7 : r * (Kg + 2 * K * T + 1) < r * (a₁ * r) := mul_lt_mul_of_pos_left h5 hr0
    have hKT : 0 ≤ K * T := by positivity
    have h8 : 2 * K * T + 1 ≤ r * (Kg + 2 * K * T + 1) - Kg * r := by
      nlinarith [hr1, hKT]
    have h9 : a₁ * r ^ 2 = r * (a₁ * r) := by ring
    linarith [hVx₁, h6, hgx, h7, h8, h9]
  have hne : (closedBall x₁ R).Nonempty := ⟨x₁, mem_closedBall_self (by linarith)⟩
  obtain ⟨a, ha, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne (isCompact_closedBall x₁ R)
    (hlsc.lowerSemicontinuousOn _)
  have hglob : ∀ x, V a + g a ≤ V x + g x := by
    intro x
    by_cases hx : x ∈ closedBall x₁ R
    · exact hmin hx
    · have hx' : R < ‖x₁ - x‖ := by
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hx
        exact hx
      have h1 := hout x hx'
      have h2 : V a + g a ≤ V x₁ + g x₁ := hmin (mem_closedBall_self (by linarith) : x₁ ∈ closedBall x₁ R)
      linarith
  obtain ⟨ω, hω, hend, hmω⟩ := exists_minimizer_fixedEndpoints hL hT a x₁
  refine ⟨a, ω, hω, hend, fun x ω' h1 h2 => ?_⟩
  have e1 : lagAction L T a ω ≤ V a := by
    haveI := nonempty_class hL hT a x₁
    exact le_ciInf fun ω'' => hmω ω''.1 ω''.2.1 ω''.2.2.1
  have e2 : V x ≤ lagAction L T x ω' := fixedValue_le_action hL hT h1 h2
  have := hglob x
  linarith

end PDEBase.Control

end
