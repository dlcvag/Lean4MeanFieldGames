/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.FirstVariation

/-!
# The Hamilton–Jacobi equation for the value function at points of differentiability

For the Tonelli problem of `PDEBase.Control` (value `u (t, x) = inf ∫_t^T (L (γ, γ') - c (γ, s)) ds
+ g (γ T)`), the value function satisfies the Hamilton–Jacobi equation
`u_t = H (x, D_x u) + c (x, t)` at every point `(x₀, t₀)`, `0 < t₀ < T`, at which it is Fréchet
differentiable in `(x, t)`, where `H x p = sup_v (-⟪p, v⟫ - L x v)`; and by Rademacher's theorem
this is the case at almost every point (Evans, *Partial Differential Equations*, Section 10.3.3,
Theorem 2, p. 596, and Section 3.3.3, Theorem 5, p. 127; Bardi–Capuzzo-Dolcetta, Chapter III).
No viscosity theory is used.

## Main declarations

* `PDEBase.HamiltonJacobi.hamiltonian`: `H x p = ⨆ v, (-⟪p, v⟫ - L x v)`; it is finite
  (`bddAbove_hamiltonian`) and Lipschitz in `x` (`abs_hamiltonian_sub_le`).
* `PDEBase.HamiltonJacobi.hj_ge`: the inequality `H + c ≤ u_t`, from the constant-velocity
  competitor and the dynamic programming principle.
* `PDEBase.HamiltonJacobi.hj_le`: the inequality `u_t ≤ H + c`, from an optimal path, whose speed is
  bounded (`PDEBase.Control.speed_bound`), and the Fenchel inequality.
* `PDEBase.HamiltonJacobi.hj_at_differentiability`: the identity at a differentiability point.
* `PDEBase.HamiltonJacobi.hj_ae`: the identity at almost every point of `E × (0, T)`.

## Implementation notes

The `≤` half does not need Jensen's inequality: with `D = D_x u (x₀, t₀)`, the Fenchel inequality
`L (y, v) ≥ -⟪D, v⟫ - H (y, D)` integrates along the optimal path to the exact term
`-⟪D, γ (t₀ + h) - x₀⟫` and a Riemann sum of the continuous function `H (γ, D) + c (γ, ·)`.
The speed bound makes `γ (t₀ + h) - x₀ = O (h)`, which is what the first-order expansion of `u`
needs.

The value function is defined by an infimum for every time, but only its values on `[0, T]` are
meaningful. The a.e. statement is proved for the clamped function `t ↦ u (clamp t)`, which is
globally Lipschitz in `(x, t)`, and transferred back on `0 < t < T`, where it agrees with `u` near
the point.
-/

open MeasureTheory Set Filter Topology intervalIntegral PDEBase.Control

noncomputable section

namespace PDEBase.HamiltonJacobi

variable {d : ℕ}

/-- The Hamiltonian `H x p = ⨆ v, (-⟪p, v⟫ - L x v)` of a Lagrangian `L x v`. -/
def hamiltonian (L : Euc d → Euc d → ℝ) (x p : Euc d) : ℝ :=
  ⨆ v : Euc d, (-inner ℝ p v - L x v)

/-- The gradient in `x` of a linear form on `E × ℝ`. -/
def gradX (ℓ : Euc d × ℝ →L[ℝ] ℝ) : Euc d :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm (ℓ.comp (ContinuousLinearMap.inl ℝ (Euc d) ℝ))

lemma inner_gradX (ℓ : Euc d × ℝ →L[ℝ] ℝ) (w : Euc d) : inner ℝ (gradX ℓ) w = ℓ (w, 0) := by
  simp [gradX, InnerProductSpace.toDual_symm_apply]

/-! ### The Hamiltonian is finite and Lipschitz in the position -/

section Hamiltonian

variable {r : ℝ} {L : Euc d → Euc d → ℝ} {a b B A : ℝ}

lemma neg_inner_sub_le (hL : IsTonelli r L a b B A) (x p v : Euc d) :
    -inner ℝ p v - L x v ≤ youngConst r a * ‖p‖ ^ (r / (r - 1)) + b := by
  have h1 := young_scaled (r := r) (κ := a) (β := ‖p‖) (z := ‖v‖) hL.one_lt hL.a_pos
    (norm_nonneg _) (norm_nonneg _)
  have h2 : -inner ℝ p v ≤ ‖p‖ * ‖v‖ := by
    have := real_inner_le_norm (-p) v
    simpa [inner_neg_left] using this
  have h3 := hL.lower x v
  linarith

lemma bddAbove_hamiltonian (hL : IsTonelli r L a b B A) (x p : Euc d) :
    BddAbove (range fun v : Euc d => -inner ℝ p v - L x v) :=
  ⟨_, by rintro _ ⟨v, rfl⟩; exact neg_inner_sub_le hL x p v⟩

/-- The defining inequality `-⟪p, v⟫ - L x v ≤ H x p`. -/
lemma le_hamiltonian (hL : IsTonelli r L a b B A) (x p v : Euc d) :
    -inner ℝ p v - L x v ≤ hamiltonian L x p :=
  le_ciSup (bddAbove_hamiltonian hL x p) v

lemma hamiltonian_le_add (hL : IsTonelli r L a b B A) (x y p : Euc d) :
    hamiltonian L x p ≤ hamiltonian L y p + A * ‖x - y‖ := by
  refine ciSup_le fun v => ?_
  have h1 := le_hamiltonian hL y p v
  have h2 := (abs_le.1 (hL.lipschitz x y v)).1
  linarith

/-- The Hamiltonian is `A`-Lipschitz in the position. -/
lemma abs_hamiltonian_sub_le (hL : IsTonelli r L a b B A) (x y p : Euc d) :
    |hamiltonian L x p - hamiltonian L y p| ≤ A * ‖x - y‖ := by
  have h1 := hamiltonian_le_add hL x y p
  have h2 := hamiltonian_le_add hL y x p
  rw [norm_sub_rev] at h2
  rw [abs_le]
  constructor <;> linarith

lemma lipschitzWith_hamiltonian (hL : IsTonelli r L a b B A) (p : Euc d) :
    LipschitzWith A.toNNReal (fun x => hamiltonian L x p) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ hL.A_nonneg, Real.dist_eq, dist_eq_norm]
  exact abs_hamiltonian_sub_le hL x y p

/-- Near-maximizers: no attainment of the supremum is needed. -/
lemma exists_lt_hamiltonian (x p : Euc d) {ε : ℝ} (hε : 0 < ε)
    (_hbdd : BddAbove (range fun v : Euc d => -inner ℝ p v - L x v)) :
    ∃ v : Euc d, hamiltonian L x p - ε < -inner ℝ p v - L x v := by
  have : hamiltonian L x p - ε < hamiltonian L x p := sub_lt_self _ hε
  obtain ⟨v, hv⟩ := exists_lt_of_lt_ciSup this
  exact ⟨v, hv⟩

end Hamiltonian

/-! ### Elementary facts -/

section Elementary

variable {r T t : ℝ}

lemma path_const (x : Euc d) (t : ℝ) (v : Euc d) (s : ℝ) :
    path x t (fun _ => v) s = x + (s - t) • v := by
  simp [path]

lemma admissible_const (v : Euc d) : Admissible r T t (fun _ => v) := by
  unfold Admissible
  exact memLp_const v

/-- `∫_{t₀}^{t₀+h} f` is within `ε h` of `h f(t₀)` when `f` is `ε`-close to `f(t₀)` on
`(t₀, t₀+h]`. -/
lemma abs_integral_sub_le {f : ℝ → ℝ} {t₀ h ε : ℝ} (hh : 0 ≤ h)
    (hint : IntervalIntegrable f volume t₀ (t₀ + h))
    (hb : ∀ s ∈ Ioc t₀ (t₀ + h), |f s - f t₀| ≤ ε) :
    |(∫ s in t₀..t₀ + h, f s) - h * f t₀| ≤ ε * h := by
  have e : (∫ s in t₀..t₀ + h, f s) - h * f t₀ = ∫ s in t₀..t₀ + h, (f s - f t₀) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const]
    simp
  rw [e]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + h)
    (f := fun s => f s - f t₀) (C := ε) (fun s hs => by
      rw [uIoc_of_le (by linarith)] at hs
      simpa using hb s hs)
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at this
  exact this

/-- Continuity from the right, in the form used in the integral estimates. -/
lemma exists_bound_right {f : ℝ → ℝ} {t₀ T ε : ℝ} (hf : ContinuousWithinAt f (Icc t₀ T) t₀)
    (hε : 0 < ε) : ∃ δ > 0, ∀ s ∈ Icc t₀ T, s < t₀ + δ → |f s - f t₀| ≤ ε := by
  rw [Metric.continuousWithinAt_iff] at hf
  obtain ⟨δ, hδ, h⟩ := hf ε hε
  refine ⟨δ, hδ, fun s hs hsδ => ?_⟩
  have := h hs (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1])
  rw [Real.dist_eq] at this
  exact this.le

/-- The first-order expansion of `F` at `(x₀, t₀)`, along curves leaving to the right with
horizontal speed at most `c`. -/
lemma diff_quot {F : Euc d × ℝ → ℝ} {ℓ : Euc d × ℝ →L[ℝ] ℝ} {x₀ : Euc d} {t₀ : ℝ}
    (hF : HasFDerivAt F ℓ (x₀, t₀)) {c : ℝ} (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x : Euc d) (h : ℝ), 0 < h → h < δ → ‖x - x₀‖ ≤ c * h →
      |F (x, t₀ + h) - F (x₀, t₀) - (ℓ (x - x₀, 0) + ℓ (0, 1) * h)| ≤ ε * h := by
  have hc1 : 0 < c + 1 := by linarith
  have hlo := hF.isLittleO.def (show 0 < ε / (c + 1) by positivity)
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨ρ, hρ, hball⟩ := hlo
  refine ⟨ρ / (c + 1), by positivity, fun x h hh hhδ hx => ?_⟩
  have hnorm : ‖((x, t₀ + h) : Euc d × ℝ) - (x₀, t₀)‖ ≤ (c + 1) * h := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    refine max_le (hx.trans (by nlinarith)) ?_
    rw [add_sub_cancel_left, abs_of_pos hh]; nlinarith
  have hdist : dist ((x, t₀ + h) : Euc d × ℝ) (x₀, t₀) < ρ := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt hnorm ?_
    rw [div_eq_mul_inv] at hhδ
    have := (lt_div_iff₀ hc1).1 hhδ
    linarith
  have h1 := hball hdist
  have hL : ℓ (((x, t₀ + h) : Euc d × ℝ) - (x₀, t₀)) = ℓ (x - x₀, 0) + ℓ (0, 1) * h := by
    have : (((x, t₀ + h) : Euc d × ℝ) - (x₀, t₀)) =
        (x - x₀, (0 : ℝ)) + h • ((0 : Euc d), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul]
    simp [mul_comm]
  rw [hL, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  calc ε / (c + 1) * ‖((x, t₀ + h) : Euc d × ℝ) - (x₀, t₀)‖ ≤ ε / (c + 1) * ((c + 1) * h) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = ε * h := by field_simp

/-- The displacement of a path with speed at most `Mv`. -/
lemma norm_path_sub_le_of_speed {ω : ℝ → Euc d} {x : Euc d} {Mv s : ℝ} (hts : t ≤ s)
    (hsT : s ≤ T) (hspd : ∀ᵐ u ∂(volume.restrict (Ioc t T)), ‖ω u‖ ≤ Mv) :
    ‖path x t ω s - x‖ ≤ Mv * (s - t) := by
  have e : path x t ω s - x = ∫ σ in t..s, ω σ := by simp [path]
  rw [e]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (f := ω) (g := fun _ => Mv) hts
    (by
      have := (ae_restrict_iff' measurableSet_Ioc).1 hspd
      filter_upwards [this] with σ hσ hmem
      exact hσ ⟨hmem.1, hmem.2.trans hsT⟩) intervalIntegrable_const
  simpa [mul_comm] using h1

end Elementary

/-! ### The identity at a point of differentiability -/

section HJ

variable {r T : ℝ} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {g : Euc d → ℝ}
  {a b B A M Ac : ℝ} {K : NNReal} {x₀ : Euc d} {t₀ : ℝ} {ℓ : Euc d × ℝ →L[ℝ] ℝ}

/-- `u_t ≥ H (x₀, D_x u) + c (x₀, t₀)` at a point of differentiability: the constant velocity
`v` followed by an optimal tail is a competitor. -/
theorem hj_ge (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hg : LipschitzWith K g)
    (ht : t₀ ∈ Ioo 0 T)
    (hF : HasFDerivAt (fun z : Euc d × ℝ => value r L c g T z.2 z.1) ℓ (x₀, t₀)) :
    hamiltonian L x₀ (gradX ℓ) + c x₀ t₀ ≤ ℓ (0, 1) := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  set D := gradX ℓ with hD
  set b' := ℓ (0, 1) with hb'
  set ε := (hamiltonian L x₀ D + c x₀ t₀ - b') / 6 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨v, hv⟩ := exists_lt_hamiltonian x₀ D hεpos (bddAbove_hamiltonian hL x₀ D)
  set γ : ℝ → Euc d := fun s => x₀ + (s - t₀) • v with hγ
  have hγc : Continuous γ := by simp only [hγ]; fun_prop
  set gf : ℝ → ℝ := fun s => L (γ s) v - c (γ s) s with hgf
  have hgc : Continuous gf :=
    (hL.cont.comp (hγc.prodMk continuous_const)).sub (hc.cont.comp (hγc.prodMk continuous_id))
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.1 hgc.continuousAt ε hεpos
  obtain ⟨δ₂, hδ₂, hq2⟩ := diff_quot hF (norm_nonneg v) hεpos
  set h := min (δ₁ / 2) (min (δ₂ / 2) ((T - t₀) / 2)) with hh
  have hhpos : 0 < h := lt_min (by linarith) (lt_min (by linarith) (by linarith [ht.2]))
  have hh2 : h < δ₂ := by
    have := (min_le_right (δ₁ / 2) (min (δ₂ / 2) ((T - t₀) / 2))).trans (min_le_left _ _)
    linarith
  have hh3 : h < T - t₀ := by
    have := (min_le_right (δ₁ / 2) (min (δ₂ / 2) ((T - t₀) / 2))).trans (min_le_right _ _)
    linarith [ht.2]
  have hh1 : h < δ₁ := by
    have := min_le_left (δ₁ / 2) (min (δ₂ / 2) ((T - t₀) / 2)); linarith
  have hst : t₀ + h ≤ T := by linarith
  have hts : t₀ ≤ t₀ + h := by linarith
  have hdpp := value_le_run_add_value hL hc hg hts hst
    (admissible_const (r := r) (T := T) (t := t₀) v) x₀
  have e : ∀ σ, path x₀ t₀ (fun _ => v) σ = γ σ := fun σ => path_const x₀ t₀ v σ
  simp only [e] at hdpp
  have hγh : γ (t₀ + h) = x₀ + h • v := by simp [hγ]
  rw [hγh] at hdpp
  have hbd : ∀ s ∈ Ioc t₀ (t₀ + h), |gf s - gf t₀| ≤ ε := by
    intro s hs
    have := hδ₁' (show dist s t₀ < δ₁ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    rw [Real.dist_eq] at this
    exact this.le
  have hI := abs_integral_sub_le hhpos.le (hgc.intervalIntegrable _ _) hbd
  have hg0 : gf t₀ = L x₀ v - c x₀ t₀ := by simp [hgf, hγ]
  have hq3 := hq2 (x₀ + h • v) h hhpos hh2
    (by rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hhpos, mul_comm])
  have hℓ : ℓ (x₀ + h • v - x₀, 0) = h * inner ℝ D v := by
    rw [add_sub_cancel_left, ← inner_gradX, inner_smul_right]
  rw [hℓ] at hq3
  have hq4 := (abs_le.1 hq3).2
  have hI' := (abs_le.1 hI).2
  rw [hg0] at hI'
  have key : 0 ≤ h * (L x₀ v - c x₀ t₀ + inner ℝ D v + b' + 2 * ε) := by
    change value r L c g T t₀ x₀ ≤ _ at hdpp
    change |value r L c g T (t₀ + h) (x₀ + h • v) - value r L c g T t₀ x₀ - _| ≤ _ at hq3
    linarith [(abs_le.1 hq3).2]
  have key2 := (mul_nonneg_iff_of_pos_left hhpos).1 key
  linarith

/-- `u_t ≤ H (x₀, D_x u) + c (x₀, t₀)` at a point of differentiability: an optimal path, whose
speed is bounded, is the competitor. -/
theorem hj_le (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac)
    (hs : IsSmooth L c) (hg : LipschitzWith K g) (ht : t₀ ∈ Ioo 0 T)
    (hF : HasFDerivAt (fun z : Euc d × ℝ => value r L c g T z.2 z.1) ℓ (x₀, t₀)) :
    ℓ (0, 1) ≤ hamiltonian L x₀ (gradX ℓ) + c x₀ t₀ := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hr := hL.one_lt
  set D := gradX ℓ with hD
  set b' := ℓ (0, 1) with hb'
  set ε := (b' - (hamiltonian L x₀ D + c x₀ t₀)) / 6 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have hT0 : 0 ≤ T := ht.1.le.trans ht.2.le
  obtain ⟨ω, hω, hopt⟩ := exists_minimizer hL hc hg ht.2.le x₀
  have hspd := speed_bound hL hc hAc hs hg hT0 ht.1.le ht.2.le hω hopt
  set Mv := speedConst r a b B (K + T * (A + Ac)) with hMv
  have hMv0 : 0 ≤ Mv := le_trans zero_le_one (one_le_speedConst _ _ _ _ _)
  set γ : ℝ → Euc d := path x₀ t₀ ω with hγ
  have hγc : ContinuousOn γ (Icc t₀ T) := continuousOn_path_Icc hr ht.2.le hω x₀
  set G : ℝ → ℝ := fun s => hamiltonian L (γ s) D + c (γ s) s with hG
  have hGc : ContinuousOn G (Icc t₀ T) := by
    have h1 : ContinuousOn (fun s => hamiltonian L (γ s) D) (Icc t₀ T) :=
      (lipschitzWith_hamiltonian hL D).continuous.comp_continuousOn hγc
    exact h1.add (hc.cont.comp_continuousOn (hγc.prodMk continuousOn_id))
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_bound_right
    (hGc.continuousWithinAt (left_mem_Icc.2 ht.2.le)) hεpos
  obtain ⟨δ₂, hδ₂, hq2⟩ := diff_quot hF hMv0 hεpos
  set h := min (δ₁ / 2) (min (δ₂ / 2) ((T - t₀) / 2)) with hh
  have hhpos : 0 < h := lt_min (by linarith) (lt_min (by linarith) (by linarith [ht.2]))
  have hh2 : h < δ₂ := by
    have := (min_le_right (δ₁ / 2) (min (δ₂ / 2) ((T - t₀) / 2))).trans (min_le_left _ _)
    linarith
  have hh3 : h < T - t₀ := by
    have := (min_le_right (δ₁ / 2) (min (δ₂ / 2) ((T - t₀) / 2))).trans (min_le_right _ _)
    linarith [ht.2]
  have hh1 : h < δ₁ := by
    have := min_le_left (δ₁ / 2) (min (δ₂ / 2) ((T - t₀) / 2)); linarith
  have hst : t₀ + h ≤ T := by linarith
  have hts : t₀ ≤ t₀ + h := by linarith
  -- equality in the dynamic programming principle along the optimal path
  have hv0 : action L c g T t₀ x₀ ω = value r L c g T t₀ x₀ :=
    le_antisymm (le_value fun ω' hω' => hopt ω' hω') (value_le_action hL hc hg ht.2.le hω x₀)
  have hdp : value r L c g T t₀ x₀ =
      (∫ σ in t₀..t₀ + h, (L (γ σ) (ω σ) - c (γ σ) σ)) + value r L c g T (t₀ + h) (γ (t₀ + h)) := by
    rw [← hv0, action_split hL hc hts hst hω x₀, tail_optimal hL hc hg hts hst hω x₀ hopt]
  have hdisp : ‖γ (t₀ + h) - x₀‖ ≤ Mv * h := by
    have := norm_path_sub_le_of_speed (x := x₀) hts hst hspd
    rwa [add_sub_cancel_left] at this
  have hq3 := hq2 (γ (t₀ + h)) h hhpos hh2 hdisp
  have hℓ : ℓ (γ (t₀ + h) - x₀, 0) = inner ℝ D (γ (t₀ + h) - x₀) := (inner_gradX ℓ _).symm
  rw [hℓ] at hq3
  have hq4 := (abs_le.1 hq3).1
  -- the integral comparison
  have hmonoI : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume t₀ T →
      IntervalIntegrable f volume t₀ (t₀ + h) := fun hf =>
    hf.mono_set (by rw [uIcc_of_le ht.2.le, uIcc_of_le hts]; exact Icc_subset_Icc le_rfl hst)
  have hωi : IntervalIntegrable ω volume t₀ (t₀ + h) := by
    refine IntervalIntegrable.mono_set (admissible_intervalIntegrable hr ht.2.le hω) ?_
    rw [uIcc_of_le ht.2.le, uIcc_of_le hts]; exact Icc_subset_Icc le_rfl hst
  have hgi : IntervalIntegrable G volume t₀ (t₀ + h) :=
    (hGc.mono (Icc_subset_Icc le_rfl hst)).intervalIntegrable_of_Icc hts
  have hrun : IntervalIntegrable (fun s => L (γ s) (ω s) - c (γ s) s) volume t₀ (t₀ + h) :=
    hmonoI (intervalIntegrable_running_path hL hc ht.2.le hω x₀)
  have hinner : IntervalIntegrable (fun s => inner ℝ D (ω s)) volume t₀ (t₀ + h) :=
    ⟨(innerSL ℝ D).integrable_comp hωi.1, (innerSL ℝ D).integrable_comp hωi.2⟩
  have hneg : IntervalIntegrable (fun s => -inner ℝ D (ω s)) volume t₀ (t₀ + h) := hinner.neg
  have hf_int : IntervalIntegrable (fun s => -inner ℝ D (ω s) - G s) volume t₀ (t₀ + h) :=
    hneg.sub hgi
  have hmono : ∫ s in t₀..t₀ + h, (-inner ℝ D (ω s) - G s) ≤
      ∫ s in t₀..t₀ + h, (L (γ s) (ω s) - c (γ s) s) := by
    refine intervalIntegral.integral_mono_on hts hf_int hrun fun s _ => ?_
    have := le_hamiltonian hL (γ s) D (ω s)
    simp only [hG]
    linarith
  have hflip : ∫ s in t₀..t₀ + h, (-inner ℝ D (ω s) - G s) =
      -inner ℝ D (γ (t₀ + h) - x₀) - ∫ s in t₀..t₀ + h, G s := by
    rw [intervalIntegral.integral_sub hneg hgi, intervalIntegral.integral_neg]
    have h1 : ∫ s in t₀..t₀ + h, inner ℝ D (ω s) = inner ℝ D (∫ s in t₀..t₀ + h, ω s) :=
      (innerSL ℝ D).intervalIntegral_comp_comm hωi
    have h2 : γ (t₀ + h) - x₀ = ∫ s in t₀..t₀ + h, ω s := by simp [hγ, path]
    rw [h1, h2]
  have hbd : ∀ s ∈ Ioc t₀ (t₀ + h), |G s - G t₀| ≤ ε := fun s hs =>
    hδ₁' s ⟨hs.1.le, hs.2.trans hst⟩ (by linarith [hs.2])
  have hI := abs_integral_sub_le hhpos.le hgi hbd
  have hg0 : G t₀ = hamiltonian L x₀ D + c x₀ t₀ := by simp [hG, hγ, path_self]
  have hI' := (abs_le.1 hI).2
  rw [hg0] at hI'
  rw [hflip] at hmono
  have key : h * (b' - (hamiltonian L x₀ D + c x₀ t₀) - 2 * ε) ≤ 0 := by
    change |value r L c g T (t₀ + h) (γ (t₀ + h)) - value r L c g T t₀ x₀ - _| ≤ _ at hq3
    linarith [(abs_le.1 hq3).1]
  have key2 : b' - (hamiltonian L x₀ D + c x₀ t₀) - 2 * ε ≤ 0 := by
    by_contra hc'
    exact absurd key (not_le.2 (mul_pos hhpos (not_le.1 hc')))
  rw [hε] at key2
  linarith

/-- **The Hamilton–Jacobi identity at a point of differentiability.** If `(x, t) ↦ u (t, x)` is
Fréchet differentiable at `(x₀, t₀)`, `0 < t₀ < T`, with derivative `ℓ`, then
`u_t = H (x₀, D_x u) + c (x₀, t₀)`, where `D_x u = gradX ℓ` and `u_t = ℓ (0, 1)`. -/
theorem hj_at_differentiability (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac)
    (hAc : 0 ≤ Ac) (hs : IsSmooth L c) (hg : LipschitzWith K g) (ht : t₀ ∈ Ioo 0 T)
    (hF : HasFDerivAt (fun z : Euc d × ℝ => value r L c g T z.2 z.1) ℓ (x₀, t₀)) :
    ℓ (0, 1) = hamiltonian L x₀ (gradX ℓ) + c x₀ t₀ :=
  le_antisymm (hj_le hL hc hAc hs hg ht hF) (hj_ge hL hc hg ht hF)

end HJ

/-! ### Almost everywhere -/

section Ae

variable {r T : ℝ} {L : Euc d → Euc d → ℝ} {c : Euc d → ℝ → ℝ} {g : Euc d → ℝ}
  {a b B A M Ac : ℝ} {K : NNReal}

/-- Time clamped to `[0, T]`. -/
def clampT (T t : ℝ) : ℝ := max 0 (min t T)

lemma clampT_of_mem {t : ℝ} (ht : t ∈ Icc 0 T) : clampT T t = t := by
  simp [clampT, min_eq_left ht.2, max_eq_right ht.1]

lemma clampT_mem (hT : 0 ≤ T) (t : ℝ) : clampT T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma abs_clampT_sub_le (T t s : ℝ) : |clampT T t - clampT T s| ≤ |t - s| := by
  unfold clampT
  have h1 := abs_min_sub_min_le_max t T s T
  have h2 := abs_max_sub_max_le_max (0 : ℝ) (min t T) 0 (min s T)
  have e2 : max |(0 : ℝ) - 0| |min t T - min s T| = |min t T - min s T| := by simp
  have e1 : max |t - s| |T - T| = |t - s| := by simp
  rw [e2] at h2
  rw [e1] at h1
  exact h2.trans h1

/-- The value function with time clamped to `[0, T]`, as a function of `(x, t)`. -/
def valueExt (r : ℝ) (L : Euc d → Euc d → ℝ) (c : Euc d → ℝ → ℝ) (g : Euc d → ℝ) (T : ℝ)
    (z : Euc d × ℝ) : ℝ :=
  value r L c g T (clampT T z.2) z.1

/-- The clamped value function is globally Lipschitz in `(x, t)`. -/
lemma lipschitzWith_valueExt (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac)
    (hs : IsSmooth L c) (hg : LipschitzWith K g) (hT : 0 ≤ T) :
    ∃ C : NNReal, LipschitzWith C (valueExt r L c g T) := by
  set C0 : ℝ := T * (A + Ac) + K with hC0
  set Ct : ℝ := max (B + M) ((K + T * (A + Ac)) * speedConst r a b B (K + T * (A + Ac)) + b + M)
    with hCt
  have hA0 := hL.A_nonneg
  have hC0n : 0 ≤ C0 := by have := K.2; positivity
  have hCtn : 0 ≤ Ct := by
    have h1 : 0 ≤ B + M := by
      have := hL.B_pos
      have := (abs_nonneg (c 0 0)).trans (hc.bound 0 0)
      linarith
    exact h1.trans (le_max_left _ _)
  have hsum : 0 ≤ C0 + Ct := add_nonneg hC0n hCtn
  refine ⟨(C0 + Ct).toNNReal, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
  rw [Real.coe_toNNReal _ hsum, Real.dist_eq]
  have hd1 : ‖z.1 - z'.1‖ ≤ dist z z' := by
    have := le_max_left (dist z.1 z'.1) (dist z.2 z'.2)
    rwa [← Prod.dist_eq, dist_eq_norm] at this
  have hd2 : |z.2 - z'.2| ≤ dist z z' := by
    have := le_max_right (dist z.1 z'.1) (dist z.2 z'.2)
    rw [← Prod.dist_eq, Real.dist_eq] at this; exact this
  have e1 : |valueExt r L c g T z - valueExt r L c g T (z'.1, z.2)| ≤ C0 * ‖z.1 - z'.1‖ := by
    have hcm := clampT_mem hT z.2
    have := value_lipschitz_x hL hc hg hcm.2 z'.1 (z.1 - z'.1)
    rw [add_sub_cancel] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have : (T - clampT T z.2) * (A + Ac) ≤ T * (A + Ac) :=
      mul_le_mul_of_nonneg_right (by linarith [hcm.1]) (by linarith)
    linarith
  have e2 : |valueExt r L c g T (z'.1, z.2) - valueExt r L c g T z'| ≤ Ct * |z.2 - z'.2| := by
    have hc1 := clampT_mem hT z.2
    have hc2 := clampT_mem hT z'.2
    have hcc := abs_clampT_sub_le T z.2 z'.2
    simp only [valueExt]
    rcases le_total (clampT T z.2) (clampT T z'.2) with h | h
    · have := value_time_lipschitz_of_speed hL hc hAc hs hg hT hc1.1 h hc2.2 z'.1
      rw [abs_of_nonpos (by linarith : clampT T z.2 - clampT T z'.2 ≤ 0)] at hcc
      refine this.trans ?_
      nlinarith [hCtn]
    · have := value_time_lipschitz_of_speed hL hc hAc hs hg hT hc2.1 h hc1.2 z'.1
      rw [abs_sub_comm]
      rw [abs_of_nonneg (by linarith : 0 ≤ clampT T z.2 - clampT T z'.2)] at hcc
      refine this.trans ?_
      nlinarith [hCtn]
  calc |valueExt r L c g T z - valueExt r L c g T z'|
      = |(valueExt r L c g T z - valueExt r L c g T (z'.1, z.2)) +
          (valueExt r L c g T (z'.1, z.2) - valueExt r L c g T z')| := by ring_nf
    _ ≤ |valueExt r L c g T z - valueExt r L c g T (z'.1, z.2)| +
          |valueExt r L c g T (z'.1, z.2) - valueExt r L c g T z'| := abs_add_le _ _
    _ ≤ (C0 + Ct) * dist z z' := by
        nlinarith [mul_le_mul_of_nonneg_left hd1 hC0n, mul_le_mul_of_nonneg_left hd2 hCtn]

/-- **The Hamilton–Jacobi identity holds almost everywhere** in `E × (0, T)`: at almost every
point `(x, t)` with `0 < t < T`, the value function is Fréchet differentiable in `(x, t)` and
`u_t = H (x, D_x u) + c (x, t)`. -/
theorem hj_ae (hL : IsTonelli r L a b B A) (hc : IsReward c M Ac) (hAc : 0 ≤ Ac)
    (hs : IsSmooth L c) (hg : LipschitzWith K g) (hT : 0 ≤ T) :
    ∀ᵐ z ∂(volume : Measure (Euc d × ℝ)), z.2 ∈ Ioo 0 T →
      ∃ ℓ : Euc d × ℝ →L[ℝ] ℝ,
        HasFDerivAt (fun w : Euc d × ℝ => value r L c g T w.2 w.1) ℓ z ∧
        ℓ (0, 1) = hamiltonian L z.1 (gradX ℓ) + c z.1 z.2 := by
  obtain ⟨C, hC⟩ := lipschitzWith_valueExt hL hc hAc hs hg hT
  have : (volume : Measure (Euc d × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume.prod volume : Measure (Euc d × ℝ)).IsAddHaarMeasure)
  filter_upwards [hC.ae_differentiableAt (μ := (volume : Measure (Euc d × ℝ)))] with z hz hzt
  have hev : (fun w : Euc d × ℝ => value r L c g T w.2 w.1) =ᶠ[𝓝 z] valueExt r L c g T := by
    have hopen : IsOpen {w : Euc d × ℝ | w.2 ∈ Ioo 0 T} :=
      isOpen_Ioo.preimage continuous_snd
    filter_upwards [hopen.mem_nhds hzt] with w hw
    simp [valueExt, clampT_of_mem (Ioo_subset_Icc_self hw)]
  have hF : HasFDerivAt (fun w : Euc d × ℝ => value r L c g T w.2 w.1)
      (fderiv ℝ (valueExt r L c g T) z) z :=
    hz.hasFDerivAt.congr_of_eventuallyEq hev
  exact ⟨_, hF, hj_at_differentiability hL hc hAc hs hg hzt hF⟩

end Ae

end PDEBase.HamiltonJacobi

end
