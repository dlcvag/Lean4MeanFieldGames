/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.FrechetDifferentials

/-!
# Supergradients of Semiconcave Functions

A function `u : E → ℝ` on a real inner product space is *semiconcave with constant `C`* if
`u (x + h) - 2 * u x + u (x - h) ≤ C * ‖h‖ ^ 2` for all `x, h`. No continuity or concavity is
assumed. A vector `p` is a (Fréchet) *supergradient* of `u` at `x` if
`u (x + h) ≤ u x + ⟪p, h⟫ + o(‖h‖)`.

## Main results

* `le_add_inner_add_of_isSupergradient`: the global supergradient inequality
  `u w ≤ u x + ⟪p, w - x⟫ + C / 2 * ‖w - x‖ ^ 2` (for every real `C`).
* `inner_sub_le_of_isSupergradient`: `⟪p - p', x - x'⟫ ≤ C * ‖x - x'‖ ^ 2`.
* `eq_of_isSupergradient_of_hasGradientAt`: at a point of differentiability the only
  supergradient is the gradient.
* `tendsto_supergradient`: supergradients of uniformly convergent semiconcave functions with a
  common constant converge to the gradient of the limit at a point of differentiability.
* `abs_second_diff_le_of_fderiv_fderiv_le`: a `C²` function whose second derivative has norm at
  most `B` has second differences bounded by `B * ‖h‖ ^ 2`.

Sources: Cannarsa and Sinestrari, *Semiconcave Functions, Hamilton–Jacobi Equations, and Optimal
Control*, Chapter 1 and Chapter 3; Rockafellar, *Convex Analysis*, Theorem 24.1.
-/

open Filter Topology Set

namespace AnalysisBase.Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `u` is semiconcave with constant `C`: `u (x + h) - 2 u x + u (x - h) ≤ C ‖h‖²`. -/
def IsSemiconcaveWith (C : ℝ) (u : E → ℝ) : Prop :=
  ∀ x h, u (x + h) - 2 * u x + u (x - h) ≤ C * ‖h‖ ^ 2

/-- **Global supergradient inequality.** A supergradient of a semiconcave function at `x` gives a
global quadratic upper bound. -/
theorem le_add_inner_add_of_isSupergradient {C : ℝ} {u : E → ℝ} {x p : E}
    (hu : IsSemiconcaveWith C u) (hp : IsSupergradient u x p) (w : E) :
    u w ≤ u x + inner ℝ p (w - x) + C / 2 * ‖w - x‖ ^ 2 := by
  set k : E := w - x with hk
  set ψ : ℝ → ℝ := fun t =>
    u (x + t • k) - u x - t * inner ℝ p k - C / 2 * t ^ 2 * ‖k‖ ^ 2 with hψ
  -- doubling
  have hdouble : ∀ t : ℝ, ψ (2 * t) ≤ 2 * ψ t := by
    intro t
    have h1 := hu (x + t • k) (t • k)
    have e1 : x + t • k + t • k = x + (2 * t) • k := by module
    have e2 : x + t • k - t • k = x := by module
    rw [e1, e2, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
    simp only [hψ]
    nlinarith [h1]
  have hiter : ∀ n : ℕ, ψ 1 ≤ 2 ^ n * ψ ((1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := hdouble ((1 / 2 : ℝ) ^ (n + 1))
      have e : 2 * (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n := by ring
      rw [e] at h2
      calc ψ 1 ≤ 2 ^ n * ψ ((1 / 2 : ℝ) ^ n) := ih
        _ ≤ 2 ^ n * (2 * ψ ((1 / 2 : ℝ) ^ (n + 1))) := by gcongr
        _ = 2 ^ (n + 1) * ψ ((1 / 2 : ℝ) ^ (n + 1)) := by ring
  have hts : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hψ1 : ∀ ε : ℝ, 0 < ε → ψ 1 ≤ ε * ‖k‖ := by
    intro ε hε
    have hT : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n) • k) atTop (𝓝 0) := by
      simpa using hts.smul_const k
    have hev := hT.eventually (hp ε hε)
    have hlim : Tendsto (fun n : ℕ => ε * ‖k‖ + |C| / 2 * ‖k‖ ^ 2 * (1 / 2 : ℝ) ^ n) atTop
        (𝓝 (ε * ‖k‖ + |C| / 2 * ‖k‖ ^ 2 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hts)
    rw [mul_zero, add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [hev] with n hn
    set t : ℝ := (1 / 2 : ℝ) ^ n with ht
    have ht0 : 0 ≤ t := by positivity
    have h2t : (2 : ℝ) ^ n * t = 1 := by rw [ht, ← mul_pow]; norm_num
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, inner_smul_right] at hn
    have hψt : ψ t ≤ ε * t * ‖k‖ + |C| / 2 * t ^ 2 * ‖k‖ ^ 2 := by
      simp only [hψ]
      have : -(C / 2 * t ^ 2 * ‖k‖ ^ 2) ≤ |C| / 2 * t ^ 2 * ‖k‖ ^ 2 := by
        have h3 : 0 ≤ t ^ 2 * ‖k‖ ^ 2 := by positivity
        nlinarith [neg_abs_le C, le_abs_self C]
      nlinarith [hn]
    calc ψ 1 ≤ 2 ^ n * ψ t := hiter n
      _ ≤ 2 ^ n * (ε * t * ‖k‖ + |C| / 2 * t ^ 2 * ‖k‖ ^ 2) := by gcongr
      _ = ε * ‖k‖ * (2 ^ n * t) + |C| / 2 * ‖k‖ ^ 2 * t * (2 ^ n * t) := by ring
      _ = ε * ‖k‖ + |C| / 2 * ‖k‖ ^ 2 * t := by rw [h2t]; ring
  have hψ1' : ψ 1 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hk0 : 0 ≤ ‖k‖ := norm_nonneg _
    have := hψ1 (ψ 1 / (2 * (‖k‖ + 1))) (by positivity)
    have h4 : ψ 1 / (2 * (‖k‖ + 1)) * ‖k‖ ≤ ψ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have e : x + (1 : ℝ) • k = w := by simp [hk]
  simp only [hψ, e, one_mul, one_pow] at hψ1'
  linarith

/-- **Monotonicity of supergradients.** -/
theorem inner_sub_le_of_isSupergradient {C : ℝ} {u : E → ℝ} {x x' p p' : E}
    (hu : IsSemiconcaveWith C u) (hp : IsSupergradient u x p) (hp' : IsSupergradient u x' p') :
    inner ℝ (p - p') (x - x') ≤ C * ‖x - x'‖ ^ 2 := by
  have h1 := le_add_inner_add_of_isSupergradient hu hp x'
  have h2 := le_add_inner_add_of_isSupergradient hu hp' x
  have e : ‖x' - x‖ = ‖x - x'‖ := norm_sub_rev _ _
  rw [e] at h1
  have i1 : inner ℝ p (x' - x) = -inner ℝ p (x - x') := by
    rw [← neg_sub x x', inner_neg_right]
  rw [i1] at h1
  rw [inner_sub_left]
  nlinarith [h1, h2]

/-- Helper: a vector `a` with `⟪a, h⟫ ≤ ε ‖h‖` near `0`, for every `ε > 0`, is zero. -/
private theorem eq_zero_of_forall_eventually_inner_le {a : E}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 (0 : E), inner ℝ a z ≤ ε * ‖z‖) : a = 0 := by
  by_contra ha
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hT : Tendsto (fun t : ℝ => t • a) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • a) (𝓝 0) (𝓝 ((0 : ℝ) • a)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hT.eventually (h (‖a‖ / 2) (by positivity))).and
    self_mem_nhdsWithin).exists
  have ht0' : 0 < t := ht0
  rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht0'] at ht
  nlinarith [mul_pos ht0' (mul_pos hpos hpos)]

section Gradient

variable [CompleteSpace E]

/-- **Supergradient at a point of differentiability.** -/
theorem eq_of_isSupergradient_of_hasGradientAt {u : E → ℝ} {x p d : E}
    (hd : HasGradientAt u d x) (hp : IsSupergradient u x p) : p = d := by
  have hlo := hasGradientAt_iff_isLittleO_nhds_zero.1 hd
  have : d - p = 0 := by
    refine eq_zero_of_forall_eventually_inner_le fun ε hε => ?_
    filter_upwards [hlo.def (half_pos hε), hp (ε / 2) (half_pos hε)] with z h1 h2
    rw [Real.norm_eq_abs, abs_le] at h1
    rw [inner_sub_left]
    linarith [h1.1, h1.2]
  exact (sub_eq_zero.1 this).symm

/-- **Convergence of supergradients.** If `w n` are semiconcave with the common constant `C`,
`w n → w'` uniformly, `w'` has gradient `d` at `y` and `p n` is a supergradient of `w n` at `y`,
then `p n → d`. -/
theorem tendsto_supergradient {C : ℝ} {w : ℕ → E → ℝ} {w' : E → ℝ} {d y : E} {p : ℕ → E}
    (hsc : ∀ n, IsSemiconcaveWith C (w n)) (hd : HasGradientAt w' d y)
    (hp : ∀ n, IsSupergradient (w n) y (p n))
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x, |w n x - w' x| ≤ ε) :
    Tendsto p atTop (𝓝 d) := by
  rw [Metric.tendsto_atTop]
  intro θ hθ
  set θ' : ℝ := θ / 2 with hθ'
  have hθ'0 : 0 < θ' := half_pos hθ
  have hlo := (hasGradientAt_iff_isLittleO_nhds_zero.1 hd).def (show 0 < θ' / 4 by positivity)
  obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff.mp hlo
  set s : ℝ := min (r / 2) (θ' / (|C| + 1)) with hs
  have hCs : 0 < |C| + 1 := by positivity
  have hs0 : 0 < s := lt_min (half_pos hr) (div_pos hθ'0 hCs)
  have hsr : s < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hsC : |C| * s ≤ θ' := by
    have h1 : s ≤ θ' / (|C| + 1) := min_le_right _ _
    rw [le_div_iff₀ hCs] at h1
    nlinarith [abs_nonneg C]
  obtain ⟨N, hN⟩ := hconv (θ' * s / 8) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  set a : E := d - p n with ha
  rw [dist_eq_norm, ← norm_neg, neg_sub]
  change ‖a‖ < θ
  by_cases ha0 : a = 0
  · rw [ha0, norm_zero]; exact hθ
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  set z : E := (s / ‖a‖) • a with hz
  have hznorm : ‖z‖ = s := by
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hzinner : inner ℝ a z = s * ‖a‖ := by
    rw [hz, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h1 := le_add_inner_add_of_isSupergradient (hsc n) (hp n) (y + z)
  rw [add_sub_cancel_left, hznorm] at h1
  have h2 := hN n hn (y + z)
  have h3 := hN n hn y
  have h4 := hrball (y := z) (by rw [dist_zero_right, hznorm]; exact hsr)
  rw [Real.norm_eq_abs, abs_le, hznorm] at h4
  rw [abs_le] at h2 h3
  have h5 : inner ℝ a z = inner ℝ d z - inner ℝ (p n) z := by rw [ha, inner_sub_left]
  have h6 : 0 ≤ |C| - C := by linarith [le_abs_self C]
  have h7 : C / 2 * s ^ 2 ≤ |C| / 2 * s ^ 2 := by
    nlinarith [sq_nonneg s, h6]
  have h8 : |C| / 2 * s ^ 2 ≤ θ' * s / 2 := by nlinarith [mul_le_mul_of_nonneg_right hsC hs0.le]
  have key : s * ‖a‖ ≤ θ' * s := by
    rw [← hzinner, h5]
    nlinarith [h1, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h7, h8]
  have : ‖a‖ ≤ θ' := le_of_mul_le_mul_left (by linarith) hs0
  linarith

end Gradient

/-- Helper: second difference of a one-dimensional function with Lipschitz derivative. -/
private theorem second_diff_one_dim {φ φ' : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (φ' s) s) {L : ℝ}
    (hL : ∀ u v, |φ' u - φ' v| ≤ L * |u - v|) : φ 1 - 2 * φ 0 + φ (-1) ≤ L := by
  set k : ℝ → ℝ := fun s => φ s + φ (-s) - L * s ^ 2 with hk
  have hkd : ∀ s, HasDerivAt k (φ' s - φ' (-s) - 2 * L * s) s := by
    intro s
    have h1 : HasDerivAt (fun s => φ (-s)) (φ' (-s) * -1) s :=
      (hφ (-s)).comp s (hasDerivAt_neg s)
    have h3 : HasDerivAt (fun s : ℝ => L * s ^ 2) (L * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul L
    exact (((hφ s).add h1).sub h3).congr_deriv (by ring)
  have hanti : AntitoneOn k (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s _ => (hkd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hkd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hkd s).deriv]
      have := hL s (-s)
      have h2 : s - -s = 2 * s := by ring
      rw [h2, abs_of_nonneg (by linarith [hs.out] : (0 : ℝ) ≤ 2 * s)] at this
      have := (abs_le.1 this).2
      nlinarith [hs.out]
  have := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
  simp only [hk, neg_zero, one_pow, mul_one, zero_pow two_ne_zero, mul_zero, sub_zero] at this
  linarith

/-- Helper: two-sided version. -/
private theorem abs_second_diff_one_dim {φ φ' : ℝ → ℝ} (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    {L : ℝ} (hL : ∀ u v, |φ' u - φ' v| ≤ L * |u - v|) :
    |φ 1 - 2 * φ 0 + φ (-1)| ≤ L := by
  have h1 := second_diff_one_dim hφ hL
  have h2 : -φ 1 - 2 * -φ 0 + -φ (-1) ≤ L := second_diff_one_dim (φ := fun s => -φ s)
    (φ' := fun s => -φ' s) (fun s => (hφ s).neg) (L := L) (fun u v => by
      have := hL u v
      rwa [show -φ' u - -φ' v = -(φ' u - φ' v) by ring, abs_neg])
  rw [abs_le]
  constructor <;> linarith

/-- **Second differences of a `C²` function.** If `f` is `C²` and the second derivative has
operator norm at most `B` everywhere, then
`|f (a + h) - 2 f a + f (a - h)| ≤ B ‖h‖²`. In particular `f` is semiconcave with constant `B`. -/
theorem abs_second_diff_le_of_fderiv_fderiv_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ B) (a h : E) :
    |f (a + h) - 2 * f a + f (a - h)| ≤ B * ‖h‖ ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdiff' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hlip : LipschitzWith B.toNNReal (fderiv ℝ f) :=
    lipschitzWith_of_nnnorm_fderiv_le hdiff' fun z => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hB0]
      exact hB z
  have hφ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (a + t • h)) (fderiv ℝ f (a + t • h) h) t := by
    intro t
    have hl : HasDerivAt (fun t : ℝ => a + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add a
    exact (hdiff (a + t • h)).hasFDerivAt.comp_hasDerivAt t hl
  have hL : ∀ u v : ℝ, |fderiv ℝ f (a + u • h) h - fderiv ℝ f (a + v • h) h| ≤
      (B * ‖h‖ ^ 2) * |u - v| := by
    intro u v
    have h1 := hlip.dist_le_mul (a + u • h) (a + v • h)
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hB0,
      show a + u • h - (a + v • h) = (u - v) • h by module, norm_smul, Real.norm_eq_abs] at h1
    have h2 := (fderiv ℝ f (a + u • h) - fderiv ℝ f (a + v • h)).le_opNorm h
    rw [← Real.norm_eq_abs, ← sub_apply]
    calc ‖(fderiv ℝ f (a + u • h) - fderiv ℝ f (a + v • h)) h‖
        ≤ ‖fderiv ℝ f (a + u • h) - fderiv ℝ f (a + v • h)‖ * ‖h‖ := h2
      _ ≤ (B * (|u - v| * ‖h‖)) * ‖h‖ := by gcongr
      _ = (B * ‖h‖ ^ 2) * |u - v| := by ring
  have := abs_second_diff_one_dim hφ hL
  simpa [sub_eq_add_neg, neg_smul] using this

/-- A `C²` function with `‖D²f‖ ≤ B` is semiconcave with constant `B`. -/
theorem isSemiconcaveWith_of_fderiv_fderiv_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ B) : IsSemiconcaveWith B f := fun x h =>
  (le_abs_self _).trans (abs_second_diff_le_of_fderiv_fderiv_le hf hB x h)

end AnalysisBase.Convex
