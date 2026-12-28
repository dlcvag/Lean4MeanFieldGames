/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.MetricSubsolutions
import PDEBase.Spec.HamiltonJacobi.MaximalSubsolutionFormulas
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Smoothing
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Paths

/-!
# The front propagation Hamiltonian `a(x) |p|`: tools for Theorems 2.49 and 2.54

Following Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Section 2.7
(`chapter2-HJ.tex`, lines 1860–1895): for `H(x, p) = a(x) ‖p‖` with `a` uniformly continuous and
`0 < α ≤ a ≤ β`, the hypotheses on `H` of the smoothing lemma hold, the minimal time to reach `x`
bounds every Lipschitz subsolution (Step 1), and the minimal time function is a Lipschitz
subsolution (Step 2).

## Main declarations

* `PDEBase.HamiltonJacobi.inner_le_of_local_dpp`: a dynamic programming inequality along a ray
  bounds the Fréchet superdifferential.
* `PDEBase.HamiltonJacobi.mem_globalLipschitzSubsolutions_front`: a function `W` with `W(0) = 0`,
  the Lipschitz bound `W(x) ≤ W(y) + ‖x - y‖ / α` and the local dynamic programming inequality
  `W(x) ≤ W(y) + ‖x - y‖ / κ` where `a ≥ κ` is a global Lipschitz subsolution of
  `a(x) ‖Du‖ = 1`.
* `PDEBase.HamiltonJacobi.minimalTimeSet_add_mem`: dynamic programming for the times.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- **A ray inequality bounds the superdifferential**: if `p` is in the Fréchet superdifferential
of `w` at `x` and `w(x) - w(x - s v) ≤ s c'` for small `s > 0` and every `c' > c`, then
`⟪p, v⟫ ≤ c`. -/
theorem inner_le_of_local_dpp {n : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p v : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hp : p ∈ frechetSuperdiffWithin Set.univ w x)
    (hdpp : ∀ c' > c, ∀ᶠ s in 𝓝[>] (0 : ℝ), w x - w (x - s • v) ≤ s * c') :
    inner ℝ p v ≤ c := by
  by_contra hcon
  push_neg at hcon
  set θ : ℝ := inner ℝ p v - c with hθ
  have hθpos : 0 < θ := by linarith
  have hv : 0 < ‖v‖ + 1 := by positivity
  set ε : ℝ := θ / (4 * (‖v‖ + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hc : Continuous (fun s : ℝ => x - s • v) := by fun_prop
  have ht : Tendsto (fun s : ℝ => x - s • v) (𝓝[>] (0 : ℝ)) (𝓝[Set.univ] x) := by
    rw [nhdsWithin_univ]
    have : Tendsto (fun s : ℝ => x - s • v) (𝓝 0) (𝓝 x) := by
      simpa using hc.tendsto 0
    exact this.mono_left nhdsWithin_le_nhds
  have h1 := ht.eventually (hp ε hεpos)
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioi (0 : ℝ) := eventually_mem_nhdsWithin
  obtain ⟨s, hs1, hs2, hs3⟩ :=
    (h1.and ((hdpp (c + θ / 2) (by linarith)).and hpos)).exists
  have hs3' : 0 < s := hs3
  have hsub : x - s • v - x = -(s • v) := by abel
  rw [hsub, inner_neg_right, norm_neg, inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs3'] at hs1
  have hkey : s * inner ℝ p v ≤ s * (c + θ / 2) + ε * (s * ‖v‖) := by linarith
  have hkey2 : inner ℝ p v ≤ c + θ / 2 + ε * ‖v‖ := by
    by_contra hh
    push_neg at hh
    have := mul_lt_mul_of_pos_left hh hs3'
    nlinarith
  have hε' : ε * ‖v‖ ≤ θ / 4 := by
    have : ε * ‖v‖ ≤ ε * (‖v‖ + 1) := by nlinarith
    calc ε * ‖v‖ ≤ ε * (‖v‖ + 1) := this
      _ = θ / 4 := by rw [hε]; field_simp
  linarith

/-- The hypotheses of the smoothing lemma hold for `H(x, p) = a(x) ‖p‖`. -/
theorem front_hyps {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ} {α β : ℝ}
    (ha_uc : UniformContinuous a) (hα : 0 < α) (haα : ∀ x, α ≤ a x) (haβ : ∀ x, a x ≤ β) :
    (∀ R > 0, ∃ M, ∀ (x q : EuclideanSpace ℝ (Fin n)), ‖q‖ < R → |a x * ‖q‖| ≤ M) ∧
    (∀ R > 0, UniformContinuousOn
      (Function.uncurry fun (y p : EuclideanSpace ℝ (Fin n)) => a y * ‖p‖)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℝ (Fin n) =>
      a x * ‖p‖)) := by
  have hnn : ∀ x, 0 ≤ a x := fun x => (hα.le).trans (haα x)
  refine ⟨fun R hR => ⟨β * R, fun x q hq => ?_⟩, fun R hR => ?_, fun x => ?_⟩
  · rw [abs_of_nonneg (mul_nonneg (hnn x) (norm_nonneg q))]
    exact mul_le_mul (haβ x) hq.le (norm_nonneg q) ((hnn x).trans (haβ x))
  · rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    have hβ : 0 < β := lt_of_lt_of_le hα ((haα 0).trans (haβ 0))
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.uniformContinuous_iff.mp ha_uc (ε / (2 * (R + 1)))
      (by positivity)
    refine ⟨min δ₁ (ε / (2 * (β + 1))), lt_min hδ₁ (by positivity), ?_⟩
    rintro ⟨y, p⟩ ⟨-, hp⟩ ⟨y', p'⟩ ⟨-, hp'⟩ hd
    rw [Prod.dist_eq] at hd
    simp only [Function.uncurry, Real.dist_eq]
    have hd1 : dist y y' < δ₁ :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hd (min_le_left _ _))
    have hd2 : dist p p' < ε / (2 * (β + 1)) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (min_le_right _ _))
    have h1 := hδ₁' hd1
    rw [Real.dist_eq] at h1
    have hpR : ‖p‖ < R := by simpa [dist_zero_right] using hp
    have h2 : |‖p‖ - ‖p'‖| ≤ dist p p' := by
      rw [dist_eq_norm]; exact abs_norm_sub_norm_le p p'
    calc |a y * ‖p‖ - a y' * ‖p'‖|
        = |(a y - a y') * ‖p‖ + a y' * (‖p‖ - ‖p'‖)| := by ring_nf
      _ ≤ |a y - a y'| * ‖p‖ + a y' * |‖p‖ - ‖p'‖| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg p), abs_of_nonneg (hnn y')]
      _ ≤ ε / (2 * (R + 1)) * R + β * (ε / (2 * (β + 1))) := by
          gcongr
          · exact (haβ y')
          · exact h2.trans hd2.le
      _ < ε := by
          have e1 : ε / (2 * (R + 1)) * R ≤ ε / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have e2 : β * (ε / (2 * (β + 1))) < ε / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
  · have := (convexOn_univ_norm (E := E n)).smul (hnn x)
    simpa [smul_eq_mul] using this

/-- **Step 2 of Tran's Theorem 2.49 (outline), the subsolution test** (`chapter2-HJ.tex`,
lines 1888–1895, with the proof of Theorem 2.47, Step 2, lines 1771–1800): a function `W` with the
Lipschitz bound `W(x) ≤ W(y) + ‖x - y‖ / α` and the local dynamic programming inequality
`W(x) ≤ W(y) + ‖x - y‖ / κ` for `y` near `x`, whenever `a ≥ κ > 0` near `x`, is a Lipschitz static
viscosity subsolution of `a(x) ‖Du‖ - 1 = 0`. -/
theorem mem_globalLipschitzSubsolutions_front {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ}
    (ha_cont : Continuous a) (hα : 0 < α) (haα : ∀ x, α ≤ a x)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} (hlip : ∀ x y, W x ≤ W y + ‖x - y‖ / α)
    (hloc : ∀ x, ∀ κ > 0, (∀ᶠ z in 𝓝 x, κ ≤ a z) → ∀ᶠ y in 𝓝 x, W x ≤ W y + ‖x - y‖ / κ) :
    W ∈ globalLipschitzSubsolutions
      (fun (y p : EuclideanSpace ℝ (Fin n)) => a y * ‖p‖) 1 := by
  refine ⟨⟨(1 / α).toNNReal, ?_⟩, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    have h1 := hlip x y
    have h2 := hlip y x
    rw [norm_sub_rev] at h2
    rw [Real.coe_toNNReal _ (by positivity), abs_le]
    have e : 1 / α * ‖x - y‖ = ‖x - y‖ / α := by ring
    rw [e]
    constructor <;> linarith
  · intro x _ p hp
    show a x * ‖p‖ - 1 ≤ 0
    by_cases hp0 : p = 0
    · simp [hp0]
    have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have hax : 0 < a x := lt_of_lt_of_le hα (haα x)
    set e : EuclideanSpace ℝ (Fin n) := ‖p‖⁻¹ • p with he
    have he1 : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpn.ne']
    have hpe : inner ℝ p e = ‖p‖ := by
      rw [he, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hbound : inner ℝ p e ≤ 1 / a x := by
      refine inner_le_of_local_dpp hp fun c' hc' => ?_
      have hc'pos : 0 < c' := lt_trans (by positivity) hc'
      set κ : ℝ := 1 / c' with hκ
      have hκpos : 0 < κ := by positivity
      have hκlt : κ < a x := by
        rw [hκ, one_div_lt (by positivity) hax]
        exact hc'
      have hz : ∀ᶠ z in 𝓝 x, κ ≤ a z := by
        filter_upwards [ha_cont.continuousAt.eventually (Ioi_mem_nhds hκlt)] with z hz
        exact hz.le
      have h1 := hloc x κ hκpos hz
      have hc : Continuous (fun s : ℝ => x - s • e) := by fun_prop
      have ht : Tendsto (fun s : ℝ => x - s • e) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        have : Tendsto (fun s : ℝ => x - s • e) (𝓝 0) (𝓝 x) := by
          simpa using hc.tendsto 0
        exact this.mono_left nhdsWithin_le_nhds
      have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioi (0 : ℝ) := eventually_mem_nhdsWithin
      filter_upwards [ht.eventually h1, hpos] with s hs hs0
      have hs0' : 0 < s := hs0
      have hnorm : ‖x - (x - s • e)‖ = s := by
        rw [sub_sub_cancel, norm_smul, he1, mul_one, Real.norm_eq_abs, abs_of_pos hs0']
      rw [hnorm] at hs
      have : s / κ = s * c' := by rw [hκ]; field_simp
      linarith
    rw [hpe] at hbound
    rw [le_div_iff₀ hax] at hbound
    linarith

/-- **Dynamic programming for the times** (Tran, Theorem 2.49, `chapter2-HJ.tex`,
lines 1888–1895, proof as for Theorem 2.47, Step 2): if `t` is a time in which `y` can be reached
from `K` at speed at most `a`, `a ≥ c > 0` along the segment from `y` to `x`, and `‖x - y‖ ≤ c T`,
then `t + T` is a time in which `x` can be reached from `K`. -/
theorem minimalTimeSet_add_mem {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {y x : EuclideanSpace ℝ (Fin n)} {c T t : ℝ}
    (hc : 0 < c) (hT : 0 < T) (hxy : ‖x - y‖ ≤ c * T)
    (hseg : ∀ r ∈ Set.Icc (0 : ℝ) 1, c ≤ a (y + r • (x - y)))
    (ht : t ∈ minimalTimeSet a K y) : t + T ∈ minimalTimeSet a K x := by
  obtain ⟨ht0, γ, hγac, hγ0, hγt, hγd⟩ := ht
  refine ⟨by linarith, concatPath γ (segPath y x t T) t, ?_, ?_, ?_, ?_⟩
  · exact absolutelyContinuousOnInterval_concatPath ht0.le hT.le hγac
      (absolutelyContinuousOnInterval_segPath y x t T _ _)
      (by rw [hγt, segPath_start])
  · rw [concatPath_apply_left _ _ ht0.le]; exact hγ0
  · rw [concatPath_apply_right _ _ (by linarith), segPath_end y x hT.ne']
  · rw [ae_restrict_iff' measurableSet_Ioo] at hγd ⊢
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
      rw [ae_iff]; simpa using (measure_singleton t : volume {t} = 0)
    filter_upwards [hγd, hne] with s hs hst hmem
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · rw [concatPath_apply_left _ _ hlt.le, deriv_concatPath_left _ _ hlt]
      exact hs ⟨hmem.1, hlt⟩
    · rw [concatPath_apply_right _ _ hgt, deriv_concatPath_right _ _ hgt, deriv_segPath]
      have hr : (s - t) / T ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by linarith) hT.le
        · rw [div_le_one hT]; linarith [hmem.2]
      refine le_trans ?_ (hseg _ hr)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / T)]
      rw [one_div, inv_mul_le_iff₀ hT]
      linarith

/-- The local dynamic programming inequality follows from the one along segments: if
`W(x) ≤ W(y) + ‖x - y‖ / κ` whenever `a ≥ κ` along the segment from `y` to `x`, then it holds for
`y` near `x` whenever `a ≥ κ` near `x`. -/
theorem front_loc_of_dpp {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdpp : ∀ y x' : EuclideanSpace ℝ (Fin n), ∀ κ : ℝ, 0 < κ →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, κ ≤ a (y + r • (x' - y))) → W x' ≤ W y + ‖x' - y‖ / κ) :
    ∀ x', ∀ κ > 0, (∀ᶠ z in 𝓝 x', κ ≤ a z) → ∀ᶠ y in 𝓝 x', W x' ≤ W y + ‖x' - y‖ / κ := by
  intro x' κ hκ hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hz
  filter_upwards [Metric.ball_mem_nhds x' hr] with y hy
  have h := hdpp y x' κ hκ (fun ρ hρ => hball _ ?_)
  · exact h
  · rw [Metric.mem_ball, dist_eq_norm]
    have : y + ρ • (x' - y) - x' = (1 - ρ) • (y - x') := by
      rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hρ.2])]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    calc (1 - ρ) * ‖y - x'‖ ≤ 1 * ‖y - x'‖ :=
          mul_le_mul_of_nonneg_right (by linarith [hρ.1]) (norm_nonneg _)
      _ < r := by rw [one_mul]; exact hy

/-- **Step 1 of Tran's Theorem 2.49** (`chapter2-HJ.tex`, lines 1888–1895, proof as for
Theorem 2.47, Step 1, lines 1740–1768): every Lipschitz static viscosity subsolution `v` of
`a(x) ‖Dv‖ = 1` satisfies `v(x) - v(0) ≤ t` for every time `t` in which `x` can be reached from
`0` at speed at most `a`. -/
theorem sub_le_of_mem_minimalTimeSet {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ} {α β : ℝ}
    (ha_uc : UniformContinuous a) (hα : 0 < α) (haα : ∀ x, α ≤ a x) (haβ : ∀ x, a x ≤ β)
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : v ∈ globalLipschitzSubsolutions (fun (y p : EuclideanSpace ℝ (Fin n)) => a y * ‖p‖) 1)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : t ∈ minimalTimeSet a {0} x) :
    v x - v 0 ≤ t := by
  obtain ⟨hbdd, huc, hconv⟩ := front_hyps ha_uc hα haα haβ
  obtain ⟨⟨K, hK⟩, hsub⟩ := hv
  obtain ⟨ht0, γ, hγac, hγ0, hγt, hγd⟩ := ht
  have hγ0' : γ 0 = 0 := hγ0
  have key := subsolution_sub_le_integral_of_ac (H := fun y p => a y * ‖p‖) (μ := 1) hbdd huc
    hconv hK hsub ht0 hγac (F := fun _ => (1 : ℝ)) intervalIntegrable_const (C := 1) (by
      filter_upwards [hγd] with s hs q η hη hq
      calc inner ℝ q (deriv γ s) ≤ ‖q‖ * ‖deriv γ s‖ := real_inner_le_norm q _
        _ ≤ ‖q‖ * a (γ s) := mul_le_mul_of_nonneg_left hs (norm_nonneg q)
        _ = a (γ s) * ‖q‖ := mul_comm _ _
        _ ≤ 1 + 1 * η := by linarith)
  rw [hγt, hγ0'] at key
  simpa using key

/-- **Tran's Theorem 2.49, the proof** (`chapter2-HJ.tex`, lines 1888–1895): for `a` uniformly
continuous with `0 < α ≤ a ≤ β`, `m₁(x)` is the infimum of the times in which `x` can be reached
from `0` at speed at most `a`. -/
theorem front_isGLB_minimalTimeSet_aux {n : ℕ} {a : EuclideanSpace ℝ (Fin n) → ℝ} {α β : ℝ}
    (ha_uc : UniformContinuous a) (hα : 0 < α) (haα : ∀ x, α ≤ a x) (haβ : ∀ x, a x ≤ β)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsGLB (minimalTimeSet a {0} x) (maximalSubsolution (fun y p => a y * ‖p‖) 1 x) := by
  set S : EuclideanSpace ℝ (Fin n) → Set ℝ := fun y => minimalTimeSet a {0} y with hS
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun y => sInf (S y) with hw
  have hbdd : ∀ y, BddBelow (S y) := fun y => ⟨0, fun t ht => ht.1.le⟩
  have hS0 : ∀ t : ℝ, 0 < t → t ∈ S 0 := by
    intro t ht
    refine ⟨ht, fun _ => 0, ?_, rfl, rfl, ?_⟩
    · exact (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin n))).lipschitzOnWith
        |>.absolutelyContinuousOnInterval
    · refine Filter.Eventually.of_forall fun s => ?_
      simp only [deriv_const', norm_zero]
      exact (hα.le).trans (haα _)
  have hne : ∀ y, (S y).Nonempty := by
    intro y
    refine ⟨1 + (‖y - 0‖ / α + 1), ?_⟩
    exact minimalTimeSet_add_mem (a := a) (K := {0}) (y := 0) (x := y) (c := α)
      (T := ‖y - 0‖ / α + 1) (t := 1) hα (by positivity) (by
        rw [mul_add, mul_div_cancel₀ _ hα.ne']; linarith [norm_nonneg (y - 0)])
      (fun r _ => haα _) (hS0 1 one_pos)
  have hdpp : ∀ y x' : EuclideanSpace ℝ (Fin n), ∀ c : ℝ, 0 < c →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, c ≤ a (y + r • (x' - y))) → w x' ≤ w y + ‖x' - y‖ / c := by
    intro y x' c hc hseg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hT : 0 < ‖x' - y‖ / c + ε := by positivity
    have hxy : ‖x' - y‖ ≤ c * (‖x' - y‖ / c + ε) := by
      rw [mul_add, mul_div_cancel₀ _ hc.ne']; nlinarith [hc]
    have h1 : w x' - (‖x' - y‖ / c + ε) ≤ w y := by
      refine le_csInf (hne y) fun t ht => ?_
      have := csInf_le (hbdd x') (minimalTimeSet_add_mem hc hT hxy hseg ht)
      have h2 : w x' ≤ t + (‖x' - y‖ / c + ε) := this
      linarith
    linarith
  have hwlip : ∀ x' y, w x' ≤ w y + ‖x' - y‖ / α := fun x' y =>
    hdpp y x' α hα (fun r _ => haα _)
  have hwloc : ∀ x', ∀ κ > 0, (∀ᶠ z in 𝓝 x', κ ≤ a z) →
      ∀ᶠ y in 𝓝 x', w x' ≤ w y + ‖x' - y‖ / κ := by
    intro x' κ hκ hz
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hz
    filter_upwards [Metric.ball_mem_nhds x' hr] with y hy
    have h := hdpp y x' κ hκ (fun ρ hρ => hball _ ?_)
    · exact h
    · rw [Metric.mem_ball, dist_eq_norm]
      have : y + ρ • (x' - y) - x' = (1 - ρ) • (y - x') := by
        rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hρ.2])]
      rw [Metric.mem_ball, dist_eq_norm] at hy
      calc (1 - ρ) * ‖y - x'‖ ≤ 1 * ‖y - x'‖ :=
            mul_le_mul_of_nonneg_right (by linarith [hρ.1]) (norm_nonneg _)
        _ < r := by rw [one_mul]; exact hy
  have hwG : w ∈ globalLipschitzSubsolutions
      (fun (y p : EuclideanSpace ℝ (Fin n)) => a y * ‖p‖) 1 :=
    mem_globalLipschitzSubsolutions_front ha_uc.continuous hα haα hwlip hwloc
  have hw0 : w 0 = 0 := by
    refine le_antisymm ?_ (le_csInf (hne 0) fun t ht => ht.1.le)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := csInf_le (hbdd 0) (hS0 ε hε)
    linarith
  have hstep1 : ∀ v ∈ globalLipschitzSubsolutions
      (fun (y p : EuclideanSpace ℝ (Fin n)) => a y * ‖p‖) 1, ∀ t ∈ S x, v x - v 0 ≤ t :=
    fun v hv t ht => sub_le_of_mem_minimalTimeSet ha_uc hα haα haβ hv ht
  refine ⟨fun t ht => ?_, fun b hb => ?_⟩
  · refine csSup_le ⟨w x - w 0, Set.mem_image_of_mem _ hwG⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hstep1 v hv t ht
  · obtain ⟨t₀, ht₀⟩ := hne x
    have hb' : b ≤ w x := le_csInf (hne x) hb
    have hbdd_above : BddAbove ((fun v : EuclideanSpace ℝ (Fin n) → ℝ => v x - v 0) ''
        globalLipschitzSubsolutions (fun (y p : EuclideanSpace ℝ (Fin n)) => a y * ‖p‖) 1) :=
      ⟨t₀, by rintro _ ⟨v, hv, rfl⟩; exact hstep1 v hv t₀ ht₀⟩
    have : w x - w 0 ≤ maximalSubsolution (fun y p => a y * ‖p‖) 1 x :=
      le_csSup hbdd_above ⟨w, hwG, rfl⟩
    rw [hw0] at this
    linarith

end PDEBase.HamiltonJacobi

end
