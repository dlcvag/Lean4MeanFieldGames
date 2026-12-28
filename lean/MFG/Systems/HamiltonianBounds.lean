/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Pointwise Hamiltonian bounds

Pointwise estimates from Gomes–Üçer (2026), `main.tex`: coupled monotonicity and convexity,
lines 539–558; growth assumptions, lines 614–616; derived bounds, lines 626–634.
The statements follow H1–H3 in `GU_EARLY_PLAN.md`, including density zero and
constants uniform in the Hamiltonian, its gradient, and the nonnegative potential.

The segment/Young argument adapts the stationary pilot in
`Papers/FerreiraGomesUcer2025/PilotReprove.lean` to the Euclidean norm, density zero,
and a variable nonnegative potential; this module has no paper imports.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace MFG.Systems


private theorem convex_of_gradient_monotone {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ p, HasGradientAt f (g p) p)
    (hmono : ∀ p q, 0 ≤ inner ℝ (g p - g q) (p - q)) :
    ConvexOn ℝ univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  let v := y - x
  let l := fun t : ℝ => x + t • v
  let φ := fun t : ℝ => f (l t)
  have hd (t : ℝ) : HasDerivAt φ (inner ℝ (g (l t)) v) t := by
    exact (hgrad (l t)).hasFDerivAt.comp_hasDerivAt t
      (by simpa only [l, id_eq, Pi.add_def, zero_add, one_smul] using
        (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v))
  have hm : Monotone (deriv φ) := by
    intro s t hst
    rcases hst.eq_or_lt with h | h
    · exact le_of_eq (congrArg (deriv φ) h)
    rw [(hd s).deriv, (hd t).deriv]
    have he : l t - l s = (t - s) • v := by dsimp [l]; module
    have hh := hmono (l t) (l s)
    rw [he, inner_smul_right, inner_sub_left] at hh
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sub_pos.mpr h)).mp hh)
  have hc : ConvexOn ℝ univ φ :=
    (hm.monotoneOn _).convexOn_of_deriv convex_univ
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
  have hh := hc.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
  have he : l (a * 0 + b * 1) = a • x + b • y := by
    dsimp [l, v]
    have ha' : a = 1 - b := by linarith
    rw [ha']
    module
  simpa only [φ, smul_eq_mul, he, l, zero_smul, add_zero, one_smul,
    v, add_sub_cancel] using hh

/-- Pointwise consequences include zero density by continuity at that boundary. -/
theorem antitone_convex_of_coupled_monotone
    {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ p m, 0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p)
    (hcont : ∀ p, ContinuousOn (H p) (Ici 0))
    (hmono : ∀ p₁ p₂ m₁ m₂, 0 ≤ m₁ → 0 ≤ m₂ →
      0 ≤ (-H p₁ m₁ + H p₂ m₂) * (m₁ - m₂) +
        inner ℝ (m₁ • G p₁ m₁ - m₂ • G p₂ m₂) (p₁ - p₂)) :
    (∀ p, AntitoneOn (H p) (Ici 0)) ∧
      ∀ m, 0 ≤ m → ConvexOn ℝ univ (fun p => H p m) := by
  have hc (m : ℝ) (hm : 0 < m) : ConvexOn ℝ univ (fun p => H p m) := by
    apply convex_of_gradient_monotone (fun p => H p m) (fun p => G p m)
      (fun p => hgrad p m hm.le)
    intro p q
    have hh := hmono p q m m hm.le hm.le
    simp only [sub_self, mul_zero, zero_add, ← smul_sub, inner_smul_left,
      RCLike.conj_to_real] at hh
    exact (mul_nonneg_iff_of_pos_left hm).mp hh
  constructor
  · intro p x hx y hy hxy
    rcases hxy.eq_or_lt with h | h
    · exact le_of_eq (congrArg (H p) h.symm)
    have hh := hmono p p y x hy hx
    simp only [sub_self, inner_zero_right, add_zero] at hh
    have := (mul_nonneg_iff_of_pos_right (sub_pos.mpr h)).mp hh
    linarith
  · intro m hm
    refine ⟨convex_univ, ?_⟩
    intro p hp q hq a b ha hb hab
    apply le_on_closure (s := Ioi (0 : ℝ))
      (f := H (a • p + b • q)) (g := fun m => a * H p m + b * H q m)
      (fun r hr => (hc r hr).2 hp hq ha hb hab)
    · simpa only [closure_Ioi] using hcont (a • p + b • q)
    · simpa only [closure_Ioi, Pi.add_def] using
        ((hcont p).const_mul a).add ((hcont q).const_mul b)
    · simpa only [closure_Ioi, mem_Ici] using hm


private lemma young_epsilon {α ε : ℝ} (hα : 1 < α) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a * b ≤ K * a ^ α + ε * b ^ (Real.conjExponent α) := by
  have hc := Real.HolderConjugate.conjExponent hα
  let q := Real.conjExponent α
  have hq : 0 < q := hc.symm.pos
  let t := (ε * q) ^ q⁻¹
  have ht : 0 < t := Real.rpow_pos_of_pos (mul_pos hε hq) _
  have htq : t ^ q = ε * q := Real.rpow_inv_rpow (mul_pos hε hq).le hq.ne'
  refine ⟨1 / (t ^ α * α), by positivity, ?_⟩
  intro a b ha hb
  have hy := Real.young_inequality_of_nonneg (div_nonneg ha ht.le)
    (mul_nonneg ht.le hb) hc
  have hp : (a / t) * (t * b) = a * b := by field_simp
  rw [hp, Real.div_rpow ha ht.le, Real.mul_rpow ht.le hb, htq] at hy
  convert hy using 1
  dsimp [q] at *
  field_simp

/-- The improved upper bound has one constant uniform in H, V, p, and m. -/
theorem upper_bound_of_gradient_growth
    {d : ℕ} {α β C : ℝ} (hα : 1 < α) (hβ : 1 < β) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
        (G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
        (V : ℝ), 0 ≤ V →
        (∀ p m, 0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p) →
        (∀ m, 0 ≤ m → H 0 m ≤ -(m ^ (β - 1)) / C + C * V) →
        (∀ p m, 0 ≤ m → ‖G p m‖ ≤
          C * (‖p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) +
            V ^ ((α - 1) / α))) →
        ∀ p m, 0 ≤ m → H p m ≤ C' * (‖p‖ ^ α + V) - m ^ (β - 1) / C' := by
  have ha : 0 < α := by linarith
  have ha1 : α - 1 ≠ 0 := by linarith
  obtain ⟨K, hK, hYoung⟩ := young_epsilon hα
    (show 0 < 1 / (2 * C * C) by positivity)
  obtain ⟨L, hL, hPotential⟩ := young_epsilon hα (show (0 : ℝ) < 1 by norm_num)
  let D := max (C * (K + L + 1)) (2 * C)
  have hDC : 2 * C ≤ D := le_max_right _ _
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hDC
  have hDK : C * (K + L + 1) ≤ D := le_max_left _ _
  refine ⟨D, hD, ?_⟩
  intro H G V hV hgrad hzero hgrowth p m hm
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ => H (t • p) m)
        (inner ℝ (G (t • p) m) p) (Icc (0 : ℝ) 1) t := by
    intro t _
    convert ((hgrad (t • p) m hm).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const p)).hasDerivWithinAt using 1 <;> simp [Function.comp_def]
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖inner ℝ (G (t • p) m) p‖ ≤
        C * (‖p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) +
          V ^ ((α - 1) / α)) * ‖p‖ := by
    intro t ht
    have ht' : ‖t • p‖ ≤ ‖p‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    have hr := Real.rpow_le_rpow (norm_nonneg _) ht' (by linarith : 0 ≤ α - 1)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hgrowth (t • p) m hm).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC.le)) (norm_nonneg p))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbound
  simp only [one_smul, zero_smul, Real.norm_eq_abs] at hmvt
  have hstart : H p m ≤ -m ^ (β - 1) / C + C * V +
      C * (‖p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) +
        V ^ ((α - 1) / α)) * ‖p‖ := by
    linarith [le_abs_self (H p m - H 0 m), hzero m hm]
  have hmasspower : (m ^ (((α - 1) / α) * (β - 1))) ^
      Real.conjExponent α = m ^ (β - 1) := by
    rw [← Real.rpow_mul hm]
    congr 1
    dsimp [Real.conjExponent]
    field_simp
  have hpotentialpower : (V ^ ((α - 1) / α)) ^ Real.conjExponent α = V := by
    rw [← Real.rpow_mul hV]
    have hexp : (α - 1) / α * Real.conjExponent α = 1 := by
      dsimp [Real.conjExponent]
      field_simp
    rw [hexp, Real.rpow_one]
  have hy := hYoung ‖p‖ (m ^ (((α - 1) / α) * (β - 1))) (norm_nonneg p)
    (Real.rpow_nonneg hm _)
  rw [hmasspower] at hy
  have hv := hPotential ‖p‖ (V ^ ((α - 1) / α)) (norm_nonneg p)
    (Real.rpow_nonneg hV _)
  rw [hpotentialpower, one_mul] at hv
  have hproduct : ‖p‖ ^ (α - 1) * ‖p‖ = ‖p‖ ^ α := by
    by_cases hz : ‖p‖ = 0
    · simp [hz, Real.zero_rpow ha.ne']
    · nth_rw 2 [← Real.rpow_one ‖p‖]
      rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg p) (Ne.symm hz))]
      congr 1
      ring
  have hy' := mul_le_mul_of_nonneg_left hy hC.le
  have hv' := mul_le_mul_of_nonneg_left hv hC.le
  have hcancel : C * (1 / (2 * C * C)) = 1 / (2 * C) := by field_simp
  rw [mul_add, ← mul_assoc C (1 / (2 * C * C)), hcancel] at hy'
  have hhalf : m ^ (β - 1) / C = 2 * (m ^ (β - 1) / (2 * C)) := by field_simp
  have hstart' : H p m ≤ -m ^ (β - 1) / C + C * V + C * ‖p‖ ^ α +
      C * (‖p‖ * m ^ (((α - 1) / α) * (β - 1))) +
      C * (‖p‖ * V ^ ((α - 1) / α)) := by
    convert hstart using 1
    nlinarith [hproduct]
  have habsorb : H p m ≤ C * (K + L + 1) * ‖p‖ ^ α +
      2 * C * V - m ^ (β - 1) / (2 * C) := by
    simp only [div_eq_mul_inv] at hy' hv' hhalf hstart' ⊢
    nlinarith
  have hcoeff := mul_le_mul_of_nonneg_right hDK
    (Real.rpow_nonneg (norm_nonneg p) α)
  have hpot := mul_le_mul_of_nonneg_right hDC hV
  have hmass := div_le_div_of_nonneg_left (Real.rpow_nonneg hm (β - 1))
    (by positivity : 0 < 2 * C) hDC
  nlinarith



private theorem small_scale {α C : ℝ} (hα : 1 < α) (hC : 0 < C) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t * C ≤ 1 / (2 * C) ∧
      C * t ^ α ≤ t / (2 * C) := by
  have he : 0 < 1 / (2 * C ^ 2) := by positivity
  have hp : Tendsto (fun t : ℝ => t ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by linarith : α - 1 ≠ 0)] using
      (Real.continuous_rpow_const (by linarith : 0 ≤ α - 1)).continuousAt.tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ t < 1 ∧ t < 1 / (2 * C ^ 2) ∧ t ^ (α - 1) < 1 / (2 * C ^ 2) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds,
      hp.eventually (eventually_lt_nhds he)] with t ht ht1 htC htp
    exact ⟨ht, ht1, htC, htp⟩
  obtain ⟨t, ht0, ht1, htC, htp⟩ := ht.exists
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < 2 * C)).2
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * C ^ 2)).1 htC
    nlinarith
  · have hpow : t ^ α = t * t ^ (α - 1) := by
      calc
        t ^ α = t ^ (1 + (α - 1)) := by congr 1; ring
        _ = t ^ (1 : ℝ) * t ^ (α - 1) := Real.rpow_add ht0 _ _
        _ = t * t ^ (α - 1) := by rw [Real.rpow_one]
    rw [hpow]
    apply (le_div_iff₀ (by positivity : 0 < 2 * C)).2
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * C ^ 2)).1 htp
    nlinarith [mul_lt_mul_of_pos_left hh ht0]

/-- Coercive Legendre energy follows from convexity and the two Hamiltonian bounds. -/
theorem lagrangian_lower_bound
    {d : ℕ} {α β C : ℝ} (hα : 1 < α) (hβ : 1 < β) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
        (G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
        (V : ℝ), 0 ≤ V →
        (∀ p m, 0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p) →
        (∀ m, 0 ≤ m → ConvexOn ℝ univ (fun p => H p m)) →
        (∀ p m, 0 ≤ m → H p m ≤ C * (‖p‖ ^ α + V) - m ^ (β - 1) / C) →
        (∀ p m, 0 ≤ m → ‖p‖ ^ α / C - C * (m ^ (β - 1) + V) ≤ H p m) →
        ∀ p m, 0 ≤ m → (‖p‖ ^ α + m ^ (β - 1)) / C' - C' * V ≤
          inner ℝ (G p m) p - H p m := by
  obtain ⟨t, ht0, ht1, htC, htp⟩ := small_scale hα hC
  let K := (2 * C) / t / (1 - t)
  have htpos : 0 < 1 - t := by linarith
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro H G V hV hgrad hconv hu hl p m hm
  let f : ℝ → ℝ := fun s => H (s • p) m
  have hc : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have hh := (hconv m hm).2 (mem_univ (x • p)) (mem_univ (y • p)) ha hb hab
    simpa only [f, smul_eq_mul, smul_smul, ← add_smul] using hh
  have hd : HasDerivAt f (inner ℝ (G p m) p) 1 := by
    convert (hgrad ((1 : ℝ) • p) m hm).hasFDerivAt.comp_hasDerivAt 1
      ((hasDerivAt_id (1 : ℝ)).smul_const p) using 1 <;>
      simp [f, Function.comp_def]
  have hs := hc.slope_le_of_hasDerivAt (mem_univ t) (mem_univ 1) ht1 hd
  rw [slope_def_field] at hs
  have hs' := (div_le_iff₀ htpos).1 hs
  dsimp [f] at hs'
  simp only [one_smul] at hs'
  have hu' := hu (t • p) m hm
  have hn : ‖t • p‖ ^ α = t ^ α * ‖p‖ ^ α := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
      Real.mul_rpow ht0.le (norm_nonneg p)]
  rw [hn] at hu'
  have hl' := mul_le_mul_of_nonneg_left (hl p m hm) ht0.le
  have hP : 0 ≤ ‖p‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have hM : 0 ≤ m ^ (β - 1) := Real.rpow_nonneg hm _
  have h1 := mul_le_mul_of_nonneg_right htp hP
  have h2 := mul_le_mul_of_nonneg_right htC hM
  have hc2 : (1 : ℝ) / C = 2 / (2 * C) := by field_simp
  have he : t / (2 * C) * ‖p‖ ^ α + 1 / (2 * C) * m ^ (β - 1) -
      2 * C * V ≤ (1 - t) * (inner ℝ (G p m) p - H p m) := by
    have hv := mul_nonneg (by linarith : 0 ≤ 1 - t) (mul_nonneg hC.le hV)
    simp only [div_eq_mul_inv, mul_inv_rev] at hs' hu' hl' h1 h2 ⊢
    linear_combination hs' + hu' + hl' + h1 + h2 + hv
  have hcoef : (1 - t) / K ≤ t / (2 * C) := by
    dsimp [K]
    apply (div_le_iff₀ (by positivity : 0 < 2 * C / t / (1 - t))).2
    have hid : t / (2 * C) * (2 * C / t / (1 - t)) = 1 / (1 - t) := by
      field_simp
    rw [hid]
    apply (le_div_iff₀ htpos).2
    nlinarith only [ht0, ht1]
  have hcoefM : (1 - t) / K ≤ 1 / (2 * C) :=
    hcoef.trans ((div_le_div_iff_of_pos_right (by positivity : 0 < 2 * C)).2 ht1.le)
  have hpot : 2 * C ≤ (1 - t) * K := by
    dsimp [K]
    have hid : (1 - t) * (2 * C / t / (1 - t)) = 2 * C / t := by
      field_simp
    rw [hid]
    apply (le_div_iff₀ ht0).2
    nlinarith only [hC, ht1]
  apply (mul_le_mul_iff_right₀ htpos).1
  have hP' := mul_le_mul_of_nonneg_right hcoef hP
  have hM' := mul_le_mul_of_nonneg_right hcoefM hM
  have hV' := mul_le_mul_of_nonneg_right hpot hV
  simp only [div_eq_mul_inv, mul_inv_rev] at he hP' hM' hV' ⊢
  linear_combination he + hP' + hM' + hV'


end MFG.Systems
