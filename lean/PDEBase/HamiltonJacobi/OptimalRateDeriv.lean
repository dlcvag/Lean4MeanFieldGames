/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Differentiability of a convex function from its two inverse branches

Pure real analysis used for Lemma 6.23 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-convextorus.tex`, lines 1228–1306). A convex continuous function `f` with
`f ≥ c0`, whose level sets above `c0` have two points `Qm c < Qp c` given by differentiable
branches, is differentiable everywhere, with derivative `(Dp (f p))⁻¹` or `(Dm (f p))⁻¹` on the
branches and `0` at the points where `f = c0`; the divergence of the branches at `c0` is what
makes the derivative vanish at the edge of the flat part.

## Main declarations

* `PDEBase.HamiltonJacobi.OneDimData`: the hypotheses.
* `PDEBase.HamiltonJacobi.OneDimData.differentiableAt`.
-/

set_option autoImplicit false

open Filter Topology Set

namespace PDEBase.HamiltonJacobi

/-- The data of a convex function `f` on `ℝ` with lower bound `c0` and two inverse branches
`Qp`, `Qm` of `f` above `c0`, with derivatives `Dp`, `Dm`, limits `Q0p`, `Q0m` at `c0`, and the
divergence of the quotients at `c0`. -/
structure OneDimData (f : ℝ → ℝ) (c0 : ℝ) (Qp Qm Dp Dm : ℝ → ℝ) (Q0p Q0m : ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ f
  cont : Continuous f
  ge : ∀ q, c0 ≤ f q
  f_Qp : ∀ c, c0 < c → f (Qp c) = c
  f_Qm : ∀ c, c0 < c → f (Qm c) = c
  Qm_lt_Qp : ∀ c, c0 < c → Qm c < Qp c
  tendsto_Qp : Filter.Tendsto Qp (nhdsWithin c0 (Set.Ioi c0)) (nhds Q0p)
  tendsto_Qm : Filter.Tendsto Qm (nhdsWithin c0 (Set.Ioi c0)) (nhds Q0m)
  cases : ∀ q, c0 < f q → q = Qp (f q) ∨ q = Qm (f q)
  div_p : ∀ M : ℝ, ∃ δ > 0, ∀ c, c0 < c → c < c0 + δ → M * (c - c0) ≤ Qp c - Q0p
  div_m : ∀ M : ℝ, ∃ δ > 0, ∀ c, c0 < c → c < c0 + δ → M * (c - c0) ≤ Q0m - Qm c
  hasDerivAt_Qp : ∀ c, c0 < c → HasDerivAt Qp (Dp c) c
  hasDerivAt_Qm : ∀ c, c0 < c → HasDerivAt Qm (Dm c) c
  Dp_pos : ∀ c, c0 < c → 0 < Dp c
  Dm_neg : ∀ c, c0 < c → Dm c < 0

namespace OneDimData

variable {f : ℝ → ℝ} {c0 : ℝ} {Qp Qm Dp Dm : ℝ → ℝ} {Q0p Q0m : ℝ}

/-- `f` is `c0` on `[a, b]` when it is `c0` at both ends. -/
lemma eq_of_mem_Icc (hd : OneDimData f c0 Qp Qm Dp Dm Q0p Q0m) {a b : ℝ} (ha : f a = c0)
    (hb : f b = c0) {z : ℝ} (hz : z ∈ Icc a b) : f z = c0 := by
  refine le_antisymm ?_ (hd.ge z)
  have hs := (hd.convex.subset (subset_univ _) (convex_Icc a b))
  have := hs.le_max_of_mem_Icc (left_mem_Icc.2 (hz.1.trans hz.2))
    (right_mem_Icc.2 (hz.1.trans hz.2)) hz
  simpa [ha, hb] using this

/-- **First derivative formula on the plus branch.** -/
theorem hasDerivAt_of_plus (hd : OneDimData f c0 Qp Qm Dp Dm Q0p Q0m) {p : ℝ}
    (hp : c0 < f p) (hQ : p = Qp (f p)) : HasDerivAt f (Dp (f p))⁻¹ p := by
  have hc := hd.hasDerivAt_Qp (f p) hp
  have hQm : ContinuousAt Qm (f p) := (hd.hasDerivAt_Qm _ hp).continuousAt
  have hlt : Qm (f p) < p := by
    have := hd.Qm_lt_Qp _ hp
    rwa [← hQ] at this
  refine HasDerivAt.of_local_left_inverse (g := f) (f := Qp) hd.cont.continuousAt hc
    (hd.Dp_pos _ hp).ne' ?_
  have h1 : ∀ᶠ y in 𝓝 p, c0 < f y := hd.cont.continuousAt.eventually (Ioi_mem_nhds hp)
  have h2 : ∀ᶠ y in 𝓝 p, Qm (f y) < (Qm (f p) + p) / 2 :=
    (hQm.comp hd.cont.continuousAt).eventually
      (Iio_mem_nhds (show Qm (f p) < (Qm (f p) + p) / 2 by linarith))
  have h3 : ∀ᶠ y in 𝓝 p, (Qm (f p) + p) / 2 < y := Ioi_mem_nhds (by linarith)
  filter_upwards [h1, h2, h3] with y a b c
  rcases hd.cases y a with h | h
  · exact h.symm
  · exfalso; rw [← h] at b; linarith

/-- **First derivative formula on the minus branch.** -/
theorem hasDerivAt_of_minus (hd : OneDimData f c0 Qp Qm Dp Dm Q0p Q0m) {p : ℝ}
    (hp : c0 < f p) (hQ : p = Qm (f p)) : HasDerivAt f (Dm (f p))⁻¹ p := by
  have hc := hd.hasDerivAt_Qm (f p) hp
  have hQp : ContinuousAt Qp (f p) := (hd.hasDerivAt_Qp _ hp).continuousAt
  have hlt : p < Qp (f p) := by
    have := hd.Qm_lt_Qp _ hp
    rwa [← hQ] at this
  refine HasDerivAt.of_local_left_inverse (g := f) (f := Qm) hd.cont.continuousAt hc
    (hd.Dm_neg _ hp).ne ?_
  have h1 : ∀ᶠ y in 𝓝 p, c0 < f y := hd.cont.continuousAt.eventually (Ioi_mem_nhds hp)
  have h2 : ∀ᶠ y in 𝓝 p, (p + Qp (f p)) / 2 < Qp (f y) :=
    (hQp.comp hd.cont.continuousAt).eventually
      (Ioi_mem_nhds (show (p + Qp (f p)) / 2 < Qp (f p) by linarith))
  have h3 : ∀ᶠ y in 𝓝 p, y < (p + Qp (f p)) / 2 := Iio_mem_nhds (by linarith)
  filter_upwards [h1, h2, h3] with y a b c
  rcases hd.cases y a with h | h
  · exfalso; rw [← h] at b; linarith
  · exact h.symm

/-- The value of `f` at the limit `Q0p` of the plus branch is `c0`. -/
lemma f_Q0p (hd : OneDimData f c0 Qp Qm Dp Dm Q0p Q0m) : f Q0p = c0 := by
  have h1 : Tendsto (fun c => f (Qp c)) (𝓝[>] c0) (𝓝 (f Q0p)) :=
    hd.cont.continuousAt.tendsto.comp hd.tendsto_Qp
  have h2 : Tendsto (fun c : ℝ => c) (𝓝[>] c0) (𝓝 c0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun c => f (Qp c)) (𝓝[>] c0) (𝓝 c0) :=
    h2.congr' (by filter_upwards [self_mem_nhdsWithin] with c hc using (hd.f_Qp c hc).symm)
  exact tendsto_nhds_unique h1 h3

/-- The value of `f` at the limit `Q0m` of the minus branch is `c0`. -/
lemma f_Q0m (hd : OneDimData f c0 Qp Qm Dp Dm Q0p Q0m) : f Q0m = c0 := by
  have h1 : Tendsto (fun c => f (Qm c)) (𝓝[>] c0) (𝓝 (f Q0m)) :=
    hd.cont.continuousAt.tendsto.comp hd.tendsto_Qm
  have h2 : Tendsto (fun c : ℝ => c) (𝓝[>] c0) (𝓝 c0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun c => f (Qm c)) (𝓝[>] c0) (𝓝 c0) :=
    h2.congr' (by filter_upwards [self_mem_nhdsWithin] with c hc using (hd.f_Qm c hc).symm)
  exact tendsto_nhds_unique h1 h3

/-- **Right derivative at a point where `f = c0`.** -/
theorem hasDerivWithinAt_Ici_zero (hd : OneDimData f c0 Qp Qm Dp Dm Q0p Q0m) {p : ℝ}
    (hp : f p = c0) : HasDerivWithinAt f 0 (Ici p) p := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope]
  have hset : Ioi p \ {p} = Ioi p := sdiff_singleton_eq_self (by simp)
  rw [hset]
  by_cases hex : ∃ q1 > p, f q1 = c0
  · obtain ⟨q1, hq1, hf1⟩ := hex
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hq1] with q hq
    have := hd.eq_of_mem_Icc hp hf1 (z := q) ⟨hq.1.le, hq.2.le⟩
    simp [slope_def_field, this, hp]
  · push Not at hex
    have hgt : ∀ q, p < q → c0 < f q := fun q hq =>
      lt_of_le_of_ne (hd.ge q) (fun h => hex q hq h.symm)
    have hm : Q0m ≤ p := by
      by_contra hlt
      push Not at hlt
      exact hgt Q0m hlt |>.ne' (hd.f_Q0m)
    have hpp : p ≤ Q0p := by
      by_contra hlt
      push Not at hlt
      obtain ⟨δ, hδ, hδ'⟩ := hd.div_p 0
      have e1 : ∀ᶠ c in 𝓝[>] c0, Qp c < p := hd.tendsto_Qp.eventually (Iio_mem_nhds hlt)
      have e2 : ∀ᶠ c in 𝓝[>] c0, c < c0 + δ := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
      obtain ⟨c, hc1, hc2, hc3⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
      have hc3' : c0 < c := hc3
      have := hδ' c hc3' hc2
      have h0 := hd.eq_of_mem_Icc hd.f_Q0p hp (z := Qp c) ⟨by linarith, hc1.le⟩
      rw [hd.f_Qp c hc3'] at h0
      linarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hd.div_p (2 / ε)
    obtain ⟨δ2, hδ2, hδ2'⟩ := hd.div_m 0
    have e2 : ∀ᶠ q in 𝓝[>] p, f q < c0 + min δ δ2 := by
      have : ∀ᶠ q in 𝓝 p, f q < c0 + min δ δ2 :=
        hd.cont.continuousAt.eventually (Iio_mem_nhds (by rw [hp]; have := lt_min hδ hδ2; linarith))
      exact nhdsWithin_le_nhds this
    filter_upwards [e2, self_mem_nhdsWithin] with q hq hqp
    have hqp' : p < q := hqp
    have hc : c0 < f q := hgt q hqp'
    have hlt1 : f q < c0 + δ := lt_of_lt_of_le hq (by simp)
    have hlt2 : f q < c0 + δ2 := lt_of_lt_of_le hq (by simp)
    rcases hd.cases q hc with h | h
    · have := hδ' (f q) hc hlt1
      rw [← h] at this
      have hqp0 : 0 < q - p := by linarith
      have key : f q - c0 ≤ ε / 2 * (q - p) := by
        have h2 : 2 / ε * (f q - c0) ≤ q - p := by linarith
        have : f q - c0 = ε / 2 * (2 / ε * (f q - c0)) := by field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [Real.dist_eq, slope_def_field, hp]
      have : 0 ≤ (f q - c0) / (q - p) := div_nonneg (by linarith [hd.ge q]) hqp0.le
      rw [sub_zero, abs_of_nonneg this, div_lt_iff₀ hqp0]
      nlinarith
    · exfalso
      have := hδ2' (f q) hc hlt2
      rw [← h] at this
      linarith

/-- The reflected data: `f (-·)` with the branches exchanged. -/
lemma reflect (hd : OneDimData f c0 Qp Qm Dp Dm Q0p Q0m) :
    OneDimData (fun q => f (-q)) c0 (fun c => -Qm c) (fun c => -Qp c) (fun c => -Dm c)
      (fun c => -Dp c) (-Q0m) (-Q0p) where
  convex := by
    have := hd.convex.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    simpa [Function.comp_def] using this
  cont := hd.cont.comp continuous_neg
  ge := fun q => hd.ge _
  f_Qp := fun c hc => by simpa using hd.f_Qm c hc
  f_Qm := fun c hc => by simpa using hd.f_Qp c hc
  Qm_lt_Qp := fun c hc => neg_lt_neg (hd.Qm_lt_Qp c hc)
  tendsto_Qp := hd.tendsto_Qm.neg
  tendsto_Qm := hd.tendsto_Qp.neg
  cases := fun q hq => by
    rcases hd.cases (-q) hq with h | h
    · right; change q = -Qp (f (-q)); linarith
    · left; change q = -Qm (f (-q)); linarith
  div_p := fun M => by
    obtain ⟨δ, hδ, h⟩ := hd.div_m M
    exact ⟨δ, hδ, fun c a b => by have := h c a b; change M * (c - c0) ≤ -Qm c - -Q0m; linarith⟩
  div_m := fun M => by
    obtain ⟨δ, hδ, h⟩ := hd.div_p M
    exact ⟨δ, hδ, fun c a b => by have := h c a b; change M * (c - c0) ≤ -Q0p - -Qp c; linarith⟩
  hasDerivAt_Qp := fun c hc => (hd.hasDerivAt_Qm c hc).neg
  hasDerivAt_Qm := fun c hc => (hd.hasDerivAt_Qp c hc).neg
  Dp_pos := fun c hc => neg_pos.2 (hd.Dm_neg c hc)
  Dm_neg := fun c hc => neg_lt_zero.2 (hd.Dp_pos c hc)

/-- **Derivative zero at a point where `f = c0`.** -/
theorem hasDerivAt_zero_of_eq (hd : OneDimData f c0 Qp Qm Dp Dm Q0p Q0m) {p : ℝ}
    (hp : f p = c0) : HasDerivAt f 0 p := by
  have hR := hd.hasDerivWithinAt_Ici_zero hp
  have hL0 := hd.reflect.hasDerivWithinAt_Ici_zero (p := -p) (by simpa using hp)
  have hneg : HasDerivWithinAt (fun x : ℝ => -x) (-1) (Iic p) p :=
    (hasDerivWithinAt_id p (Iic p)).neg
  have hL1 := HasDerivWithinAt.scomp (g₁ := fun q => f (-q)) p hL0 hneg
    (fun x hx => by simpa using hx)
  have hL : HasDerivWithinAt f 0 (Iic p) p := by
    have := hL1.congr_deriv (by simp : (-1 : ℝ) • (0 : ℝ) = 0)
    exact this.congr (fun x _ => by simp [Function.comp_def]) (by simp [Function.comp_def])
  have := hL.union hR
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
  exact this

/-- **`f` is differentiable everywhere.** -/
theorem differentiableAt (hd : OneDimData f c0 Qp Qm Dp Dm Q0p Q0m) (p : ℝ) :
    DifferentiableAt ℝ f p := by
  rcases (hd.ge p).eq_or_lt with h | h
  · exact (hd.hasDerivAt_zero_of_eq h.symm).differentiableAt
  · rcases hd.cases p h with hq | hq
    · exact (hd.hasDerivAt_of_plus h hq).differentiableAt
    · exact (hd.hasDerivAt_of_minus h hq).differentiableAt

/-- The derivative vanishes where `f = c0`. -/
theorem deriv_eq_zero_of_eq (hd : OneDimData f c0 Qp Qm Dp Dm Q0p Q0m) {p : ℝ}
    (hp : f p = c0) : deriv f p = 0 :=
  (hd.hasDerivAt_zero_of_eq hp).deriv

/-- The derivative on the plus branch. -/
theorem deriv_eq_of_plus (hd : OneDimData f c0 Qp Qm Dp Dm Q0p Q0m) {p : ℝ}
    (hp : c0 < f p) (hQ : p = Qp (f p)) : deriv f p = (Dp (f p))⁻¹ :=
  (hd.hasDerivAt_of_plus hp hQ).deriv

/-- The derivative on the minus branch. -/
theorem deriv_eq_of_minus (hd : OneDimData f c0 Qp Qm Dp Dm Q0p Q0m) {p : ℝ}
    (hp : c0 < f p) (hQ : p = Qm (f p)) : deriv f p = (Dm (f p))⁻¹ :=
  (hd.hasDerivAt_of_minus hp hQ).deriv

end OneDimData

end PDEBase.HamiltonJacobi
