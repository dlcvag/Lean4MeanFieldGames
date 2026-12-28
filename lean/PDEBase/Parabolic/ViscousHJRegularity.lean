/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJRegularityUnique
import PDEBase.Parabolic.ViscousHJRegularityHeat
import PDEBase.Parabolic.ViscousHJLocal

/-!
# Regularity for positive time of the linearized viscous equation

PLAN of the packet `TRAN-VISCOUS-HJ-REGULARITY` (stage 3, item 1 of
`TRAN-VISCOUS-HJ-GLOBAL-EXISTENCE`; H. V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Chapter 1, Step 2 of the proof of Theorem 1.25, `chapter1-HJ.tex` lines 1297–1395,
which differentiates `u_t + λ u + H(x, Du) = ε Δu` in `x` and needs `D³u`).

## What is proved (a): a reusable linear theorem

For `ε > 0`, `λ ∈ ℝ`, coefficients `b : ℝⁿ × ℝ → ℝⁿ` and `c : ℝⁿ × ℝ → ℝ`, continuous on `s > 0`,
bounded by `B₀`, `C₀`, `C¹` in `x` with `x`-derivatives continuous and bounded by `B₁`, `C₁`
(`LinCoeff`), the linear equation `w_t + λ w + b · Dw + c = ε Δw` has the mild (Duhamel) form
`w(t) = S(t) w₀ + ∫₀ᵗ S(t - s) F[w](s) ds`, `F[w] = -(λ w + b · Dw + c)`, `S(t) = e^{t ε Δ}`.

* `lin_regularity_heat` (local form).  If `w₀ ∈ C¹`, `‖w₀‖ ≤ A₀`, `‖Dw₀‖ ≤ A₁`, `τ` is small
  (`linTime`), and `w` is a bounded mild solution on `ℝⁿ × (0, τ]` with `Dw` bounded and
  continuous, then `w(·, t)` is `C²` for `t ∈ (0, τ]`, `D²w` is continuous, and
  `‖D²w(t)‖ ≤ c₁ ε^{-1/2} A₁ t^{-1/2} + K`, `c₁ = 2^{n/2}`, with `K` explicit (`linBound`).
* `lin_regularity_positive_time` (on `(0, T]`).  If `w` is a bounded mild solution on `ℝⁿ × (0, T]`
  with `Dw` bounded and continuous, *restarted at every `τ₀ ∈ (0, T)`* (the mild formula from
  `τ₀` is a hypothesis: it follows from the one from time `0` by the semigroup property,
  and for the Hamilton–Jacobi equation from the representation of `u` itself), then `w(·, t)` is
  `C²` for every `t ∈ (0, T]` and `‖D²w(t)‖ ≤ K₁ (min (t, τ*))^{-1/2} + K₂` with `τ*` and the
  constants depending only on `n, ε, λ, B₀, B₁, C₀, C₁` and the bounds of `w`, `Dw`.  The bound
  is *not* uniform as `t → 0`: it is `O(t^{-1/2})` there, and false in general without it.

## What is proved (b): the Hamilton–Jacobi instance

See `ViscousHJRegularityHJ.lean`.

## The proof, step by step

1. (`ViscousHJRegularityDuhamel.lean`) The Duhamel integral `v = ∫₀ᵗ S(t - s) h(s) ds` of a forcing
   `h`, continuous on `s > 0` with `‖h(·, s)‖ ≤ a + b s^{-1/2}`, is `C¹` in `x` with `Dv` continuous
   and `‖Dv‖ ≤ 4 c₁ (a √(t/ε) + 2 b ε^{-1/2})`; if `h(·, s)` is `C¹` with `D_x h` of the same kind,
   `v` is `C²` with `D²v` of the same size, `D v · e = ∫₀ᵗ S(t - s)(D_x h · e) ds`.  This is the
   library's `HeatDuhamelForcing` theory, with the same proofs, for a forcing whose derivative blows
   up like `s^{-1/2}`: the only new point is the dominating function `u^{-1/2}(1 - u)^{-1/2}`.
   *Delicate*: the singularity at `s = 0` meets the singularity `(t - s)^{-1/2}` of `DS`, and
   the final bound of `D²v` is *bounded*, not `t^{-1/2}`: this is why the unknown is the correction.
2. (`ViscousHJRegularityMap.lean`) With `σ = S(t) w₀` (`C²` for `t > 0`, `D²σ = O(t^{-1/2})`) the
   unknown is the jet `X = (v, Dv, D²v)` of `v = w - σ`, in the complete space of bounded continuous
   functions on `ℝⁿ × (0, τ]`; `D²v` is bounded because the singular part of the forcing's
   derivative is the explicit `b · D²σ`.  The map is `X ↦` the jets of the Duhamel integral of
   `F[σ + v]`; on the closed subset of *consistent* triples (`P = Dv`, `Q = DP`) it is a
   contraction of constant `max (τ, 4 c₁ √(τ/ε)) (|λ| + B₀ + B₁)`, which is `≤ 1/2` for
   `τ ≤ linTime`.
3. (`ViscousHJRegularityLinear.lean`) Fixed point `X`; `W = σ + v` is a mild solution, `C²` in `x`.
4. (`ViscousHJRegularityUnique.lean`) *Identification*: a bounded mild solution `w` with bounded
   `Dw` equals `W`.  The difference `z` and `Dz` are Duhamel integrals with the kernel
   `(ε (t - s))^{-1/2}`; with `|z| + ‖Dz‖ ≤ Y e^{γ s}` the Duhamel bounds give `(Y/2) e^{γ t}`,
   so iterating, `z = 0` (the weakly singular Grönwall argument, run on the exponential weight
   so that no supremum in `x` has to be measurable).  *Delicate*: uniqueness is in the class of
   bounded `w` with bounded continuous `Dw` only, no `D²w` is assumed.
5. (`ViscousHJRegularityHeat.lean`) `σ = heatSemigroupExt ε w₀` is such a free solution.
6. (this file) Restart at `τ₀ = t - min (t, τ*)/2` to cover every `t > 0`: the regularity at time
   `t` needs no information at `0`, which is why the non-uniformity as `t → 0` is harmless.

## Misprints and caveats

The book assumes `H ∈ C²` and calls the solution "smooth enough"; we take `H ∈ C³` with bounded
derivatives on `ℝⁿ × B(0, R)` (decision of 30 November 2026).  No misprint found.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

section Main

variable {n : ℕ} {ε : ℝ} (lam : ℝ) {b : Eucl n × ℝ → Eucl n} {c : Eucl n × ℝ → ℝ}
  {B0 B1 C0 C1 : ℝ}

/-- The hypotheses on the coefficients of the linearized equation. -/
structure LinCoeff (ε : ℝ) (b : Eucl n × ℝ → Eucl n) (c : Eucl n × ℝ → ℝ)
    (B0 B1 C0 C1 : ℝ) : Prop where
  eps_pos : 0 < ε
  B0_nonneg : 0 ≤ B0
  B1_nonneg : 0 ≤ B1
  C0_nonneg : 0 ≤ C0
  C1_nonneg : 0 ≤ C1
  b_cont : ContinuousOn b (univ ×ˢ Ioi 0)
  b_smooth : ∀ s, 0 < s → ContDiff ℝ 1 (fun y => b (y, s))
  b_dcont : ContinuousOn (fun p : Eucl n × ℝ => Db b p) (univ ×ˢ Ioi 0)
  b_bound : ∀ y s, 0 < s → ‖b (y, s)‖ ≤ B0
  b_dbound : ∀ y s, 0 < s → ‖Db b (y, s)‖ ≤ B1
  c_cont : ContinuousOn c (univ ×ˢ Ioi 0)
  c_smooth : ∀ s, 0 < s → ContDiff ℝ 1 (fun y => c (y, s))
  c_dcont : ContinuousOn (fun p : Eucl n × ℝ => Dc c p) (univ ×ˢ Ioi 0)
  c_bound : ∀ y s, 0 < s → ‖c (y, s)‖ ≤ C0
  c_dbound : ∀ y s, 0 < s → ‖Dc c (y, s)‖ ≤ C1

theorem LinCoeff.toLinHyp {σ : Eucl n × ℝ → ℝ} {A0 A1 A2 : ℝ}
    (hc : LinCoeff ε b c B0 B1 C0 C1) (hσ : SigmaJets σ A0 A1 A2) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1)
    (hA2 : 0 ≤ A2) : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1 where
  eps_pos := hc.eps_pos
  A0_nonneg := hA0
  A1_nonneg := hA1
  A2_nonneg := hA2
  B0_nonneg := hc.B0_nonneg
  B1_nonneg := hc.B1_nonneg
  C0_nonneg := hc.C0_nonneg
  C1_nonneg := hc.C1_nonneg
  b_cont := hc.b_cont
  b_smooth := hc.b_smooth
  b_dcont := hc.b_dcont
  b_bound := hc.b_bound
  b_dbound := hc.b_dbound
  c_cont := hc.c_cont
  c_smooth := hc.c_smooth
  c_dcont := hc.c_dcont
  c_bound := hc.c_bound
  c_dbound := hc.c_dbound
  σ_smooth := hσ.smooth
  σ_cont0 := hσ.cont0
  σ_cont1 := hσ.cont1
  σ_cont2 := hσ.cont2
  σ_bound0 := hσ.bound0
  σ_bound1 := hσ.bound1
  σ_bound2 := hσ.bound2

/-- The local time of the theorem: for `τ ≤ linTime n ε Λ` and `Λ = |λ| + B₀ + B₁` the Duhamel
map is a contraction. -/
def linTime (n : ℕ) (ε Λ : ℝ) : ℝ :=
  min (1 / (2 * (Λ + 1))) (ε / (8 * 2 ^ ((n : ℝ) / 2) * (Λ + 1)) ^ 2)

theorem linTime_pos (hε : 0 < ε) {Λ : ℝ} (hΛ : 0 ≤ Λ) : 0 < linTime n ε Λ := by
  unfold linTime
  exact lt_min (by positivity) (by positivity)

theorem linTime_small (hε : 0 < ε) {Λ τ : ℝ} (hΛ : 0 ≤ Λ) (hτ : 0 < τ)
    (hle : τ ≤ linTime n ε Λ) :
    τ * Λ ≤ 1 / 2 ∧ 4 * 2 ^ ((n : ℝ) / 2) * √(τ / ε) * Λ ≤ 1 / 2 := by
  have h1 : τ ≤ 1 / (2 * (Λ + 1)) := hle.trans (min_le_left _ _)
  have h2 : τ ≤ ε / (8 * 2 ^ ((n : ℝ) / 2) * (Λ + 1)) ^ 2 := hle.trans (min_le_right _ _)
  have hc₁ : 0 < (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  have hΛ1 : 0 < Λ + 1 := by linarith
  refine ⟨?_, ?_⟩
  · calc τ * Λ ≤ 1 / (2 * (Λ + 1)) * Λ := mul_le_mul_of_nonneg_right h1 hΛ
      _ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  · have hsq : √(τ / ε) ≤ 1 / (8 * 2 ^ ((n : ℝ) / 2) * (Λ + 1)) := by
      rw [show 1 / (8 * 2 ^ ((n : ℝ) / 2) * (Λ + 1)) =
        √((1 / (8 * 2 ^ ((n : ℝ) / 2) * (Λ + 1))) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ hε]
      calc τ ≤ ε / (8 * 2 ^ ((n : ℝ) / 2) * (Λ + 1)) ^ 2 := h2
        _ = (1 / (8 * 2 ^ ((n : ℝ) / 2) * (Λ + 1))) ^ 2 * ε := by field_simp
    calc 4 * 2 ^ ((n : ℝ) / 2) * √(τ / ε) * Λ ≤
        4 * 2 ^ ((n : ℝ) / 2) * (1 / (8 * 2 ^ ((n : ℝ) / 2) * (Λ + 1))) * Λ := by
          gcongr
      _ = Λ / (2 * (Λ + 1)) := by field_simp; ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith

theorem linBound_mono {A0 A1 A2 B0 B1 C0 C1 τ τ' : ℝ} (hε : 0 < ε) (hA0 : 0 ≤ A0)
    (hA1 : 0 ≤ A1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hA2 : 0 ≤ A2) (hτ : 0 ≤ τ) (h : τ ≤ τ') :
    linBound n ε lam A0 A1 A2 B0 B1 C0 C1 τ ≤ linBound n ε lam A0 A1 A2 B0 B1 C0 C1 τ' := by
  have c0 : 0 ≤ imgC0 lam A0 A1 B0 C0 0 := by unfold imgC0; positivity
  have c1 : 0 ≤ imgC1 lam A1 B0 B1 C1 0 := by unfold imgC1; positivity
  have hs : √(τ / ε) ≤ √(τ' / ε) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h hε.le)
  unfold linBound
  refine mul_le_mul_of_nonneg_left (max_le_max ?_ (max_le_max ?_ ?_)) (by norm_num)
  · exact mul_le_mul_of_nonneg_left h c0
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs c0) (by positivity)
  · exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hs c1) le_rfl)
      (by positivity)

theorem LinCoeff.shift (hc : LinCoeff ε b c B0 B1 C0 C1) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    LinCoeff ε (fun p => b (p.1, τ₀ + p.2)) (fun p => c (p.1, τ₀ + p.2)) B0 B1 C0 C1 := by
  have hφ : Continuous (fun p : Eucl n × ℝ => (p.1, τ₀ + p.2)) :=
    continuous_fst.prodMk (continuous_const.add continuous_snd)
  have hmaps : MapsTo (fun p : Eucl n × ℝ => (p.1, τ₀ + p.2)) (univ ×ˢ Ioi 0) (univ ×ˢ Ioi 0) :=
    fun p hp => ⟨trivial, by have : 0 < p.2 := hp.2; show 0 < τ₀ + p.2; linarith⟩
  have hpos : ∀ s : ℝ, 0 < s → 0 < τ₀ + s := fun s hs => by linarith
  exact
    { eps_pos := hc.eps_pos
      B0_nonneg := hc.B0_nonneg
      B1_nonneg := hc.B1_nonneg
      C0_nonneg := hc.C0_nonneg
      C1_nonneg := hc.C1_nonneg
      b_cont := hc.b_cont.comp hφ.continuousOn hmaps
      b_smooth := fun s hs => hc.b_smooth (τ₀ + s) (hpos s hs)
      b_dcont := hc.b_dcont.comp hφ.continuousOn hmaps
      b_bound := fun y s hs => hc.b_bound y (τ₀ + s) (hpos s hs)
      b_dbound := fun y s hs => hc.b_dbound y (τ₀ + s) (hpos s hs)
      c_cont := hc.c_cont.comp hφ.continuousOn hmaps
      c_smooth := fun s hs => hc.c_smooth (τ₀ + s) (hpos s hs)
      c_dcont := hc.c_dcont.comp hφ.continuousOn hmaps
      c_bound := fun y s hs => hc.c_bound y (τ₀ + s) (hpos s hs)
      c_dbound := fun y s hs => hc.c_dbound y (τ₀ + s) (hpos s hs) }

/-- **Regularity of the linearized equation, local form, datum `C¹`.**  For `τ ≤ linTime` every
bounded mild solution `w` on `ℝⁿ × (0, τ]` of
`w_t + λ w + b · Dw + c = ε Δw` with datum `w₀ ∈ C¹` (`‖w₀‖ ≤ A₀`, `‖Dw₀‖ ≤ A₁`), with `Dw`
bounded and continuous, is `C²` in `x`, with `D²w` continuous and
`‖D²w(x, t)‖ ≤ c₁ ε^{-1/2} A₁ t^{-1/2} + linBound`. -/
theorem lin_regularity_heat (hc : LinCoeff ε b c B0 B1 C0 C1) {w₀ : Eucl n → ℝ} {A0 A1 : ℝ}
    (hw₀ : ContDiff ℝ 1 w₀) (hb0 : ∀ y, ‖w₀ y‖ ≤ A0) (hb1 : ∀ y, ‖fderiv ℝ w₀ y‖ ≤ A1)
    {τ : ℝ} (hτ : 0 < τ) (hτs : τ ≤ linTime n ε (|lam| + B0 + B1)) {Bw G : ℝ}
    {w : Eucl n × ℝ → ℝ}
    (hw : IsLinSolution ε lam b c (heatSemigroupExt ε w₀) τ Bw G w) :
    (∀ t ∈ Ioc (0 : ℝ) τ, ContDiff ℝ 2 (fun y => w (y, t))) ∧
      ContinuousOn (fun p : Eucl n × ℝ => dx2 w p.1 p.2) (univ ×ˢ Ioc 0 τ) ∧
      ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) τ, ‖dx2 w x t‖ ≤
        2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * A1 * t ^ (-(1 / 2 : ℝ)) +
          linBound n ε lam A0 A1 (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * A1) B0 B1 C0 C1 τ := by
  have hε := hc.eps_pos
  have hA0 : 0 ≤ A0 := (norm_nonneg _).trans (hb0 0)
  have hA1 : 0 ≤ A1 := (norm_nonneg _).trans (hb1 0)
  have hA2 : 0 ≤ 2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * A1 := by
    have := Real.rpow_nonneg hε.le (-(1 / 2 : ℝ)); positivity
  have hσ := heat_sigmaJets hε hw₀ hb0 hb1
  have hH := hc.toLinHyp hσ hA0 hA1 hA2
  have hΛ : 0 ≤ |lam| + B0 + B1 := by
    have := hc.B0_nonneg; have := hc.B1_nonneg; positivity
  have hsm := linTime_small hε hΛ hτ hτs
  obtain ⟨h1, h2, h3⟩ := lin_regularity lam hH hτ hsm.1 hsm.2 hw
  refine ⟨h1, h2, fun x t ht => ?_⟩
  have e : dx2 w x t = dx2 (heatSemigroupExt ε w₀) x t +
      (dx2 w x t - dx2 (heatSemigroupExt ε w₀) x t) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hσ.bound2 x t ht.1) (h3 x t ht).2.2)

/-- The window form of the regularity: on the times `(τ₀, τ₀ + τ]` with `τ` small the bound is
`A₂ (t - τ₀)^{-1/2} + K(τ)`, the singularity being at the restart time `τ₀`. -/
theorem lin_regularity_window (hc : LinCoeff ε b c B0 B1 C0 C1) {T Bw G : ℝ}
    {w : Eucl n × ℝ → ℝ} (hcont : ContinuousOn w (univ ×ˢ Ioc 0 T))
    (hdcont : ContinuousOn (fun p : Eucl n × ℝ => dx1 w p.1 p.2) (univ ×ˢ Ioc 0 T))
    (hbd : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖w (x, t)‖ ≤ Bw)
    (hdbd : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖dx1 w x t‖ ≤ G)
    (hdiff : ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (fun y => w (y, t)))
    (hmild : ∀ τ₀ ∈ Ioo (0 : ℝ) T,
      IsMildLinear ε lam (fun p => b (p.1, τ₀ + p.2)) (fun p => c (p.1, τ₀ + p.2))
        (heatSemigroupExt ε (fun y => w (y, τ₀))) (fun p => w (p.1, τ₀ + p.2)) (T - τ₀))
    {τ₀ τ : ℝ} (hτ₀ : 0 < τ₀) (hτ : 0 < τ) (hτs : τ ≤ linTime n ε (|lam| + B0 + B1))
    (hτT : τ₀ + τ ≤ T) :
    (∀ t ∈ Ioc τ₀ (τ₀ + τ), ContDiff ℝ 2 (fun y => w (y, t))) ∧
      ContinuousOn (fun p : Eucl n × ℝ => dx2 w p.1 p.2) (univ ×ˢ Ioc τ₀ (τ₀ + τ)) ∧
      ∀ x : Eucl n, ∀ t ∈ Ioc τ₀ (τ₀ + τ), ‖dx2 w x t‖ ≤
        2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * G * (t - τ₀) ^ (-(1 / 2 : ℝ)) +
          linBound n ε lam Bw G (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * G) B0 B1 C0 C1 τ := by
  have hτ₀T : τ₀ < T := by linarith
  have hmem : ∀ s ∈ Ioc (0 : ℝ) τ, τ₀ + s ∈ Ioc (0 : ℝ) T := fun s hs =>
    ⟨by have := hs.1; linarith, by have := hs.2; linarith⟩
  have hφ : Continuous (fun p : Eucl n × ℝ => (p.1, τ₀ + p.2)) :=
    continuous_fst.prodMk (continuous_const.add continuous_snd)
  have hmaps : MapsTo (fun p : Eucl n × ℝ => (p.1, τ₀ + p.2)) (univ ×ˢ Ioc 0 τ)
      (univ ×ˢ Ioc 0 T) := fun p hp => ⟨trivial, hmem p.2 hp.2⟩
  have hτ₀mem : τ₀ ∈ Ioc (0 : ℝ) T := ⟨hτ₀, hτ₀T.le⟩
  have hsol : IsLinSolution ε lam (fun p => b (p.1, τ₀ + p.2)) (fun p => c (p.1, τ₀ + p.2))
      (heatSemigroupExt ε (fun y => w (y, τ₀))) τ Bw G (fun p => w (p.1, τ₀ + p.2)) :=
    { cont := hcont.comp hφ.continuousOn hmaps
      dcont := hdcont.comp hφ.continuousOn hmaps
      bound := fun x s hs => hbd x _ (hmem s hs)
      dbound := fun x s hs => hdbd x _ (hmem s hs)
      diff := fun s hs => (hdiff _ (hmem s hs)).differentiable (by norm_num)
      mild := fun x s hs => hmild τ₀ ⟨hτ₀, hτ₀T⟩ x s ⟨hs.1, by have := hs.2; linarith⟩ }
  have hloc := lin_regularity_heat lam (hc.shift hτ₀) (w₀ := fun y => w (y, τ₀)) (A0 := Bw)
    (A1 := G) (hdiff τ₀ hτ₀mem) (fun y => hbd y τ₀ hτ₀mem) (fun y => hdbd y τ₀ hτ₀mem) hτ hτs hsol
  have hsub : ∀ t ∈ Ioc τ₀ (τ₀ + τ), t - τ₀ ∈ Ioc (0 : ℝ) τ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcancel : ∀ t : ℝ, τ₀ + (t - τ₀) = t := fun t => by ring
  refine ⟨fun t ht => ?_, ?_, fun x t ht => ?_⟩
  · have h2 : ContDiff ℝ 2 (fun y => w (y, τ₀ + (t - τ₀))) := hloc.1 (t - τ₀) (hsub t ht)
    rw [hcancel] at h2
    exact h2
  · have hshift : Continuous (fun p : Eucl n × ℝ => (p.1, p.2 - τ₀)) :=
      continuous_fst.prodMk (continuous_snd.sub continuous_const)
    have hmaps2 : MapsTo (fun p : Eucl n × ℝ => (p.1, p.2 - τ₀)) (univ ×ˢ Ioc τ₀ (τ₀ + τ))
        (univ ×ˢ Ioc 0 τ) := fun p hp => ⟨trivial, hsub p.2 hp.2⟩
    refine (hloc.2.1.comp hshift.continuousOn hmaps2).congr (fun p hp => ?_)
    show dx2 w p.1 p.2 = fderiv ℝ (fderiv ℝ (fun y => w (y, τ₀ + (p.2 - τ₀)))) p.1
    rw [hcancel]
    rfl
  · have h3 := hloc.2.2 x (t - τ₀) (hsub t ht)
    have e : dx2 (fun p => w (p.1, τ₀ + p.2)) x (t - τ₀) = dx2 w x t := by
      show fderiv ℝ (fderiv ℝ (fun y => w (y, τ₀ + (t - τ₀)))) x =
        fderiv ℝ (fderiv ℝ (fun y => w (y, t))) x
      rw [hcancel]
    rw [e] at h3
    exact h3

/-- **Regularity of the linearized equation for positive time.**  Let `w` be bounded by `Bw`, with
`Dw` continuous and bounded by `G`, `C¹` in `x`, on `ℝⁿ × (0, T]`, and a mild solution *restarted
at every `τ₀ ∈ (0, T)`*.  Then `D²w` is continuous on `ℝⁿ × (0, T]`, `w(·, t)` is `C²` for every
`t ∈ (0, T]` and, with `τ* = linTime n ε (|λ| + B₀ + B₁)` and `δ = min (t, τ*) / 2`,
`‖D²w(x, t)‖ ≤ c₁ ε^{-1/2} G δ^{-1/2} + K(τ*)`.  In particular on `[t₁, T]` the bound is uniform,
and it is `O(t^{-1/2})` as `t → 0`. -/
theorem lin_regularity_positive_time (hc : LinCoeff ε b c B0 B1 C0 C1) {T Bw G : ℝ} (hT : 0 < T)
    {w : Eucl n × ℝ → ℝ} (hcont : ContinuousOn w (univ ×ˢ Ioc 0 T))
    (hdcont : ContinuousOn (fun p : Eucl n × ℝ => dx1 w p.1 p.2) (univ ×ˢ Ioc 0 T))
    (hbd : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖w (x, t)‖ ≤ Bw)
    (hdbd : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖dx1 w x t‖ ≤ G)
    (hdiff : ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (fun y => w (y, t)))
    (hmild : ∀ τ₀ ∈ Ioo (0 : ℝ) T,
      IsMildLinear ε lam (fun p => b (p.1, τ₀ + p.2)) (fun p => c (p.1, τ₀ + p.2))
        (heatSemigroupExt ε (fun y => w (y, τ₀))) (fun p => w (p.1, τ₀ + p.2)) (T - τ₀)) :
    ContinuousOn (fun p : Eucl n × ℝ => dx2 w p.1 p.2) (univ ×ˢ Ioc 0 T) ∧
    ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 2 (fun y => w (y, t)) ∧
      ∀ x : Eucl n, ‖dx2 w x t‖ ≤
        2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * G *
            (min t (linTime n ε (|lam| + B0 + B1)) / 2) ^ (-(1 / 2 : ℝ)) +
          linBound n ε lam Bw G (2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * G) B0 B1 C0 C1
            (linTime n ε (|lam| + B0 + B1)) := by
  have hε := hc.eps_pos
  have hΛ : 0 ≤ |lam| + B0 + B1 := by
    have := hc.B0_nonneg; have := hc.B1_nonneg; positivity
  set τs := linTime n ε (|lam| + B0 + B1) with hτs
  have hτs0 : 0 < τs := linTime_pos hε hΛ
  have hBw : 0 ≤ Bw := (norm_nonneg _).trans (hbd 0 T ⟨hT, le_rfl⟩)
  have hG : 0 ≤ G := (norm_nonneg _).trans (hdbd 0 T ⟨hT, le_rfl⟩)
  -- for each `t`, a window `(τ₀, τ₀ + τ]` containing `t`
  have hwin : ∀ t ∈ Ioc (0 : ℝ) T, ∃ δ τ₀ τ : ℝ, 0 < δ ∧ δ ≤ τs / 2 ∧ δ = min t τs / 2 ∧
      τ₀ = t - δ ∧ 0 < τ₀ ∧ τ = min τs (T - τ₀) ∧ 0 < τ ∧ δ ≤ τ ∧ τ₀ + τ ≤ T ∧
      (t < τ₀ + τ ∨ t = T) := by
    intro t ht
    have hδ0 : 0 < min t τs / 2 := by have := lt_min ht.1 hτs0; positivity
    have hδt : min t τs / 2 ≤ t / 2 := by have := min_le_left t τs; linarith
    have hδτ : min t τs / 2 ≤ τs / 2 := by have := min_le_right t τs; linarith
    refine ⟨min t τs / 2, t - min t τs / 2, min τs (T - (t - min t τs / 2)), hδ0, hδτ, rfl, rfl,
      by linarith [ht.1], rfl, ?_, ?_, ?_, ?_⟩
    · exact lt_min hτs0 (by linarith [ht.2])
    · exact le_min (by linarith) (by linarith [ht.2])
    · have := min_le_right τs (T - (t - min t τs / 2)); linarith
    · rcases lt_or_eq_of_le ht.2 with h | h
      · left
        have : min t τs / 2 < τs := by linarith
        have h1 : t < t - min t τs / 2 + τs := by linarith
        have h2 : t < t - min t τs / 2 + (T - (t - min t τs / 2)) := by linarith
        rcases le_total τs (T - (t - min t τs / 2)) with h3 | h3
        · rw [min_eq_left h3]; exact h1
        · rw [min_eq_right h3]; exact h2
      · exact Or.inr h
  refine ⟨?_, fun t ht => ?_⟩
  · intro p hp
    obtain ⟨δ, τ₀, τ, hδ0, hδτs, hδ, hτ₀def, hτ₀, hτdef, hτ0, hδτ, hτT, hcase⟩ :=
      hwin p.2 hp.2
    have hτ₀t : τ₀ < p.2 := by rw [hτ₀def]; linarith
    have hwinc := (lin_regularity_window lam hc hcont hdcont hbd hdbd hdiff hmild hτ₀ hτ0
      ((le_of_eq hτdef).trans (min_le_left _ _)) hτT).2.1
    have hpS : p ∈ (univ : Set (Eucl n)) ×ˢ Ioc τ₀ (τ₀ + τ) :=
      ⟨trivial, hτ₀t, by rw [hτ₀def]; linarith⟩
    have hcw := hwinc p hpS
    refine hcw.mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    rcases hcase with hlt | heq
    · refine ⟨univ ×ˢ Ioo τ₀ (τ₀ + τ), ?_, ?_⟩
      · exact (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hτ₀t, hlt⟩
      · exact fun q hq => ⟨trivial, hq.1.2.1, hq.1.2.2.le⟩
    · refine ⟨univ ×ˢ Ioi τ₀, (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨trivial, hτ₀t⟩, ?_⟩
      intro q hq
      refine ⟨trivial, hq.1.2, ?_⟩
      have h2 : τ₀ + τ = T := by
        have := hpS.2.2
        rw [heq] at this
        linarith
      linarith [hq.2.2.2]
  · obtain ⟨δ, τ₀, τ, hδ0, hδτs, hδ, hτ₀def, hτ₀, hτdef, hτ0, hδτ, hτT, hcase⟩ := hwin t ht
    have hwinr := lin_regularity_window lam hc hcont hdcont hbd hdbd hdiff hmild hτ₀ hτ0
      ((le_of_eq hτdef).trans (min_le_left _ _)) hτT
    have htm : t ∈ Ioc τ₀ (τ₀ + τ) := ⟨by rw [hτ₀def]; linarith, by rw [hτ₀def]; linarith⟩
    refine ⟨hwinr.1 t htm, fun x => ?_⟩
    have h3 := hwinr.2.2 x t htm
    have htδ : t - τ₀ = δ := by rw [hτ₀def]; ring
    rw [htδ] at h3
    have hA2 : 0 ≤ 2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * G := by
      have := Real.rpow_nonneg hε.le (-(1 / 2 : ℝ)); positivity
    have hm := linBound_mono lam (n := n) (ε := ε) (A0 := Bw) (A1 := G)
      (A2 := 2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * G) (B0 := B0) (B1 := B1) (C0 := C0)
      (C1 := C1) hε hBw hG hc.B0_nonneg hc.B1_nonneg hc.C0_nonneg hc.C1_nonneg hA2 hτ0.le
      ((le_of_eq hτdef).trans (min_le_left _ _))
    rw [← hδ]
    linarith

/-- **The linearized equation holds pointwise for positive time.**  Under the hypotheses of
`lin_regularity_positive_time`, `t ↦ w(x, t)` is `C¹` on `(0, T]`, and on `(0, T)`
`w_t - ε Δw = -(λ w + b · Dw + c)`.  (Restart at `t₁ ∈ (0, T)`: there `D²w` is bounded and
continuous, so the forcing is in the class of the library's Duhamel theory, whose classical
solution has `C¹` time regularity and satisfies the equation; it equals `w` by the mild formula.) -/
theorem lin_time_regularity (hc : LinCoeff ε b c B0 B1 C0 C1) {T Bw G : ℝ} (hT : 0 < T)
    {w : Eucl n × ℝ → ℝ} (hcont : ContinuousOn w (univ ×ˢ Ioc 0 T))
    (hdcont : ContinuousOn (fun p : Eucl n × ℝ => dx1 w p.1 p.2) (univ ×ˢ Ioc 0 T))
    (hbd : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖w (x, t)‖ ≤ Bw)
    (hdbd : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T, ‖dx1 w x t‖ ≤ G)
    (hdiff : ∀ t ∈ Ioc (0 : ℝ) T, ContDiff ℝ 1 (fun y => w (y, t)))
    (hmild : ∀ τ₀ ∈ Ioo (0 : ℝ) T,
      IsMildLinear ε lam (fun p => b (p.1, τ₀ + p.2)) (fun p => c (p.1, τ₀ + p.2))
        (heatSemigroupExt ε (fun y => w (y, τ₀))) (fun p => w (p.1, τ₀ + p.2)) (T - τ₀)) :
    ∀ x : Eucl n, ContDiffOn ℝ 1 (fun t => w (x, t)) (Ioc 0 T) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, deriv (fun s => w (x, s)) t -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => w (y, t))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        linForce lam b c w (fun p => dx1 w p.1 p.2) (x, t) := by
  obtain ⟨hD2c, hmain⟩ := lin_regularity_positive_time lam hc hT hcont hdcont hbd hdbd hdiff hmild
  have hε := hc.eps_pos
  have hB0 := hc.B0_nonneg
  have hB1 := hc.B1_nonneg
  have hC0 := hc.C0_nonneg
  have hC1 := hc.C1_nonneg
  have hBw : 0 ≤ Bw := (norm_nonneg _).trans (hbd 0 T ⟨hT, le_rfl⟩)
  have hG : 0 ≤ G := (norm_nonneg _).trans (hdbd 0 T ⟨hT, le_rfl⟩)
  have hsub : (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T ⊆ univ ×ˢ Ioi 0 :=
    prod_mono subset_rfl Ioc_subset_Ioi_self
  have hb_cont := hc.b_cont.mono hsub
  have hc_cont := hc.c_cont.mono hsub
  have hb_dcont := hc.b_dcont.mono hsub
  have hc_dcont := hc.c_dcont.mono hsub
  -- the forcing is continuous
  have hFc : ContinuousOn (linForce lam b c w (fun p => dx1 w p.1 p.2)) (univ ×ˢ Ioc 0 T) :=
    (((continuousOn_const.mul hcont).add (hdcont.clm_apply hb_cont)).add hc_cont).neg
  -- the derivative of the forcing
  have hFd : ∀ (y : Eucl n), ∀ t ∈ Ioc (0 : ℝ) T,
      HasFDerivAt (fun z => linForce lam b c w (fun p => dx1 w p.1 p.2) (z, t))
        (linForceGrad lam b c (fun p => dx1 w p.1 p.2) (fun p => dx2 w p.1 p.2) (y, t)) y := by
    intro y t ht
    have h2 := (hmain t ht).1
    exact hasFDerivAt_linForce (lam := lam)
      ((h2.differentiable (by norm_num) y).hasFDerivAt)
      (((h2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt)
      (((hc.b_smooth t ht.1).differentiable (by norm_num) y).hasFDerivAt)
      (((hc.c_smooth t ht.1).differentiable (by norm_num) y).hasFDerivAt)
  have hGc : ContinuousOn (linForceGrad lam b c (fun p => dx1 w p.1 p.2)
      (fun p => dx2 w p.1 p.2)) (univ ×ˢ Ioc 0 T) := by
    refine continuousOn_clm_apply.mpr fun e'' => ?_
    have hform : ∀ p : Eucl n × ℝ, linForceGrad lam b c (fun p => dx1 w p.1 p.2)
        (fun p => dx2 w p.1 p.2) p e'' = -(lam * dx1 w p.1 p.2 e'' +
          (dx1 w p.1 p.2 (Db b p e'') + dx2 w p.1 p.2 e'' (b p)) + Dc c p e'') :=
      fun p => linForceGrad_apply lam b c _ _ p e''
    simp only [hform]
    exact ContinuousOn.neg (((continuousOn_const.mul (hdcont.clm_apply continuousOn_const)).add
      ((hdcont.clm_apply (hb_dcont.clm_apply continuousOn_const)).add
        ((hD2c.clm_apply continuousOn_const).clm_apply hb_cont))).add
      (hc_dcont.clm_apply continuousOn_const))
  -- the local statement
  have key : ∀ t₁ ∈ Ioo (0 : ℝ) T, ∀ x : Eucl n,
      ContDiffOn ℝ 1 (fun t => w (x, t)) (Ioc t₁ T) ∧ ∀ t ∈ Ioo t₁ T,
        deriv (fun s => w (x, s)) t -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => w (y, t))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
          linForce lam b c w (fun p => dx1 w p.1 p.2) (x, t) := by
    intro t₁ ht₁ x
    have hT' : 0 < T - t₁ := by linarith [ht₁.2]
    have hmem : ∀ s ∈ Icc (0 : ℝ) (T - t₁), t₁ + s ∈ Ioc (0 : ℝ) T := fun s hs =>
      ⟨by have := hs.1; linarith [ht₁.1], by have := hs.2; linarith⟩
    -- a bound for `D²w` on `[t₁, T]`
    set τs := linTime n ε (|lam| + B0 + B1) with hτs
    have hΛ : 0 ≤ |lam| + B0 + B1 := by positivity
    have hτs0 : 0 < τs := linTime_pos hε hΛ
    set K₁ := 2 ^ ((n : ℝ) / 2) * ε ^ (-(1 / 2 : ℝ)) * G with hK₁
    set K₂ := linBound n ε lam Bw G K₁ B0 B1 C0 C1 τs with hK₂
    have hK₁0 : 0 ≤ K₁ := by
      have := Real.rpow_nonneg hε.le (-(1 / 2 : ℝ)); positivity
    set M₂ := K₁ * (min t₁ τs / 2) ^ (-(1 / 2 : ℝ)) + K₂ with hM₂
    have hM₂b : ∀ y : Eucl n, ∀ t ∈ Icc t₁ T, ‖dx2 w y t‖ ≤ M₂ := by
      intro y t ht
      have htI : t ∈ Ioc (0 : ℝ) T := ⟨by linarith [ht₁.1, ht.1], ht.2⟩
      refine ((hmain t htI).2 y).trans ?_
      have hpos : 0 < min t₁ τs / 2 := by have := lt_min ht₁.1 hτs0; positivity
      have hle : min t₁ τs / 2 ≤ min t τs / 2 := by
        have : min t₁ τs ≤ min t τs := min_le_min ht.1 le_rfl
        linarith
      have := Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rw [hM₂]
      exact add_le_add (mul_le_mul_of_nonneg_left this hK₁0) le_rfl
    have hφ : Continuous (fun p : Eucl n × ℝ => (p.1, t₁ + p.2)) :=
      continuous_fst.prodMk (continuous_const.add continuous_snd)
    have hmaps : MapsTo (fun p : Eucl n × ℝ => (p.1, t₁ + p.2)) (univ ×ˢ Icc 0 (T - t₁))
        (univ ×ˢ Ioc 0 T) := fun p hp => ⟨trivial, hmem p.2 hp.2⟩
    have hf : IsDuhamelForcingOn (T - t₁)
        (fun p : Eucl n × ℝ => linForce lam b c w (fun q => dx1 w q.1 q.2) (p.1, t₁ + p.2))
        (|lam| * Bw + B0 * G + C0) ((|lam| + B1) * G + B0 * M₂ + C1) := by
      refine
        { cont := hFc.comp hφ.continuousOn hmaps
          bound := fun p hp => ?_
          smooth := fun s hs => ?_
          dcont := ?_
          dbound := fun p hp => ?_ }
      · have hq := hmem p.2 hp.2
        show ‖-(lam * w (p.1, t₁ + p.2) + dx1 w p.1 (t₁ + p.2) (b (p.1, t₁ + p.2)) +
          c (p.1, t₁ + p.2))‖ ≤ _
        rw [norm_neg]
        have e1 : ‖lam * w (p.1, t₁ + p.2)‖ ≤ |lam| * Bw := by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hbd _ _ hq) (abs_nonneg _)
        have e2 : ‖dx1 w p.1 (t₁ + p.2) (b (p.1, t₁ + p.2))‖ ≤ B0 * G := by
          calc _ ≤ ‖dx1 w p.1 (t₁ + p.2)‖ * ‖b (p.1, t₁ + p.2)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ G * B0 := mul_le_mul (hdbd _ _ hq) (hc.b_bound _ _ hq.1) (norm_nonneg _) hG
            _ = _ := by ring
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add e1 e2))
          (hc.c_bound _ _ hq.1))
      · have hq := hmem s hs
        have hfd : fderiv ℝ (fun z => linForce lam b c w (fun q => dx1 w q.1 q.2) (z, t₁ + s)) =
            fun y => linForceGrad lam b c (fun q => dx1 w q.1 q.2) (fun q => dx2 w q.1 q.2)
              (y, t₁ + s) := funext fun y => (hFd y _ hq).fderiv
        show ContDiff ℝ 1 (fun z => linForce lam b c w (fun q => dx1 w q.1 q.2) (z, t₁ + s))
        rw [contDiff_one_iff_fderiv]
        refine ⟨fun y => (hFd y _ hq).differentiableAt, ?_⟩
        rw [hfd]
        exact (hGc.comp_continuous (continuous_id.prodMk continuous_const)
          (fun y => ⟨trivial, hq⟩))
      · have hGc' := hGc.comp hφ.continuousOn hmaps
        refine hGc'.congr (fun p hp => ?_)
        exact (hFd p.1 _ (hmem p.2 hp.2)).fderiv
      · have hq := hmem p.2 hp.2
        show ‖fderiv ℝ (fun z => linForce lam b c w (fun q => dx1 w q.1 q.2) (z, t₁ + p.2)) p.1‖ ≤ _
        rw [(hFd p.1 _ hq).fderiv]
        exact norm_linForceGrad_le (hc.b_bound _ _ hq.1) (hc.b_dbound _ _ hq.1)
          (hc.c_dbound _ _ hq.1) (hdbd _ _ hq) (hM₂b _ _ ⟨by linarith [hp.2.1], by linarith [hq.2]⟩)
    have hg : ContDiff ℝ 1 (fun y => w (y, t₁)) := hdiff t₁ ⟨ht₁.1, ht₁.2.le⟩
    have hcl := heatSemigroupDuhamel_classical (ε := ε) hε hT' hf hg.continuous
      (fun y => hbd y t₁ ⟨ht₁.1, ht₁.2.le⟩)
    have heq : ∀ y : Eucl n, ∀ s ∈ Ioc (0 : ℝ) (T - t₁), w (y, t₁ + s) =
        heatSemigroupDuhamel ε (fun z => w (z, t₁)) (fun p : Eucl n × ℝ =>
          linForce lam b c w (fun q => dx1 w q.1 q.2) (p.1, t₁ + p.2)) (y, s) := fun y s hs =>
      hmild t₁ ht₁ y s hs
    refine ⟨?_, fun t ht => ?_⟩
    · have h1 := (hcl.1.t_smooth x).comp (f := fun t : ℝ => t - t₁)
        (contDiff_id.sub contDiff_const).contDiffOn
        (fun t ht => ⟨by have := ht.1; linarith, by have := ht.2; linarith⟩ :
          MapsTo (fun t : ℝ => t - t₁) (Ioc t₁ T) (Ioc 0 (T - t₁)))
      refine h1.congr (fun t ht => ?_)
      have := heq x (t - t₁) ⟨by have := ht.1; linarith, by have := ht.2; linarith⟩
      rw [add_sub_cancel] at this
      exact this
    · have hs : t - t₁ ∈ Ioo (0 : ℝ) (T - t₁) :=
        ⟨by have := ht.1; linarith, by have := ht.2; linarith⟩
      have hcl2 := hcl.2 (x, t - t₁) ⟨trivial, hs⟩
      have hev : (fun s' => w (x, t₁ + s')) =ᶠ[𝓝 (t - t₁)]
          fun s' => heatSemigroupDuhamel ε (fun z => w (z, t₁)) (fun p : Eucl n × ℝ =>
            linForce lam b c w (fun q => dx1 w q.1 q.2) (p.1, t₁ + p.2)) (x, s') := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
        exact heq x s' ⟨hs'.1, hs'.2.le⟩
      have hder : deriv (fun s' => heatSemigroupDuhamel ε (fun z => w (z, t₁))
          (fun p : Eucl n × ℝ => linForce lam b c w (fun q => dx1 w q.1 q.2)
            (p.1, t₁ + p.2)) (x, s')) (t - t₁) = deriv (fun s => w (x, s)) t := by
        rw [← hev.deriv_eq]
        have := deriv_comp_const_add (f := fun s => w (x, s)) t₁ (t - t₁)
        rw [add_sub_cancel] at this
        exact this
      have hslice : (fun y => heatSemigroupDuhamel ε (fun z => w (z, t₁))
          (fun p : Eucl n × ℝ => linForce lam b c w (fun q => dx1 w q.1 q.2) (p.1, t₁ + p.2))
          (y, t - t₁)) = fun y => w (y, t) := by
        funext y
        have := heq y (t - t₁) ⟨hs.1, hs.2.le⟩
        rw [add_sub_cancel] at this
        exact this.symm
      rw [hslice, hder] at hcl2
      dsimp only at hcl2
      rw [add_sub_cancel] at hcl2
      exact hcl2
  refine fun x => ⟨?_, fun t ht => (key (t / 2) ⟨by have := ht.1; positivity,
    by have := ht.2; have := ht.1; linarith⟩ x).2 t ⟨by have := ht.1; linarith, ht.2⟩⟩
  refine contDiffOn_of_locally_contDiffOn (fun t ht => ?_)
  refine ⟨Ioi (t / 2), isOpen_Ioi, by have := ht.1; show t / 2 < t; linarith, ?_⟩
  have := (key (t / 2) ⟨by have := ht.1; positivity, by have := ht.2; have := ht.1; linarith⟩ x).1
  refine this.mono (fun t' ht' => ⟨ht'.2, ht'.1.2⟩)

end Main

end PDEBase.Parabolic

end
