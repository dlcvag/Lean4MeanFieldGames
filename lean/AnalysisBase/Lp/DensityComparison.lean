/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Comparison of two measures through their derivates

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Lemma 1.2 (p. 47), for locally finite Borel measures `μ`, `ν` on a finite-dimensional real normed
space (the book takes Radon measures on `ℝⁿ`).

Definition 1.20 puts, with `B(x, r)` the closed ball,
`D̄_μ ν (x) = limsup_{r → 0} ν(B(x, r)) / μ(B(x, r))` and `D̲_μ ν (x) = liminf ...` if
`μ(B(x, r)) > 0` for all `r > 0`, and both equal `+∞` if `μ(B(x, r)) = 0` for some `r > 0`.
Since `α < ∞`, we state the hypothesis of (i), `D̲_μ ν (x) ≤ α`, as: `μ(B(x, r)) > 0` for all
`r > 0` and `liminf ν(B(x, r)) / μ(B(x, r)) ≤ α`; and the hypothesis of (ii), `D̄_μ ν (x) ≥ α`, as:
either `μ(B(x, r)) = 0` for some `r > 0`, or `α ≤ limsup ν(B(x, r)) / μ(B(x, r))`. Quotients are in
`[0, ∞]` and are only used where the denominator is positive (and finite for small `r`), so Lean's
convention for division by `0` plays no role. The set `A` is arbitrary. No absolute continuity is
assumed: (i) is obtained from Mathlib's `VitaliFamily.measure_le_of_frequently_le` for the
Besicovitch Vitali family of `ν + μ` (for which `ν ≪ ν + μ`), and (ii) for the family of `μ`.
-/

namespace AnalysisBase.Lp

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Frequently along `r → 0⁺` for closed balls implies frequently along the Besicovitch Vitali
family. -/
private lemma frequently_filterAt_of_frequently (μ : Measure E) [SFinite μ]
    {x : E} {P : Set E → Prop} (h : ∃ᶠ r in 𝓝[>] (0 : ℝ), P (closedBall x r)) :
    ∃ᶠ a in (Besicovitch.vitaliFamily μ).filterAt x, P a := by
  rw [VitaliFamily.frequently_filterAt_iff]
  intro ε hε
  obtain ⟨r, hPr, hr⟩ := (h.and_eventually (Ioo_mem_nhdsGT hε)).exists
  exact ⟨closedBall x r, ⟨r, hr.1, rfl⟩, closedBall_subset_closedBall hr.2.le, hPr⟩

/-- **Comparison of measures, (i)** (Evans–Gariepy, Lemma 1.2(i), p. 47). If at every point of `A`
the lower derivate `D̲_μ ν` is at most `α` (`0 < α < ∞`), then `ν(A) ≤ α μ(A)`. The set `A` need
not be measurable. -/
theorem measure_le_mul_of_liminf_le (μ ν : Measure E) [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ν] {α : ℝ≥0∞} (h0 : 0 < α) (htop : α ≠ ∞) {A : Set E}
    (hA : A ⊆ {x | (∀ r > 0, 0 < μ (closedBall x r)) ∧
      liminf (fun r => ν (closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) ≤ α}) :
    ν A ≤ α * μ A := by
  -- first, with a slightly larger constant
  have key : ∀ c : ℝ≥0∞, α < c → c ≠ ∞ → ν A ≤ c * μ A := by
    intro c hc hctop
    have : IsLocallyFiniteMeasure (c • μ) := μ.isLocallyFiniteMeasure_smul hctop
    have hfreq : ∀ x ∈ A, ∃ᶠ a in (Besicovitch.vitaliFamily (ν + μ)).filterAt x,
        ν a ≤ (c • μ) a := by
      intro x hx
      obtain ⟨hpos, hlim⟩ := hA hx
      refine frequently_filterAt_of_frequently (ν + μ) ?_
      have h1 : ∃ᶠ r in 𝓝[>] (0 : ℝ), ν (closedBall x r) / μ (closedBall x r) < c :=
        Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) (lt_of_le_of_lt hlim hc)
      refine (h1.and_eventually (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).mono ?_
      rintro r ⟨hr, hr0⟩
      have h3 := (ENNReal.div_le_iff (hpos r hr0).ne' (measure_closedBall_lt_top).ne).1 hr.le
      simpa using h3
    have hac : ν ≪ ν + μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
    simpa using (Besicovitch.vitaliFamily (ν + μ)).measure_le_of_frequently_le (c • μ) hac A hfreq
  by_cases hμ : μ A = ∞
  · simp [hμ, h0.ne']
  -- let the constant decrease to `α`
  have hlim : Tendsto (fun t : ℝ≥0∞ => t * (α * μ A)) (𝓝[>] 1) (𝓝 (1 * (α * μ A))) :=
    (ENNReal.continuousAt_mul_const (Or.inr one_ne_zero)).mono_left nhdsWithin_le_nhds
  rw [one_mul] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ≥0∞) < ∞ by simp)] with t ht
  have := key (t * α) (by simpa using (ENNReal.mul_lt_mul_iff_left h0.ne' htop).2 ht.1)
    (ENNReal.mul_ne_top ht.2.ne htop)
  rwa [mul_assoc] at this

/-- **Comparison of measures, (ii)** (Evans–Gariepy, Lemma 1.2(ii), p. 47). If at every point of `A`
the upper derivate `D̄_μ ν` is at least `α` (`0 < α < ∞`), that is, `μ(B(x, r)) = 0` for some
`r > 0` or `α ≤ limsup ν(B(x, r)) / μ(B(x, r))`, then `α μ(A) ≤ ν(A)`. The set `A` need not be
measurable. -/
theorem mul_measure_le_of_le_limsup (μ ν : Measure E) [IsLocallyFiniteMeasure μ]
    [IsLocallyFiniteMeasure ν] {α : ℝ≥0∞} (h0 : 0 < α) (htop : α ≠ ∞) {A : Set E}
    (hA : A ⊆ {x | (∃ r > 0, μ (closedBall x r) = 0) ∨
      α ≤ limsup (fun r => ν (closedBall x r) / μ (closedBall x r)) (𝓝[>] 0)}) :
    α * μ A ≤ ν A := by
  set A₀ : Set E := {x | ∃ r > 0, μ (closedBall x r) = 0} with hA₀
  have hnull : μ A₀ = 0 := by
    refine measure_null_of_locally_null A₀ fun x hx => ?_
    obtain ⟨r, hr, hμ⟩ := hx
    refine ⟨A₀ ∩ closedBall x r, inter_mem_nhdsWithin _ (closedBall_mem_nhds x hr), ?_⟩
    exact measure_mono_null inter_subset_right hμ
  have key : ∀ c : ℝ≥0∞, c < α → c * μ A ≤ ν A := by
    intro c hc
    have hfreq : ∀ x ∈ A \ A₀, ∃ᶠ a in (Besicovitch.vitaliFamily μ).filterAt x,
        (c • μ) a ≤ ν a := by
      intro x hx
      have hx0 : ∀ r > 0, μ (closedBall x r) ≠ 0 := fun r hr h => hx.2 ⟨r, hr, h⟩
      have hlim : α ≤ limsup (fun r => ν (closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) :=
        (hA hx.1).resolve_left hx.2
      refine frequently_filterAt_of_frequently μ ?_
      have h1 : ∃ᶠ r in 𝓝[>] (0 : ℝ), c < ν (closedBall x r) / μ (closedBall x r) :=
        Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) (lt_of_lt_of_le hc hlim)
      refine (h1.and_eventually (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).mono ?_
      rintro r ⟨hr, hr0⟩
      have h3 := (ENNReal.le_div_iff_mul_le (Or.inl (hx0 r hr0))
        (Or.inl (measure_closedBall_lt_top).ne)).1 hr.le
      simpa [mul_comm] using h3
    have hac : c • μ ≪ μ := Measure.smul_absolutelyContinuous
    have := (Besicovitch.vitaliFamily μ).measure_le_of_frequently_le ν hac (A \ A₀) hfreq
    calc c * μ A = c * μ (A \ A₀) := by rw [measure_sdiff_null hnull]
      _ ≤ ν (A \ A₀) := by simpa using this
      _ ≤ ν A := measure_mono sdiff_subset
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
  rw [← mul_assoc]
  exact key _ (by simpa using (ENNReal.mul_lt_mul_iff_left h0.ne' htop).2 ha)

end AnalysisBase.Lp
