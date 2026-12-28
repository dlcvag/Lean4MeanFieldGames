/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.KernelLemma

/-!
# A maximum principle for the polynomials of Lemma 4.1

For `P = α/2 (x² + y²) + βx + γy + δ` with `α ≥ 0` and `(α, β, γ) ≠ 0`, every point has points
nearby where `P` is larger: `P` is strictly convex or a nonconstant affine function. So if `P`
vanishes on the boundary of a bounded open set, it is negative inside. This is the maximum
principle the paper uses in the proof of Proposition 4.2 (lines 868–895), for `q₀` ("`Δq₀ = 2`")
and for affine functions with zero boundary values.
-/

noncomputable section

namespace CrowdCollision

open Real Set Metric

theorem kernelPoly_add (α β γ δ : ℝ) (m w : ℝ × ℝ) :
    kernelPoly α β γ δ (m + w) = kernelPoly α β γ δ m + (α * m.1 + β) * w.1 +
      (α * m.2 + γ) * w.2 + α / 2 * (w.1 ^ 2 + w.2 ^ 2) := by
  simp only [kernelPoly, Prod.fst_add, Prod.snd_add]; ring

/-- `P` has no local maximum. -/
theorem exists_lt_kernelPoly_near {α β γ δ : ℝ} (hα : 0 ≤ α) (hne : ¬(α = 0 ∧ β = 0 ∧ γ = 0))
    (m : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ ball m ε, kernelPoly α β γ δ m < kernelPoly α β γ δ p := by
  set g : ℝ × ℝ := (α * m.1 + β, α * m.2 + γ) with hg
  by_cases hg0 : g = 0
  · have h1 : α * m.1 + β = 0 := congrArg Prod.fst hg0
    have h2 : α * m.2 + γ = 0 := congrArg Prod.snd hg0
    have hαpos : 0 < α := by
      rcases hα.lt_or_eq with h | h
      · exact h
      · exfalso; apply hne; subst h; exact ⟨rfl, by linarith, by linarith⟩
    refine ⟨m + (ε / 2, 0), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def]
      simp [abs_of_pos hε]; linarith
    · rw [kernelPoly_add, h1, h2]
      have : 0 < α / 2 * ((ε / 2) ^ 2 + 0 ^ 2) := by positivity
      linarith
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    have hsq : 0 < g.1 ^ 2 + g.2 ^ 2 := by
      by_contra hc
      apply hg0
      have a := sq_nonneg g.1; have b := sq_nonneg g.2
      have h1 : g.1 ^ 2 = 0 := by linarith
      have h2 : g.2 ^ 2 = 0 := by linarith
      exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.mp h1) (pow_eq_zero_iff two_ne_zero |>.mp h2)
    set t := ε / (2 * (‖g‖ + 1)) with ht
    have htpos : 0 < t := by positivity
    refine ⟨m + t • g, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
      rw [ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    · rw [kernelPoly_add]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have e : (α * m.1 + β) * (t * g.1) + (α * m.2 + γ) * (t * g.2) = t * (g.1 ^ 2 + g.2 ^ 2) := by
        simp only [hg]; ring
      have : 0 ≤ α / 2 * ((t * g.1) ^ 2 + (t * g.2) ^ 2) := by positivity
      have : 0 < t * (g.1 ^ 2 + g.2 ^ 2) := by positivity
      linarith

/-- A bounded nonempty open set of the plane has nonempty boundary. -/
theorem frontier_nonempty {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) : (frontier Ω).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at h
  rcases h with h0 | h1
  · exact hne.ne_empty h0
  · subst h1
    exact NormedSpace.unbounded_univ ℝ (ℝ × ℝ) hb

/-- **Maximum principle.** If `P` vanishes on the boundary of a bounded open set `Ω`, with
`α ≥ 0` and `(α, β, γ) ≠ 0`, then `P < 0` in `Ω`. -/
theorem kernelPoly_neg_of_frontier {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {α β γ δ : ℝ} (hα : 0 ≤ α) (hne : ¬(α = 0 ∧ β = 0 ∧ γ = 0))
    (hP : ∀ z ∈ frontier Ω, kernelPoly α β γ δ z = 0) :
    ∀ p ∈ Ω, kernelPoly α β γ δ p < 0 := by
  intro p hp
  by_contra hge
  push_neg at hge
  set P := kernelPoly α β γ δ
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  obtain ⟨m, hmK, hmax⟩ := hK.exists_isMaxOn ⟨p, subset_closure hp⟩
    (continuous_kernelPoly α β γ δ).continuousOn
  -- a maximum point inside `Ω`
  obtain ⟨m', hm'Ω, hm'max⟩ : ∃ m' ∈ Ω, IsMaxOn P (closure Ω) m' := by
    by_cases hmΩ : m ∈ Ω
    · exact ⟨m, hmΩ, hmax⟩
    · have hfr : m ∈ frontier Ω := ⟨hmK, by rwa [hΩ.interior_eq]⟩
      have h0 : P m = 0 := hP m hfr
      have hpm : P p ≤ P m := hmax (subset_closure hp)
      refine ⟨p, hp, fun x hx => ?_⟩
      have : P x ≤ P m := hmax hx
      simp only [mem_setOf_eq]
      linarith
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ m' hm'Ω
  obtain ⟨q, hq, hlt⟩ := exists_lt_kernelPoly_near hα hne m' hε (δ := δ)
  have : P q ≤ P m' := hm'max (subset_closure (hεΩ hq))
  exact absurd hlt (not_lt.mpr this)

/-- A polynomial `α/2 (x² + y²) + βx + γy + δ` vanishing on the boundary of a bounded nonempty
open set with `α = 0` is zero. -/
theorem kernelPoly_eq_zero_of_affine {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) {β γ δ : ℝ}
    (hP : ∀ z ∈ frontier Ω, kernelPoly 0 β γ δ z = 0) : β = 0 ∧ γ = 0 ∧ δ = 0 := by
  by_cases hbg : β = 0 ∧ γ = 0
  · obtain ⟨rfl, rfl⟩ := hbg
    obtain ⟨z, hz⟩ := frontier_nonempty hΩ hb hΩne
    have := hP z hz
    simp only [kernelPoly] at this
    exact ⟨rfl, rfl, by linarith⟩
  · exfalso
    obtain ⟨p, hp⟩ := hΩne
    have h1 := kernelPoly_neg_of_frontier hΩ hb le_rfl (by tauto) hP p hp
    have hP' : ∀ z ∈ frontier Ω, kernelPoly 0 (-β) (-γ) (-δ) z = 0 := by
      intro z hz
      have := hP z hz
      simp only [kernelPoly] at this ⊢
      linarith
    have h2 := kernelPoly_neg_of_frontier hΩ hb le_rfl
      (by intro h; apply hbg; constructor <;> linarith [h.2.1, h.2.2]) hP' p hp
    simp only [kernelPoly] at h1 h2
    linarith

end CrowdCollision
