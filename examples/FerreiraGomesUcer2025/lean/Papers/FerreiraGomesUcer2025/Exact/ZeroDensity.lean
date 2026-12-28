/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.Spec.Exact

/-!
# The Hamiltonian at zero density

Remark `rmk:cxty` of Ferreira, Gomes and Ucer (2025): a monotone Hamiltonian is nonincreasing in
the density, so its limit as `m → 0⁺` exists in `ℝ ∪ {∞}`. This is (H2), and it says that the
values `extendedH H x p 0` in the definition of a strong solution are the limits meant.
-/

open MeasureTheory Filter Set Topology

namespace StationaryMFGExact

variable {d : ℕ}

/-- A nonincreasing function on `(0,∞)` has a limit at `0⁺` in `ℝ ∪ {∞}`. -/
theorem exists_tendsto_withTop_of_antitoneOn {f : ℝ → ℝ} (hf : AntitoneOn f (Ioi 0)) :
    ∃ L : WithTop ℝ, Tendsto (fun s : ℝ => ((f s : ℝ) : WithTop ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  by_cases hb : BddAbove (f '' Ioi 0)
  · refine ⟨((sSup (f '' Ioi 0) : ℝ) : WithTop ℝ), ?_⟩
    refine (WithTop.continuous_coe.tendsto _).comp
      (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
    · obtain ⟨_, ⟨t, ht, rfl⟩, hat⟩ := exists_lt_of_lt_csSup (nonempty_Ioi.image f) ha
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      exact hat.trans_le (hf hs.1 ht hs.2.le)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (le_csSup hb (mem_image_of_mem f hs)).trans_lt ha
  · refine ⟨⊤, tendsto_order.2 ⟨fun a ha => ?_, fun a ha => absurd ha not_top_lt⟩⟩
    lift a to ℝ using ha.ne
    rw [not_bddAbove_iff] at hb
    obtain ⟨_, ⟨t, ht, rfl⟩, hat⟩ := hb a
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact WithTop.coe_lt_coe.2 (hat.trans_le (hf hs.1 ht hs.2.le))

/-- Remark `rmk:cxty`: a monotone Hamiltonian satisfies (H2). For almost every `x` and every `p`,
the limit of `H(x,p,m)` as `m → 0⁺` exists in `ℝ ∪ {∞}`, and it is `extendedH H x p 0`. -/
theorem tendsto_extendedH (H : Point d → Point d → ℝ → ℝ)
    (DpH : Point d → Point d → ℝ → Point d) (hmon : HypothesisMonotone H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p : Point d,
      Tendsto (fun m : ℝ => ((H x p m : ℝ) : WithTop ℝ)) (𝓝[>] (0 : ℝ))
        (𝓝 (extendedH H x p 0)) := by
  filter_upwards [hmon.monotone] with x hx p
  have hanti : AntitoneOn (H x p) (Ioi 0) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h := hx p s p t hs ht
      rw [sub_self, dotProduct_zero, add_zero] at h
      nlinarith
  have h := Classical.epsilon_spec (exists_tendsto_withTop_of_antitoneOn hanti)
  simpa [extendedH] using h

end StationaryMFGExact
