/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.AshrafyanGomes2026.Compactness

/-!
# Compactness with a fixed trace

The claim `cl:fixed_trace_compactness` of the revision of 21 December 2026 of
`main_lipschitz_final.tex` (lines 954–970): on a bounded Lipschitz domain, a sequence with one
trace, bounded gradients and bounded `|TD²uₙ|(Ω)` has a subsequence converging in `W^{1,1}`. The
revision states once the step that Propositions 4.4 and 5.2 used, which the formalization had
already proved as `Coerc.compactness_W11`: the fields `D^⊥uₙ` are bounded in `BD(Ω)`, the
compact embedding gives `L¹` convergence of `Duₙ`, and Poincaré's inequality for
`uₙ - uₘ ∈ W^{1,1}_0(Ω)` gives a Cauchy sequence in `W^{1,1}(Ω)`.
-/

namespace CrowdCollision

open MeasureTheory

/-- The claim `cl:fixed_trace_compactness` of the revision of 21 December 2026 (lines 954–962):
on a bounded Lipschitz domain, functions `uₙ ∈ W^{1,1}(Ω)` with the same trace
(`uₙ - uₘ ∈ W^{1,1}_0(Ω)`), `TD²uₙ ∈ 𝓜(Ω; ℝ²)` and `‖Duₙ‖_{L¹} + |TD²uₙ|(Ω)` bounded have a
subsequence that converges strongly in `W^{1,1}(Ω)`. The bound is written as two bounds, `M` on
`|TD²uₙ|(Ω)` and `C` on `‖Duₙ‖_{L¹}` for some weak gradient, which is the same condition. -/
theorem fixedTrace_compactness {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {us : ℕ → ℝ × ℝ → ℝ} (hu : ∀ n, MemW11 Ω (us n))
    (htr : ∀ n m, MemW110 Ω (fun p => us n p - us m p)) {M : ENNReal} (hM : M < ⊤)
    (hT : ∀ n, TD2Variation Ω (us n) ≤ M) {C : ℝ}
    (hg : ∀ n, ∃ g₁ g₂, IntegrableOn g₁ Ω ∧ IntegrableOn g₂ Ω ∧ HasWeakGrad Ω (us n) g₁ g₂ ∧
      ∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u, TendstoW11 Ω (fun n => us (φ n)) u :=
  Coerc.compactness_W11 hΩ hb hL htr (fun n => (hu n).1) hM hT hg

end CrowdCollision
