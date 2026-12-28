/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.ODEGlobalSolution
import PDEBase.Control.EulerLagrangeHamiltonian

/-!
# Global solutions of Hamilton's system for a periodic Tonelli Lagrangian

Helper file for `PDEBase.Control.EulerLagrangeFlow`. Hamilton's field `elField L` of a periodic
Tonelli Lagrangian is `C¹` and periodic in `x`, but not globally Lipschitz, so a solution could in
principle escape to infinity in finite time. The a priori bound that rules this out is the
argument of Tran's book (Chapter 7): the energy `H` is conserved and `H(x, p) ≥ θ ‖v‖²/2 - L(x, 0)`
bounds the momentum on each sublevel set of `H`, uniformly in `x` by periodicity.

For a level `c` the field is cut off in `p` outside the ball that contains the sublevel set
`{H ≤ c}` (`b(p) • elField L z` with `b` a smooth bump). The cut-off field is globally Lipschitz,
so TauCeti's global solution exists. The energy is conserved along its solutions as well, since the
cut-off field is a scalar multiple of `elField L`; hence a solution that starts in `{H ≤ c}` never
meets the cut-off and solves Hamilton's system on all of `ℝ`. Every solution of Hamilton's system
is a solution of the cut-off field by the same bound, which gives uniqueness.

## Main declarations

* `PDEBase.Control.exists_global_hamiltonian_flow`: the cut-off field at level `c`, its global
  solutions, and their uniqueness among the solutions of `z' = elField L z`.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace PDEBase.Control

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- A `C¹` map that is periodic in the first variable and vanishes for large second variable
has a bounded derivative. -/
lemma exists_bound_fderiv_of_periodic {G : Euc n × Euc n → Euc n × Euc n}
    (hG : ContDiff ℝ 1 G) (hper : ∀ (k : Fin n → ℤ) y v, G (y + latVec k, v) = G (y, v))
    {R : ℝ} (hzero : ∀ z : Euc n × Euc n, R < ‖z.2‖ → G z = 0) :
    ∃ M, ∀ z, ‖fderiv ℝ G z‖ ≤ M := by
  have hcont : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have hper' : ∀ (k : Fin n → ℤ) y v,
      fderiv ℝ G (y + latVec k, v) = fderiv ℝ G (y, v) := by
    intro k y v
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := G) (x := (y, v)) (latVec k, 0)
    have h2 : (fun x : Euc n × Euc n => G (x + (latVec k, 0))) = G := by
      funext x
      have e : x + (latVec k, 0) = (x.1 + latVec k, x.2) := by ext <;> simp
      rw [e]
      exact hper k x.1 x.2
    rw [h2] at h
    simpa using h.symm
  obtain ⟨M, hM⟩ := exists_bound_periodic_prod hcont hper' R
  refine ⟨max M 0, fun z => ?_⟩
  by_cases hz : ‖z.2‖ ≤ R
  · exact (hM z.1 z.2 hz).trans (le_max_left _ _)
  · have hz' : R < ‖z.2‖ := not_le.mp hz
    have hopen : IsOpen {w : Euc n × Euc n | R < ‖w.2‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
    have hev : G =ᶠ[𝓝 z] fun _ => (0 : Euc n × Euc n) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz') fun w hw => hzero w hw
    rw [hev.fderiv_eq]
    simp

/-- **Global solutions of Hamilton's system.** For every level `c` there is a globally Lipschitz
vector field `G`, equal to `elField L` where it matters, such that the global solution of
`z' = G z` through any `z₀` with `H(z₀) ≤ c` solves Hamilton's system `z' = elField L z` on all of
`ℝ`, and every solution of Hamilton's system through `z₀` on all of `ℝ` is that curve. -/
theorem exists_global_hamiltonian_flow (hL : IsPeriodicTonelli L θ) (c : ℝ) :
    ∃ (G : Euc n × Euc n → Euc n × Euc n) (K : ℝ≥0) (hG : LipschitzWith K G),
      ∀ z₀ : Euc n × Euc n, hamOfTonelli L z₀.1 z₀.2 ≤ c →
        (∀ t, HasDerivAt (AnalysisBase.ODE.Upstream.globalSolution G hG z₀)
          (elField L (AnalysisBase.ODE.Upstream.globalSolution G hG z₀ t)) t) ∧
        ∀ z : ℝ → Euc n × Euc n, (∀ t, HasDerivAt z (elField L (z t)) t) → z 0 = z₀ →
          z = AnalysisBase.ODE.Upstream.globalSolution G hG z₀ := by
  obtain ⟨P, hP0, hP⟩ := exists_bound_of_energy_le hL c
  let b : ContDiffBump (0 : Euc n) := ⟨P + 1, P + 2, by linarith, by linarith⟩
  have hb_one : ∀ p : Euc n, ‖p‖ ≤ P → b p = 1 := fun p hp =>
    b.one_of_mem_closedBall (by simpa using hp.trans (by simp [b]))
  let G : Euc n × Euc n → Euc n × Euc n := fun z => b z.2 • elField L z
  have hbs : ContDiff ℝ 1 (fun z : Euc n × Euc n => b z.2) :=
    (b.contDiff (n := 1)).comp contDiff_snd
  have hGc : ContDiff ℝ 1 G := hbs.smul (contDiff_elField hL)
  have hGper : ∀ (k : Fin n → ℤ) y v, G (y + latVec k, v) = G (y, v) := by
    intro k y v
    simp only [G]
    rw [elField_periodic hL k (y, v)]
  have hGzero : ∀ z : Euc n × Euc n, P + 2 < ‖z.2‖ → G z = 0 := by
    intro z hz
    have : b z.2 = 0 := b.zero_of_le_dist (by simpa [b] using hz.le)
    simp [G, this]
  obtain ⟨M, hM⟩ := exists_bound_fderiv_of_periodic hGc hGper hGzero
  have hGL : LipschitzWith (Real.toNNReal M) G :=
    lipschitzWith_of_nnnorm_fderiv_le (hGc.differentiable one_ne_zero) fun z => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
      exact (hM z).trans (le_max_left _ _)
  refine ⟨G, Real.toNNReal M, hGL, fun z₀ hz₀ => ?_⟩
  -- the global solution of the cut-off field stays in the sublevel set
  have hsol := AnalysisBase.ODE.Upstream.hasDerivAt_globalSolution G hGL z₀
  set z := AnalysisBase.ODE.Upstream.globalSolution G hGL z₀ with hzdef
  have henergy := energy_const_of_hasDerivAt hL (c := fun t => b (z t).2)
    (fun t => by simpa [G] using hsol t)
  have hin : ∀ t, G (z t) = elField L (z t) := by
    intro t
    have h1 : hamOfTonelli L (z t).1 (z t).2 ≤ c := by
      rw [henergy t, hzdef, AnalysisBase.ODE.Upstream.globalSolution_zero]; exact hz₀
    have := hb_one (z t).2 (hP _ _ h1)
    simp [G, this]
  refine ⟨fun t => by simpa [hin t] using hsol t, fun w hw hw0 => ?_⟩
  -- every solution of Hamilton's system solves the cut-off field
  have henergy' := energy_const_of_hasDerivAt hL (c := fun _ => (1 : ℝ))
    (z := w) (fun t => by simpa using hw t)
  have hin' : ∀ t, G (w t) = elField L (w t) := by
    intro t
    have h1 : hamOfTonelli L (w t).1 (w t).2 ≤ c := by
      rw [henergy' t, hw0]; exact hz₀
    have := hb_one (w t).2 (hP _ _ h1)
    simp [G, this]
  have := AnalysisBase.ODE.Upstream.eq_globalSolution G hGL (γ := w)
      (fun t => by simpa [hin' t] using hw t)
  rwa [hw0] at this

end PDEBase.Control

end
