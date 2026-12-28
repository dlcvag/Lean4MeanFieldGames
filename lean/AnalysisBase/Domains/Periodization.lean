/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.PeriodicConvolution

/-!
# Periodization of a function that is compactly supported in space

For `G : ℝ × ℝᵈ → ℝ` that vanishes for `‖y‖ > R` (uniformly in the time variable) we set
`periodizeX G (t, y) = ∑ₙ G (t, y + n)`, the sum over the integer lattice. On every bounded set
only finitely many terms are nonzero, so the series is a finite sum there. We prove that it is
smooth when `G` is, that it is lattice periodic in `y`, and that its derivatives are the
periodizations of the derivatives (`periodizeX_eq_sum` is the local finite sum).

This is the primitive behind the kernels `K_{ξ,τ}(·; t, x)` of Gomes–Üçer (`main.tex` 1239),
seen as test functions on the periodic cylinder `ℝ × 𝕋ᵈ`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open scoped ContDiff

namespace AnalysisBase.Domains.Periodization

noncomputable section

variable {d : ℕ}

theorem shift_add (m n : Fin d → ℤ) : shift (m + n) = shift m + shift n := by
  ext i; simp [shift]

theorem shift_zero : shift (0 : Fin d → ℤ) = 0 := by
  ext i; simp [shift]

/-- Only finitely many lattice points lie in a given ball. -/
theorem finite_lattice_norm_le (R : ℝ) : {n : Fin d → ℤ | ‖shift n‖ ≤ R}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin d => Icc (-⌈R⌉) ⌈R⌉)
    (fun _ => Set.finite_Icc _ _)).subset fun n hn => ?_
  intro i _
  have h1 : |(n i : ℝ)| ≤ ‖shift n‖ := by
    simpa [shift] using PiLp.norm_apply_le (shift n) i
  have h2 : |(n i : ℝ)| ≤ (⌈R⌉ : ℝ) := h1.trans (hn.trans (Int.le_ceil R))
  rw [abs_le] at h2
  constructor
  · have : (-(⌈R⌉ : ℤ) : ℝ) ≤ n i := by linarith [h2.1]
    exact_mod_cast this
  · exact_mod_cast h2.2

/-- The finite set of lattice points of norm at most `R`. -/
def latticeBall (R : ℝ) : Finset (Fin d → ℤ) := (finite_lattice_norm_le (d := d) R).toFinset

theorem mem_latticeBall {R : ℝ} {n : Fin d → ℤ} : n ∈ latticeBall R ↔ ‖shift n‖ ≤ R := by
  simp [latticeBall]

/-- The periodization in the space variable, `∑ₙ G (t, y + n)`. -/
def periodizeX (G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' n : Fin d → ℤ, G (p.1, p.2 + shift n)

variable {G : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}

/-- On `{‖y‖ ≤ r}` the periodization is the finite sum over the lattice points of norm at most
`R + r`. -/
theorem periodizeX_eq_sum (hR : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → G p = 0)
    {r : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : ‖p.2‖ ≤ r) :
    periodizeX G p = ∑ n ∈ latticeBall (R + r), G (p.1, p.2 + shift n) := by
  unfold periodizeX
  refine tsum_eq_sum fun n hn => hR _ ?_
  rw [mem_latticeBall, not_le] at hn
  have : ‖shift n‖ ≤ ‖p.2 + shift n‖ + ‖p.2‖ := by
    calc ‖shift n‖ = ‖(p.2 + shift n) - p.2‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  simp only
  linarith

theorem periodizeX_periodic (t : ℝ) :
    IsPeriodic (fun y => periodizeX G (t, y)) := by
  intro k y
  unfold periodizeX
  simp only
  rw [← (Equiv.addLeft k).tsum_eq (fun m => G (t, y + shift m))]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addLeft, shift_add]
  congr 2
  exact add_assoc _ _ _

theorem contDiff_periodizeX (hG : ContDiff ℝ ∞ G)
    (hR : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → G p = 0) :
    ContDiff ℝ ∞ (periodizeX G) := by
  rw [contDiff_iff_contDiffAt]
  intro p0
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin d) | ‖p.2‖ < ‖p0.2‖ + 1} :=
    isOpen_lt (continuous_snd.norm) continuous_const
  have hev : (periodizeX G) =ᶠ[𝓝 p0] fun p =>
      ∑ n ∈ latticeBall (R + (‖p0.2‖ + 1)), G (p.1, p.2 + shift n) := by
    filter_upwards [hopen.mem_nhds (by simp)] with p hp
    exact periodizeX_eq_sum hR (le_of_lt hp)
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  refine (ContDiffAt.sum fun n _ => ?_)
  exact (hG.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))).contDiffAt

/-- The periodization of a constant-in-time smooth bump `B` is `∑ₙ B (y + n)`. -/
theorem periodizeX_apply (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    periodizeX G (t, y) = ∑' n : Fin d → ℤ, G (t, y + shift n) := rfl

theorem fderiv_eq_zero_of_far (hR : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → G p = 0)
    {q : ℝ × EuclideanSpace ℝ (Fin d)} (hq : R < ‖q.2‖) : fderiv ℝ G q = 0 := by
  have hev : G =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hq] with r hr
    exact hR r hr
  rw [hev.fderiv_eq]
  simp

/-- The derivative of the periodization is the periodization of the derivative. -/
theorem fderiv_periodizeX (hG : ContDiff ℝ ∞ G)
    (hR : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), R < ‖p.2‖ → G p = 0)
    (p v : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (periodizeX G) p v = periodizeX (fun q => fderiv ℝ G q v) p := by
  have hopen : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin d) | ‖q.2‖ < ‖p.2‖ + 1} :=
    isOpen_lt (continuous_snd.norm) continuous_const
  have hev : (periodizeX G) =ᶠ[𝓝 p] fun q =>
      ∑ n ∈ latticeBall (R + (‖p.2‖ + 1)), G (q + ((0 : ℝ), shift n)) := by
    filter_upwards [hopen.mem_nhds (by simp)] with q hq
    rw [periodizeX_eq_sum hR (le_of_lt hq)]
    exact Finset.sum_congr rfl fun n _ => by congr 1; ext <;> simp
  have hd : ∀ n : Fin d → ℤ, HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      G (q + ((0 : ℝ), shift n))) (fderiv ℝ G (p + ((0 : ℝ), shift n))) p := fun n =>
    (hasFDerivAt_comp_add_right (f := G) (x := p) ((0 : ℝ), shift n)).2
      ((hG.differentiable (by simp)) _).hasFDerivAt
  have hsum := HasFDerivAt.fun_sum (u := latticeBall (R + (‖p.2‖ + 1))) (x := p)
    (fun n _ => hd n)
  rw [hev.fderiv_eq, hsum.fderiv, sum_apply]
  have hR' : ∀ q : ℝ × EuclideanSpace ℝ (Fin d), R < ‖q.2‖ → fderiv ℝ G q v = 0 := fun q hq => by
    rw [fderiv_eq_zero_of_far hR hq]; rfl
  rw [periodizeX_eq_sum hR' (le_of_lt (lt_add_one ‖p.2‖) : ‖p.2‖ ≤ ‖p.2‖ + 1)]
  exact Finset.sum_congr rfl fun n _ => by
    congr 2; ext <;> simp

end

end AnalysisBase.Domains.Periodization
