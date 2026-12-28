/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.EvaluationCones

/-!
# Helper lemmas for the selection problem for the vanishing discount

Shifts of the cost in `H_φ`, the constant cost `1`, and the proof of Lemma 6.8 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-convextorus.tex`, lines 430–449),
for a general filter in place of `atTop` on `ℕ`. The statements of the targets are in
`PDEBase.HamiltonJacobi.VanishingDiscountSelection`.

## Main declarations

* `PDEBase.HamiltonJacobi.nonneg_on_evalConeZero_of_tendsto_filter`: Lemma 6.8 along a filter.
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `H_φ(y, p) ≥ ⟪p, v⟫ - φ(y, v)` for `v` in the ball. -/
lemma le_evalHamiltonian_of_mem {n : ℕ} {h : ℝ}
    {φ : E n × E n → ℝ} (hφ : IsPeriodicContinuousOnBall h φ)
    (y p : E n) {v : E n} (hv : v ∈ Metric.closedBall (0 : E n) h) :
    inner ℝ p v - φ (y, v) ≤ evalHamiltonian h φ y p := by
  have hcont : ContinuousOn (fun w : E n => inner ℝ p w - φ (y, w)) (Metric.closedBall 0 h) :=
    (continuous_const.inner continuous_id).continuousOn.sub
      (hφ.1.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw => ⟨trivial, hw⟩))
  have hbdd : BddAbove ((fun w => inner ℝ p w - φ (y, w)) '' Metric.closedBall 0 h) :=
    ((isCompact_closedBall (0 : E n) h).image_of_continuousOn hcont).bddAbove
  exact le_csSup hbdd ⟨v, hv, rfl⟩

/-- Upper bound for `H_φ` from a pointwise bound. -/
lemma evalHamiltonian_le_of_forall {n : ℕ} {h : ℝ} (hh : 0 < h)
    {φ : E n × E n → ℝ} {y p : E n} {c : ℝ}
    (hc : ∀ v ∈ Metric.closedBall (0 : E n) h, inner ℝ p v - φ (y, v) ≤ c) :
    evalHamiltonian h φ y p ≤ c := by
  refine csSup_le ⟨inner ℝ p 0 - φ (y, 0), 0, mem_closedBall_self hh.le, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hc v hv

/-- Adding `g(y)` to the cost lowers `H_φ(y, ·)` by at least `g(y)`. -/
lemma evalHamiltonian_add_fst_le {n : ℕ} {h : ℝ} (hh : 0 < h)
    {φ : E n × E n → ℝ} (hφ : IsPeriodicContinuousOnBall h φ) (g : E n → ℝ) (y p : E n) :
    evalHamiltonian h (fun q => φ q + g q.1) y p ≤ evalHamiltonian h φ y p - g y := by
  refine evalHamiltonian_le_of_forall hh fun v hv => ?_
  have := le_evalHamiltonian_of_mem hφ y p hv
  simp only
  linarith

/-- If `(φ, u) ∈ F_0` then `(φ + λ u, u) ∈ F_λ`. -/
lemma mem_evalSet_add_of_mem_evalSetZero {n : ℕ} {h : ℝ} (hh : 0 < h) (lam : ℝ)
    {φ : E n × E n → ℝ} {u : E n → ℝ} (hmem : (φ, u) ∈ evalSetZero h) :
    ((fun q => φ q + lam * u q.1), u) ∈ evalSet h lam := by
  obtain ⟨hφ, hu_cont, hu_per, hu_sub⟩ := hmem
  have hU : IsPeriodicContinuousOnBall h (fun q : E n × E n => lam * u q.1) :=
    ⟨(continuous_const.mul (hu_cont.comp continuous_fst)).continuousOn,
      fun v _ k x => by
      dsimp only
      rw [show u (x + WithLp.toLp 2 fun i => ((k i : ℤ) : ℝ)) = u x from hu_per k x]⟩
  refine ⟨(PeriodicContinuousBall n h).add_mem hφ hU, hu_cont, hu_per, ?_⟩
  intro x hx p hp
  have h1 := hu_sub x hx p hp
  simp only [zero_mul, zero_add] at h1
  have h2 := evalHamiltonian_add_fst_le hh hφ (fun y => lam * u y) x p
  simp only at h2 ⊢
  linarith

/-- The constant function `1` as an element of `PeriodicContinuousBall n h`. -/
def oneBall (n : ℕ) (h : ℝ) : PeriodicContinuousBall n h :=
  ⟨fun _ => 1, continuousOn_const, fun _ _ _ _ => rfl⟩

/-- A continuous periodic function of `y` as an element of `PeriodicContinuousBall n h`. -/
def fstBall {n : ℕ} (h : ℝ) {u : E n → ℝ} (hu : Continuous u)
    (hper : AnalysisBase.Domains.IsPeriodic u) : PeriodicContinuousBall n h :=
  ⟨fun q => u q.1, (hu.comp continuous_fst).continuousOn, fun _ _ k x => hper k x⟩

/-- **Lemma 6.8, along a filter** (Tran, `lem: measures stab`): the proof of Lemma 6.8, for a
general filter in place of `atTop` on `ℕ`. -/
theorem nonneg_on_evalConeZero_of_tendsto_filter {n : ℕ} {h : ℝ} (hh : 0 < h)
    (z : E n) {ι : Type*} {F : Filter ι} [F.NeBot] {lam : ι → ℝ}
    (hlam : Tendsto lam F (𝓝 0))
    (ℓ : ι → PeriodicContinuousBall n h →ₗ[ℝ] ℝ)
    (hℓ : ∀ j, ∀ f : PeriodicContinuousBall n h, f.1 ∈ evalCone h z (lam j) → 0 ≤ ℓ j f)
    (ℓ₀ : PeriodicContinuousBall n h →ₗ[ℝ] ℝ)
    (hconv : ∀ f : PeriodicContinuousBall n h, Tendsto (fun j => ℓ j f) F (𝓝 (ℓ₀ f))) :
    ∀ f : PeriodicContinuousBall n h, f.1 ∈ evalConeZero h → 0 ≤ ℓ₀ f := by
  intro f hf
  obtain ⟨u, hu⟩ := hf
  obtain ⟨_, hu_cont, hu_per, _⟩ := id hu
  let U : PeriodicContinuousBall n h := fstBall h hu_cont hu_per
  let one : PeriodicContinuousBall n h := oneBall n h
  have hkey : ∀ j, 0 ≤ ℓ j f + lam j * (ℓ j U - u z * ℓ j one) := by
    intro j
    have hmem : (f + lam j • (U - u z • one)).1 ∈ evalCone h z (lam j) := by
      refine ⟨_, u, mem_evalSet_add_of_mem_evalSetZero hh (lam j) hu, ?_⟩
      ext q
      simp [U, one, fstBall, oneBall]
      ring
    have := hℓ j _ hmem
    simpa [map_add, map_smul, map_sub, mul_comm] using this
  have hlim : Tendsto (fun j => ℓ j f + lam j * (ℓ j U - u z * ℓ j one)) F
      (𝓝 (ℓ₀ f + 0 * (ℓ₀ U - u z * ℓ₀ one))) :=
    (hconv f).add (hlam.mul ((hconv U).sub ((hconv one).const_mul (u z))))
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall hkey)

end PDEBase.HamiltonJacobi

end
