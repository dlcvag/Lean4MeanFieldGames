/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.VanishingDiscountBase
import PDEBase.HamiltonJacobi.VanishingDiscountDuality
import PDEBase.HamiltonJacobi.VanishingDiscountFunctionals
import PDEBase.HamiltonJacobi.VanishingDiscountLimits

/-!
# The core of the proof of Theorems 6.9 and 6.10

For `H = H_L`, every subsequential limit `u` of `v^λ + H̄(0)/λ` is the largest element of the
family `𝓔` (Tran, `chapter-convextorus.tex`, lines 546–606): `u ∈ 𝓔`, by testing the minimizing
measures against the pairs `(L - λ v^λ, v^λ) ∈ F_0`, and `u ≥ v` for every `v ∈ 𝓔`, by testing a
limit of the measures `μⱼ` of Theorem 6.3 against the pairs `(L + λⱼ v + H̄(0), v) ∈ F_{λⱼ}`. The
measures are the positive linear functionals of `PDEBase.HamiltonJacobi.IsPositiveFunctional`, and
their weak limit is taken along an ultrafilter.

## Main declarations

* `PDEBase.HamiltonJacobi.minimizingFunctionals`, `PDEBase.HamiltonJacobi.selectionSet`
* `PDEBase.HamiltonJacobi.mem_selectionSet_of_limit`
* `PDEBase.HamiltonJacobi.le_of_mem_selectionSet`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open AnalysisBase.Domains

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The set `𝓜₀` of minimizing measures of Tran's Theorem 6.10, as linear functionals. -/
def minimizingFunctionals {n : ℕ} {H : E n → E n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (h : ℝ) (L : PeriodicContinuousBall n h) : Set (PeriodicContinuousBall n h →ₗ[ℝ] ℝ) :=
  {ℓ | (∀ f : PeriodicContinuousBall n h, f.1 ∈ evalConeZero h → 0 ≤ ℓ f) ∧
    (∀ f : PeriodicContinuousBall n h,
      (∀ y, ∀ v ∈ Metric.closedBall (0 : E n) h, f.1 (y, v) = 1) → ℓ f = 1) ∧
    ℓ L = -effectiveHamiltonian hH 0}

/-- The family `𝓔` of Tran's Theorem 6.10. -/
def selectionSet {n : ℕ} {H : E n → E n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H)
    (h : ℝ) (L : PeriodicContinuousBall n h) : Set (E n → ℝ) :=
  {v | v ∈ periodicLipschitzSubsolutions H (effectiveHamiltonian hH 0) ∧
    ∀ ℓ ∈ minimizingFunctionals hH h L, ∀ hv : IsPeriodicContinuousOnBall h
      (fun q : E n × E n => v q.1), ℓ ⟨fun q => v q.1, hv⟩ ≤ 0}

/-- The cost `φ(y, w) + g(y)` for `g` continuous and periodic is again a periodic cost. -/
lemma isPeriodicContinuousOnBall_add_fst {n : ℕ} {h : ℝ} {φ : E n × E n → ℝ}
    (hφ : IsPeriodicContinuousOnBall h φ) {g : E n → ℝ} (hg : Continuous g) (hper : IsPeriodic g) :
    IsPeriodicContinuousOnBall h (fun q => φ q + g q.1) :=
  (PeriodicContinuousBall n h).add_mem hφ (fstBall h hg hper).2

/-- `(L - λ v^λ, v^λ) ∈ F_0`: `v^λ` solves `λ v + H(y, Dv) = 0`, so `H_{L - λ v^λ}(y, Dv) ≤ 0`. -/
lemma mem_evalSetZero_discounted {n : ℕ} {H : E n → E n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {h : ℝ} (hh : 0 < h)
    (L : PeriodicContinuousBall n h) (hHL : ∀ y p, H y p = evalHamiltonian h L.1 y p)
    {lam : ℝ} (hlam : 0 < lam) :
    ((fun q => L.1 q + (-lam) * discountedCellSolution hH lam 0 q.1),
      discountedCellSolution hH lam 0) ∈ evalSetZero h := by
  have hc := continuous_discountedCellSolution hH hlam 0
  have hp := isPeriodic_discountedCellSolution hH hlam 0
  refine ⟨isPeriodicContinuousOnBall_add_fst L.2 (g := fun y => (-lam) *
    discountedCellSolution hH lam 0 y) (continuous_const.mul hc) (fun k x => by
      simp only [hp k x]), hc, hp, ?_⟩
  intro y _ q hq
  change q ∈ frechetSuperdiffWithin Set.univ (discountedCellSolution hH lam 0) y at hq
  rw [frechetSuperdiffWithin_univ] at hq
  have h1 : lam * discountedCellSolution hH lam 0 y + H y (0 + q) ≤ 0 :=
    (isStaticViscositySolution_discountedCellSolution hH hlam 0).1.le_zero trivial hq
  have h2 := evalHamiltonian_add_fst_le hh L.2 (fun y => (-lam) *
    discountedCellSolution hH lam 0 y) y q
  simp only [zero_add, hHL] at h1
  change 0 * _ + evalHamiltonian h _ y q ≤ 0
  simp only at h2 ⊢
  linarith

/-- A subsequential limit of `v^λ + H̄(0)/λ` lies in `𝓔`. -/
theorem mem_selectionSet_of_limit {n : ℕ} {H : E n → E n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {h : ℝ} (hh : 0 < h)
    (L : PeriodicContinuousBall n h) (hHL : ∀ y p, H y p = evalHamiltonian h L.1 y p)
    {ns : ℕ → ℝ} (hpos : ∀ j, 0 < ns j) {u : E n → ℝ}
    (hunif : TendstoUniformly (fun j => discountedNormalized hH (ns j)) u atTop)
    (hsub : u ∈ periodicLipschitzSubsolutions H (effectiveHamiltonian hH 0)) :
    u ∈ selectionSet hH h L := by
  refine ⟨hsub, fun ℓ hℓ hv => ?_⟩
  obtain ⟨hnn, hone, hL⟩ := hℓ
  have hpositive : IsPositiveFunctional ℓ := isPositiveFunctional_of_nonneg_on_evalConeZero hh hnn
  have hℓ1 : ℓ (oneBall n h) = 1 := hone _ (fun y v hv => rfl)
  set c := effectiveHamiltonian hH 0 with hc
  -- `ℓ (v^λ + c/λ) ≤ 0`
  have hstep : ∀ j, ℓ ⟨fun q => discountedNormalized hH (ns j) q.1,
      (fstBall h (continuous_discountedNormalized hH (hpos j))
        (isPeriodic_discountedNormalized hH (hpos j))).2⟩ ≤ 0 := by
    intro j
    set lam := ns j
    have hmem : (L.1 + (-lam) • (fun q : E n × E n => discountedCellSolution hH lam 0 q.1)) ∈
        evalConeZero h :=
      ⟨_, mem_evalSetZero_discounted hH hh L hHL (hpos j)⟩
    have := hnn (L + (-lam) • fstBall h (continuous_discountedCellSolution hH (hpos j) 0)
      (isPeriodic_discountedCellSolution hH (hpos j) 0)) (by
      convert hmem using 1
      ext q
      simp [fstBall]
      first | exact Or.inl rfl | rfl)
    rw [map_add, map_smul, hL] at this
    have e : (⟨fun q => discountedNormalized hH lam q.1,
        (fstBall h (continuous_discountedNormalized hH (hpos j))
          (isPeriodic_discountedNormalized hH (hpos j))).2⟩ : PeriodicContinuousBall n h) =
        fstBall h (continuous_discountedCellSolution hH (hpos j) 0)
          (isPeriodic_discountedCellSolution hH (hpos j) 0) + (c / lam) • oneBall n h := by
      ext q; simp [discountedNormalized, fstBall, oneBall, hc]; try rfl
    rw [e, map_add, map_smul, hℓ1]
    simp only [smul_eq_mul, mul_one] at this ⊢
    have h3 : lam * (ℓ (fstBall h (continuous_discountedCellSolution hH (hpos j) 0)
      (isPeriodic_discountedCellSolution hH (hpos j) 0))) ≤ -c := by linarith
    have h4 : ℓ (fstBall h (continuous_discountedCellSolution hH (hpos j) 0)
      (isPeriodic_discountedCellSolution hH (hpos j) 0)) ≤ -c / lam := by
      rw [le_div_iff₀ (hpos j)]; linarith
    have : -c / lam = -(c / lam) := by ring
    linarith
  -- pass to the limit
  have hv' : IsPeriodicContinuousOnBall h (fun q : E n × E n => u q.1) := hv
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  have hev := (Metric.tendstoUniformly_iff.mp hunif) ε hε
  obtain ⟨j, hj⟩ := hev.exists
  have hle := hpositive.mono (f := ⟨fun q => u q.1, hv⟩)
    (g := ⟨fun q => discountedNormalized hH (ns j) q.1,
      (fstBall h (continuous_discountedNormalized hH (hpos j))
        (isPeriodic_discountedNormalized hH (hpos j))).2⟩ + ε • oneBall n h) (by
      intro y w _
      have := hj y
      rw [Real.dist_eq, abs_lt] at this
      simp [oneBall]
      linarith [this.1, this.2])
  rw [map_add, map_smul, hℓ1] at hle
  simp only [smul_eq_mul, mul_one] at hle
  linarith [hstep j]

/-- If `v` is a Lipschitz periodic subsolution of the cell problem, then
`(L + λ v + H̄(0), v) ∈ F_λ`. -/
lemma mem_evalSet_of_subsolution {n : ℕ} {H : E n → E n → ℝ}
    {h : ℝ} (hh : 0 < h) (L : PeriodicContinuousBall n h)
    (hHL : ∀ y p, H y p = evalHamiltonian h L.1 y p) {c : ℝ} (lam : ℝ) {v : E n → ℝ}
    (hvc : Continuous v) (hvper : IsPeriodic v)
    (hvsub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - c) v) :
    ((fun q => L.1 q + (lam * v q.1 + c)), v) ∈ evalSet h lam := by
  refine ⟨isPeriodicContinuousOnBall_add_fst L.2 (g := fun y => lam * v y + c)
    (continuous_const.mul hvc |>.add continuous_const) (fun k x => by
      simp only [hvper k x]), hvc, hvper, ?_⟩
  intro y _ q hq
  have h1 : H y q - c ≤ 0 := hvsub y trivial q hq
  have h2 := evalHamiltonian_add_fst_le hh L.2 (fun y => lam * v y + c) y q
  rw [hHL] at h1
  change lam * v y + evalHamiltonian h _ y q ≤ 0
  simp only at h2 ⊢
  linarith

/-- **Every subsequential limit dominates `𝓔`**: if `v^{λⱼ} + H̄(0)/λⱼ → u` uniformly with
`λⱼ → 0⁺` and `v ∈ 𝓔`, then `v ≤ u`. -/
theorem le_of_mem_selectionSet {n : ℕ} {H : E n → E n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {h : ℝ} (hh : 0 < h)
    (L : PeriodicContinuousBall n h) (hHL : ∀ y p, H y p = evalHamiltonian h L.1 y p)
    {ns : ℕ → ℝ} (hpos : ∀ j, 0 < ns j) (hlim : Tendsto ns atTop (𝓝 0)) {u : E n → ℝ}
    (hunif : TendstoUniformly (fun j => discountedNormalized hH (ns j)) u atTop)
    {v : E n → ℝ} (hv : v ∈ selectionSet hH h L) (z : E n) : v z ≤ u z := by
  obtain ⟨⟨⟨K, hK⟩, hvper, hvsub⟩, hvℓ⟩ := hv
  set c := effectiveHamiltonian hH 0 with hc
  have hvc : Continuous v := hK.continuous
  have hvball : IsPeriodicContinuousOnBall h (fun q : E n × E n => v q.1) :=
    (fstBall h hvc hvper).2
  choose ℓ hℓnn hℓ1 hℓL using fun j =>
    exists_functional_of_discounted hH hh L hHL (hpos j) z
  have hposj : ∀ j, IsPositiveFunctional (ℓ j) := fun j =>
    isPositiveFunctional_of_nonneg_on_evalCone hh z (hℓnn j)
  have hbd : ∀ f : PeriodicContinuousBall n h, ∃ M : ℝ, ∀ j, |ℓ j f| ≤ M := by
    intro f
    obtain ⟨M, hM⟩ := exists_abs_le_of_isPeriodicContinuousOnBall f.2
    refine ⟨M, fun j => abs_le.mpr ⟨?_, ?_⟩⟩
    · have := (hposj j).le_mul_one (f := -f) (m := M) (fun y w hw => by
        have := (abs_le.mp (hM y w hw)).1
        simp only [Submodule.coe_neg, Pi.neg_apply]
        linarith)
      rw [map_neg, hℓ1 j, mul_one] at this
      linarith
    · have := (hposj j).le_mul_one (f := f) (m := M) (fun y w hw => (abs_le.mp (hM y w hw)).2)
      rwa [hℓ1 j, mul_one] at this
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_ultrafilter_limit_functional 𝒰 ℓ hbd
  have hlam𝒰 : Tendsto ns (𝒰 : Filter ℕ) (𝓝 0) := hlim.mono_left h𝒰
  have hℓ₀nn := nonneg_on_evalConeZero_of_tendsto_filter hh z (F := (𝒰 : Filter ℕ)) hlam𝒰 ℓ
    hℓnn ℓ₀ hℓ₀
  have hℓ₀pos := isPositiveFunctional_of_nonneg_on_evalConeZero hh hℓ₀nn
  have hℓ₀1 : ℓ₀ (oneBall n h) = 1 := by
    refine tendsto_nhds_unique (hℓ₀ _) ?_
    simp only [hℓ1]
    exact tendsto_const_nhds
  have hNz : Tendsto (fun j => discountedNormalized hH (ns j) z) atTop (𝓝 (u z)) :=
    hunif.tendsto_at z
  have hℓLt : Tendsto (fun j => ℓ j L) (𝒰 : Filter ℕ) (𝓝 (-c)) := by
    have e : (fun j => ℓ j L) = fun j => ns j * discountedNormalized hH (ns j) z - c := by
      funext j
      rw [hℓL j]
      have := (hpos j).ne'
      unfold discountedNormalized
      field_simp
      ring
    rw [e]
    have : Tendsto (fun j => ns j * discountedNormalized hH (ns j) z - c) atTop
        (𝓝 (0 * u z - c)) := (hlim.mul hNz).sub_const c
    rw [zero_mul, zero_sub] at this
    exact this.mono_left h𝒰
  have hmem : ℓ₀ ∈ minimizingFunctionals hH h L := by
    refine ⟨hℓ₀nn, fun f hf => ?_, tendsto_nhds_unique (hℓ₀ L) hℓLt⟩
    rw [← hℓ₀1]
    exact hℓ₀pos.congr fun y w hw => by rw [hf y w hw]; rfl
  have hV : ℓ₀ ⟨fun q => v q.1, hvball⟩ ≤ 0 := hvℓ ℓ₀ hmem hvball
  have hkey : ∀ j, 0 ≤ discountedNormalized hH (ns j) z + ℓ j ⟨fun q => v q.1, hvball⟩ - v z := by
    intro j
    have hmemj : (L + (ns j) • (⟨fun q => v q.1, hvball⟩ : PeriodicContinuousBall n h) +
        (c - (ns j) * v z) • oneBall n h).1 ∈ evalCone h z (ns j) := by
      refine ⟨_, v, mem_evalSet_of_subsolution hh L hHL (ns j) hvc hvper hvsub, ?_⟩
      ext q
      simp [oneBall]
      ring
    have := hℓnn j _ hmemj
    rw [map_add, map_add, map_smul, map_smul, hℓ1 j, hℓL j] at this
    simp only [smul_eq_mul, mul_one] at this
    have e : (ns j) * discountedNormalized hH (ns j) z =
        (ns j) * discountedCellSolution hH (ns j) 0 z + c := by
      have hl : ns j ≠ 0 := (hpos j).ne'
      unfold discountedNormalized
      rw [mul_add, mul_div_cancel₀ _ hl]
    by_contra hneg
    rw [not_le] at hneg
    have := mul_neg_of_pos_of_neg (hpos j) hneg
    nlinarith
  have hlimit : Tendsto (fun j => discountedNormalized hH (ns j) z +
      ℓ j ⟨fun q => v q.1, hvball⟩ - v z) (𝒰 : Filter ℕ)
      (𝓝 (u z + ℓ₀ ⟨fun q => v q.1, hvball⟩ - v z)) :=
    ((hNz.mono_left h𝒰).add (hℓ₀ _)).sub_const _
  have := ge_of_tendsto hlimit (Eventually.of_forall hkey)
  linarith

end PDEBase.HamiltonJacobi

end
