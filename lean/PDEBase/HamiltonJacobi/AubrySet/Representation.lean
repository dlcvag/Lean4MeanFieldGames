/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.HamiltonJacobi.AubrySet.Comparison
import PDEBase.HamiltonJacobi.ConvexSolutions

/-!
# Representation of solutions of the cell problem from the projected Aubry set

Theorem 7.40 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-weakkam.tex`, lines 1737–1778). For `u` a continuous periodic solution of the cell
problem, `v(x) = min_{y ∈ 𝒜} (u(y) + S(x, y))` is a Lipschitz periodic solution, as an infimum of
solutions of a convex equation (Corollary 2.36 of the book), it is at least `u` because
`u(x) - u(y) ≤ S(x, y)`, and it equals `u` on `𝒜`. The comparison principle of Theorem 7.39 then
gives `v = u`. The minimum is attained because `𝒜` is closed and periodic, and `y ↦ u(y) + S(x, y)`
is continuous and periodic.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Subtracting a constant from a periodic coercive Hamiltonian keeps it periodic coercive. -/
lemma IsPeriodicCoerciveHamiltonian.sub_const {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (c : ℝ) :
    IsPeriodicCoerciveHamiltonian (fun x p => H x p - c) where
  continuous := by
    change Continuous fun q : Eu n × Eu n => H q.1 q.2 - c
    exact hH.continuous.sub continuous_const
  periodic k y p := by simp [hH.periodic k y p]
  coercive M := by
    obtain ⟨R, hR⟩ := hH.coercive (M + c)
    exact ⟨R, fun y p hp => by have := hR y p hp; change M ≤ H y p - c; linarith⟩

/-- The cell problem at `p = 0` is the static problem with Hamiltonian `H(x, q) - c`. -/
lemma isCellSolution_zero_iff {n : ℕ} {H : Eu n → Eu n → ℝ} {c : ℝ} {v : Eu n → ℝ} :
    IsCellSolution H 0 c v ↔ IsStaticViscositySolution Set.univ (fun y _ q => H y q - c) v := by
  unfold IsCellSolution
  simp only [zero_add]

/-- The coefficient `0 * r` of the static equation drops out. -/
lemma isStaticViscositySolution_zero_mul_iff {n : ℕ} {Ω : Set (Eu n)} {G : Eu n → Eu n → ℝ}
    {v : Eu n → ℝ} :
    IsStaticViscositySolution Ω (fun x r p => 0 * r + G x p) v ↔
      IsStaticViscositySolution Ω (fun x _ p => G x p) v := by
  simp only [zero_mul, zero_add]

lemma frechetSuperdiffWithin_add_const' {n : ℕ} (Ω : Set (Eu n)) (v : Eu n → ℝ) (a : ℝ)
    (x : Eu n) :
    frechetSuperdiffWithin Ω (fun z => a + v z) x = frechetSuperdiffWithin Ω v x := by
  ext p
  simp only [frechetSuperdiffWithin, Set.mem_ofPred_eq]
  constructor <;> intro hp ε hε <;> filter_upwards [hp ε hε] with h hh <;> linarith

lemma frechetSubdiffWithin_add_const' {n : ℕ} (Ω : Set (Eu n)) (v : Eu n → ℝ) (a : ℝ)
    (x : Eu n) :
    frechetSubdiffWithin Ω (fun z => a + v z) x = frechetSubdiffWithin Ω v x := by
  ext p
  simp only [frechetSubdiffWithin, Set.mem_ofPred_eq]
  constructor <;> intro hp ε hε <;> filter_upwards [hp ε hε] with h hh <;> linarith

/-- Adding a constant preserves viscosity solutions of `G(x, Du) = 0`. -/
lemma isStaticViscositySolution_add_const {n : ℕ} {Ω : Set (Eu n)} {G : Eu n → Eu n → ℝ}
    {v : Eu n → ℝ} (hv : IsStaticViscositySolution Ω (fun x _ p => G x p) v) (a : ℝ) :
    IsStaticViscositySolution Ω (fun x _ p => G x p) (fun z => a + v z) := by
  refine ⟨fun x hx p hp => ?_, fun x hx p hp => ?_⟩
  · rw [frechetSuperdiffWithin_add_const'] at hp
    exact hv.1 x hx p hp
  · rw [frechetSubdiffWithin_add_const'] at hp
    exact hv.2 x hx p hp

/-- An infimum of `L`-Lipschitz functions, bounded below, is `L`-Lipschitz. -/
lemma lipschitzWith_iInf' {n : ℕ} {ι : Type*} [Nonempty ι] {f : ι → Eu n → ℝ} {L : ℝ≥0}
    (hf : ∀ i, LipschitzWith L (f i)) (hb : ∀ x, BddBelow (Set.range fun i => f i x)) :
    LipschitzWith L (fun x => ⨅ i, f i x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  have hle : ∀ a b : Eu n, (⨅ i, f i a) - (⨅ i, f i b) ≤ (L : ℝ) * dist a b := fun a b => by
    have hinf : (⨅ i, f i a) - (L : ℝ) * dist a b ≤ ⨅ i, f i b := by
      refine le_ciInf fun i => ?_
      have hia : (⨅ i, f i a) ≤ f i a := ciInf_le (hb a) i
      have hlip : dist (f i a) (f i b) ≤ (L : ℝ) * dist a b :=
        lipschitzWith_iff_dist_le_mul.mp (hf i) a b
      rw [Real.dist_eq] at hlip
      linarith [(abs_le.mp hlip).2]
    linarith
  intro a b
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, hle a b⟩
  have hsym := hle b a
  rw [dist_comm] at hsym
  linarith

/-- **Theorem 7.40** (Tran, `chapter-weakkam.tex`, lines 1737–1778): a continuous periodic
solution `u` of the cell problem is, at each `x`, the least value of `u(y) + S(x, y)` over the
projected Aubry set. -/
theorem isLeast_aubry_representation_aux {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x)) {c : ℝ}
    {u : Eu n → ℝ}
    (hu : Continuous u ∧ IsPeriodic u ∧ IsCellSolution H 0 c u) (x : Eu n) :
    IsLeast ((fun y => u y + periodicMetricSubsolution H c x y) '' projectedAubrySet H c)
      (u x) := by
  have hc : IsCellConstant H 0 c := ⟨u, hu.1, hu.2.1, hu.2.2⟩
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  obtain ⟨L, hL⟩ := periodicLipschitzSubsolutions_lipschitzWith hH c
  have hu_sol := isCellSolution_zero_iff.1 hu.2.2
  obtain ⟨Ku, hKu⟩ := hH.exists_lipschitz_of_subsolution 0 c hu.1 (by simpa using hu.2.2.1)
  have hu_mem : u ∈ periodicLipschitzSubsolutions H c := ⟨⟨Ku, hKu⟩, hu.2.1, hu_sol.1⟩
  have : Nonempty ↥(projectedAubrySet H c) :=
    (projectedAubrySet_nonempty_aux hH hconv hc).to_subtype
  let f : ↥(projectedAubrySet H c) → Eu n → ℝ := fun y z =>
    u y + periodicMetricSubsolution H c z y
  have hf_lip : ∀ y, LipschitzWith L (f y) := by
    intro y
    have := periodicMetricSubsolution_lipschitzWith hH hne hL (y : Eu n)
    rw [lipschitzWith_iff_dist_le_mul] at this ⊢
    intro a b
    simpa [f, dist_add_left] using this a b
  have hf_sol : ∀ y, IsStaticViscositySolution Set.univ
      (fun x r p => 0 * r + (H x p - c)) (f y) := by
    intro y
    rw [isStaticViscositySolution_zero_mul_iff]
    exact isStaticViscositySolution_add_const (G := fun x p => H x p - c)
      (isCellSolution_zero_iff.1 y.2) (u y)
  have hb : ∀ z, BddBelow (Set.range fun y : ↥(projectedAubrySet H c) => f y z) := by
    intro z
    refine ⟨u z, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := le_periodicMetricSubsolution hH hu_mem z y
    change u z ≤ u y + periodicMetricSubsolution H c z y
    linarith
  have hconv' : ∀ z, ConvexOn ℝ Set.univ ((fun x p => H x p - c) z) := fun z => by
    exact (hconv z).add (convexOn_const (-c) convex_univ)
  have hinf := isStaticViscositySolution_iInf_of_convex (lam := 0) le_rfl
    (hH.sub_const c).isCoerciveStaticHamiltonian hconv'
    (fun y => ⟨L, hf_lip y⟩) hf_sol hb
  rw [isStaticViscositySolution_zero_mul_iff] at hinf
  set v : Eu n → ℝ := fun z => ⨅ y : ↥(projectedAubrySet H c), f y z with hv
  have hv_lip : LipschitzWith L v := lipschitzWith_iInf' hf_lip hb
  have hv_per : IsPeriodic v := by
    intro k z
    refine iInf_congr fun y => ?_
    have h := periodicMetricSubsolution_isPeriodic (H := H) c y k z
    exact congrArg (fun r => u (y : Eu n) + r) h
  have hv_mem : v ∈ periodicLipschitzSubsolutions H c := ⟨⟨L, hv_lip⟩, hv_per, hinf.1⟩
  have hv_le : ∀ y ∈ projectedAubrySet H c, v y ≤ u y := by
    intro y hy
    have h1 : v y ≤ f ⟨y, hy⟩ y := ciInf_le (hb y) ⟨y, hy⟩
    have h2 : f ⟨y, hy⟩ y = u y := by
      simp [f, periodicMetricSubsolution_self hne y]
    linarith
  have hvu : ∀ z, v z ≤ u z :=
    le_of_le_on_projectedAubrySet_aux hH hconv hc hv_mem ⟨⟨Ku, hKu⟩, hu.2.1, hu_sol.2⟩ hv_le
  have huv : ∀ z, u z ≤ v z := by
    intro z
    refine le_ciInf fun y => ?_
    have := le_periodicMetricSubsolution hH hu_mem z y
    change u z ≤ u y + periodicMetricSubsolution H c z y
    linarith
  refine ⟨?_, ?_⟩
  · -- the minimum is attained
    let g : Eu n → ℝ := fun y => u y + periodicMetricSubsolution H c x y
    have hg_cont : Continuous g := by
      refine hu.1.add ?_
      refine (LipschitzWith.of_dist_le_mul (K := L)
        (f := fun y => periodicMetricSubsolution H c x y) fun a b => ?_).continuous
      rw [Real.dist_eq]
      exact periodicMetricSubsolution_dist_le hH hne hL x a b
    have hg_per : ∀ (y : Eu n) (k : Fin n → ℤ), g (y - latticeVec k) = g y := by
      intro y k
      have e1 := hu.2.1 k (y - latticeVec k)
      have e2 := periodicMetricSubsolution_add_lattice (H := H) c x (y - latticeVec k) k
      rw [sub_add_cancel] at e1 e2
      change u (y - latticeVec k) + periodicMetricSubsolution H c x (y - latticeVec k) =
        u y + periodicMetricSubsolution H c x y
      rw [← e1, ← e2]
    have hcl := isClosed_projectedAubrySet hH hc
    have hK : IsCompact (projectedAubrySet H c ∩ cellCube n) :=
      (isCompact_cellCube n).inter_left hcl
    obtain ⟨y₁, hy₁⟩ := (projectedAubrySet_nonempty_aux hH hconv hc)
    obtain ⟨k₁, hk₁⟩ := exists_cellCube_shift y₁
    have hne' : (projectedAubrySet H c ∩ cellCube n).Nonempty := by
      refine ⟨y₁ - latticeVec k₁, ?_, hk₁⟩
      have := projectedAubrySet_add_lattice hy₁ (-k₁)
      rwa [latticeVec_neg, ← sub_eq_add_neg] at this
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne' hg_cont.continuousOn
    have hall : ∀ y ∈ projectedAubrySet H c, g y₀ ≤ g y := by
      intro y hy
      obtain ⟨k, hk⟩ := exists_cellCube_shift y
      have hyk : y - latticeVec k ∈ projectedAubrySet H c := by
        have := projectedAubrySet_add_lattice hy (-k)
        rwa [latticeVec_neg, ← sub_eq_add_neg] at this
      have := isMinOn_iff.1 hmin _ ⟨hyk, hk⟩
      rw [hg_per y k] at this
      exact this
    refine ⟨y₀, hy₀.1, ?_⟩
    change g y₀ = u x
    refine le_antisymm ?_ ?_
    · have h2 : g y₀ ≤ v x := le_ciInf fun y => hall y y.2
      exact h2.trans (hvu x)
    · have := le_periodicMetricSubsolution hH hu_mem x y₀
      change u x ≤ u y₀ + periodicMetricSubsolution H c x y₀
      linarith
  · rintro _ ⟨y, hy, rfl⟩
    have := le_periodicMetricSubsolution hH hu_mem x y
    linarith

end PDEBase.HamiltonJacobi

end
