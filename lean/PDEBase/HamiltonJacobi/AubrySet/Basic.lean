/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.HamiltonJacobi.CellProblem
import PDEBase.HamiltonJacobi.CellProblemExistence
import PDEBase.HamiltonJacobi.EffectiveHamiltonianFormulas
import PDEBase.HamiltonJacobi.MetricSubsolutions
import PDEBase.HamiltonJacobi.StaticSupremum

/-!
# The periodic metric `S(x, y)`: first properties

Chapter 7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, the subsection
"The PDE viewpoint" (`chapter-weakkam.tex`, lines 1463–1516). For `H` periodic and coercive and
`c` a constant of the cell problem at `0` (`IsCellConstant H 0 c`), the supremum
`S(x, y) = sup {v(x) - v(y)}` over the Lipschitz periodic subsolutions is finite, `S(y, y) = 0`,
`x ↦ S(x, y)` is periodic, Lipschitz and a global viscosity subsolution, and `S` satisfies the
triangle inequality. These are the parts of Theorem 7.31 that need no Perron argument.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A periodic coercive Hamiltonian has a uniform bound on the momenta in each sublevel set:
`H(x, p) ≤ c` implies `‖p‖ ≤ L` (Tran, `chapter-periodic.tex`, line 332). -/
theorem IsPeriodicCoerciveHamiltonian.exists_norm_le_of_le {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) (c : ℝ) :
    ∃ L : ℝ≥0, ∀ x p, H x p ≤ c → ‖p‖ ≤ (L : ℝ) := by
  obtain ⟨R, hR⟩ := hH.coercive (c + 1)
  refine ⟨R.toNNReal, fun x p hp => ?_⟩
  by_contra hnot
  have h1 : R ≤ ‖p‖ := by
    have := Real.le_coe_toNNReal R
    linarith [not_le.mp hnot]
  have := hR x p h1
  linarith

/-- A periodic coercive Hamiltonian is a coercive static Hamiltonian. -/
theorem IsPeriodicCoerciveHamiltonian.isCoerciveStaticHamiltonian {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) :
    IsCoerciveStaticHamiltonian H where
  bdd_ball R _ := by
    obtain ⟨B, hB⟩ := bounded_of_periodic_fst hH R
    rw [isBounded_iff_forall_norm_le]
    refine ⟨B, ?_⟩
    rintro _ ⟨⟨y, q⟩, ⟨-, hq⟩, rfl⟩
    rw [mem_ball_zero_iff] at hq
    exact hB y q hq.le
  uc_ball R _ := hH.uniformContinuousOn_ball R
  coercive := by
    rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨R, hR⟩ := hH.coercive b
    have hb : Bornology.IsBounded {q : Eu n | R ≤ ‖q‖}ᶜ :=
      (Metric.isBounded_closedBall (x := (0 : Eu n)) (r := R)).subset fun q hq => by
        simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hq
        rw [mem_closedBall_zero_iff]
        exact hq.le
    filter_upwards [Bornology.isBounded_compl_iff.mp hb] with q hq
    exact le_ciInf fun y => hR y q hq

lemma frechetSuperdiffWithin_sub_const' {n : ℕ} (Ω : Set (Eu n)) (v : Eu n → ℝ) (c : ℝ)
    (x : Eu n) :
    frechetSuperdiffWithin Ω (fun z => v z - c) x = frechetSuperdiffWithin Ω v x := by
  ext p
  simp only [frechetSuperdiffWithin, Set.mem_ofPred_eq]
  constructor <;> intro hp ε hε <;> filter_upwards [hp ε hε] with h hh <;> linarith

/-- Subtracting a constant preserves viscosity subsolutions. -/
lemma isStaticViscositySubsolution_sub_const' {n : ℕ}
    {Ω : Set (Eu n)} {H : Eu n → Eu n → ℝ} {μ c : ℝ} {v : Eu n → ℝ}
    (hv : IsStaticViscositySubsolution Ω (fun x _ p => H x p - μ) v) :
    IsStaticViscositySubsolution Ω (fun x _ p => H x p - μ) (fun x => v x - c) := by
  intro x hx p hp
  rw [frechetSuperdiffWithin_sub_const'] at hp
  exact hv x hx p hp

/-- The cell solution at level `c` is a Lipschitz periodic subsolution. -/
theorem periodicLipschitzSubsolutions_nonempty {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) {c : ℝ}
    (hc : IsCellConstant H 0 c) : (periodicLipschitzSubsolutions H c).Nonempty := by
  obtain ⟨v, hvc, hvp, hvs⟩ := hc
  have hsub : IsStaticViscositySubsolution Set.univ (fun y _ q => H y q - c) v := by
    intro x hx p hp
    have := hvs.1 x hx p hp
    simpa using this
  obtain ⟨L, hL⟩ := hH.exists_lipschitz_of_subsolution 0 c hvc
    (by simpa using hvs.1)
  exact ⟨v, ⟨L, hL⟩, hvp, hsub⟩

/-- Every member of `periodicLipschitzSubsolutions H c` is `L`-Lipschitz for one constant `L`. -/
theorem periodicLipschitzSubsolutions_lipschitzWith {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) (c : ℝ) :
    ∃ L : ℝ≥0, ∀ v ∈ periodicLipschitzSubsolutions H c, LipschitzWith L v := by
  obtain ⟨L, hL⟩ := hH.exists_norm_le_of_le c
  exact ⟨L, fun v hv => lipschitzWith_of_isStaticViscositySubsolution_sub hL
    hv.1.choose_spec.continuous hv.2.2⟩

/-- The differences `v x - v y` over the periodic Lipschitz subsolutions are bounded above. -/
theorem periodicMetricSubsolution_bddAbove {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) (c : ℝ) (x y : Eu n) :
    BddAbove ((fun v : Eu n → ℝ => v x - v y) '' periodicLipschitzSubsolutions H c) := by
  obtain ⟨L, hL⟩ := periodicLipschitzSubsolutions_lipschitzWith hH c
  refine ⟨(L : ℝ) * dist x y, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hd := lipschitzWith_iff_dist_le_mul.mp (hL v hv) x y
  rw [Real.dist_eq] at hd
  exact (abs_le.mp hd).2

/-- `v x - v y ≤ S(x, y)` for every Lipschitz periodic subsolution `v`. -/
theorem le_periodicMetricSubsolution {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) {c : ℝ} {v : Eu n → ℝ}
    (hv : v ∈ periodicLipschitzSubsolutions H c) (x y : Eu n) :
    v x - v y ≤ periodicMetricSubsolution H c x y :=
  le_csSup (periodicMetricSubsolution_bddAbove hH c x y) ⟨v, hv, rfl⟩

/-- `S(y, y) = 0`. -/
theorem periodicMetricSubsolution_self {n : ℕ}
    {H : Eu n → Eu n → ℝ} {c : ℝ} (hne : (periodicLipschitzSubsolutions H c).Nonempty)
    (y : Eu n) : periodicMetricSubsolution H c y y = 0 := by
  obtain ⟨v₀, hv₀⟩ := hne
  dsimp only [periodicMetricSubsolution]
  have hset : ((fun v : Eu n → ℝ => v y - v y) '' periodicLipschitzSubsolutions H c) = {0} := by
    ext r
    simp only [mem_image, sub_self, mem_singleton_iff]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨v₀, hv₀, rfl⟩
  rw [hset, csSup_singleton]

/-- `x ↦ S(x, y)` is periodic. -/
theorem periodicMetricSubsolution_isPeriodic {n : ℕ}
    {H : Eu n → Eu n → ℝ} (c : ℝ) (y : Eu n) :
    IsPeriodic (fun x => periodicMetricSubsolution H c x y) := by
  intro k x
  dsimp only [periodicMetricSubsolution]
  congr 1
  ext r
  simp only [mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, by simp [hv.2.1 k x]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, by simp [hv.2.1 k x]⟩

/-- `x ↦ S(x, y)` is `L`-Lipschitz, with `L` the bound of `periodicLipschitzSubsolutions`. -/
theorem periodicMetricSubsolution_lipschitzWith {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) {c : ℝ}
    (hne : (periodicLipschitzSubsolutions H c).Nonempty) {L : ℝ≥0}
    (hL : ∀ v ∈ periodicLipschitzSubsolutions H c, LipschitzWith L v) (y : Eu n) :
    LipschitzWith L (fun x => periodicMetricSubsolution H c x y) := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hle : ∀ a b : Eu n,
      periodicMetricSubsolution H c a y - periodicMetricSubsolution H c b y ≤
        (L : ℝ) * dist a b := by
    intro a b
    have hne' : ((fun v : Eu n → ℝ => v a - v y) '' periodicLipschitzSubsolutions H c).Nonempty :=
      ⟨v₀ a - v₀ y, v₀, hv₀, rfl⟩
    have hsup : periodicMetricSubsolution H c a y ≤
        periodicMetricSubsolution H c b y + (L : ℝ) * dist a b := by
      refine csSup_le hne' ?_
      rintro _ ⟨v, hv, rfl⟩
      have hvb : v b - v y ≤ periodicMetricSubsolution H c b y :=
        le_periodicMetricSubsolution hH hv b y
      have hd := lipschitzWith_iff_dist_le_mul.mp (hL v hv) a b
      rw [Real.dist_eq] at hd
      linarith [(abs_le.mp hd).2]
    linarith
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, hle a b⟩
  have hsym := hle b a
  rw [dist_comm] at hsym
  linarith

/-- `x ↦ S(x, y)` is a global viscosity subsolution of `H(x, Du) = c`. -/
theorem periodicMetricSubsolution_isStaticViscositySubsolution {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) {c : ℝ}
    (hne : (periodicLipschitzSubsolutions H c).Nonempty) {L : ℝ≥0}
    (hL : ∀ v ∈ periodicLipschitzSubsolutions H c, LipschitzWith L v) (y : Eu n) :
    IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - c)
      (fun x => periodicMetricSubsolution H c x y) := by
  obtain ⟨v₀, hv₀⟩ := hne
  let ℱ : Set (Eu n → ℝ) := (fun v : Eu n → ℝ => fun x => v x - v y) ''
    periodicLipschitzSubsolutions H c
  have hℱ_eq : (fun x => sSup ((fun w : Eu n → ℝ => w x) '' ℱ)) =
      fun x => periodicMetricSubsolution H c x y := by
    ext x
    dsimp only [periodicMetricSubsolution, ℱ]
    congr 1
    ext r
    simp only [mem_image, exists_exists_and_eq_and]
  have hF_cont : ContinuousOn
      (fun q : Eu n × ℝ × Eu n => H q.1 q.2.2 - c)
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ) := by
    have h1 : Continuous (fun q : Eu n × ℝ × Eu n => H q.1 q.2.2) :=
      hH.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (h1.sub continuous_const).continuousOn
  have hu_cont : ContinuousOn (fun x => sSup ((fun w : Eu n → ℝ => w x) '' ℱ)) Set.univ := by
    rw [hℱ_eq]
    exact (periodicMetricSubsolution_lipschitzWith hH ⟨v₀, hv₀⟩ hL y).continuous.continuousOn
  have hsub := isStaticViscositySubsolution_sSup isOpen_univ hF_cont
    (ℱ := ℱ)
    ⟨fun x => v₀ x - v₀ y, v₀, hv₀, rfl⟩
    (by
      rintro _ ⟨v, ⟨⟨_, hv_lip⟩, _⟩, rfl⟩
      exact (hv_lip.continuous.sub continuous_const).continuousOn)
    (by
      rintro _ ⟨v, ⟨_, _, hv_sub⟩, rfl⟩
      exact isStaticViscositySubsolution_sub_const' hv_sub)
    (fun x _ => by
      have himg : ((fun w : Eu n → ℝ => w x) '' ℱ) =
          ((fun v : Eu n → ℝ => v x - v y) '' periodicLipschitzSubsolutions H c) := by
        ext r
        simp only [mem_image, ℱ, exists_exists_and_eq_and]
      rw [himg]
      exact periodicMetricSubsolution_bddAbove hH c x y)
    hu_cont
  rwa [hℱ_eq] at hsub

/-- `S(y + k, y)` equals `S(y, y) = 0`. -/
theorem periodicMetricSubsolution_lattice {n : ℕ}
    {H : Eu n → Eu n → ℝ} {c : ℝ} (hne : (periodicLipschitzSubsolutions H c).Nonempty)
    (y : Eu n) (k : Fin n → ℤ) :
    periodicMetricSubsolution H c (y + WithLp.toLp 2 (fun i => (k i : ℝ))) y = 0 := by
  have h := periodicMetricSubsolution_isPeriodic (H := H) c y k y
  simp only at h
  rw [h]
  exact periodicMetricSubsolution_self hne y

/-- **Triangle inequality** `S(x, z) ≤ S(x, y) + S(y, z)` (Tran, Theorem 7.31 (ii)). -/
theorem periodicMetricSubsolution_triangle {n : ℕ}
    {H : Eu n → Eu n → ℝ} (hH : IsPeriodicCoerciveHamiltonian H) {c : ℝ}
    (hne : (periodicLipschitzSubsolutions H c).Nonempty) (x y z : Eu n) :
    periodicMetricSubsolution H c x z ≤
      periodicMetricSubsolution H c x y + periodicMetricSubsolution H c y z := by
  obtain ⟨L, hL⟩ := periodicLipschitzSubsolutions_lipschitzWith hH c
  let w : Eu n → ℝ := fun a => periodicMetricSubsolution H c a z - periodicMetricSubsolution H c y z
  have hw_lip : LipschitzWith L w := by
    have hlip := periodicMetricSubsolution_lipschitzWith hH hne hL z
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    simpa [w, Real.dist_eq] using lipschitzWith_iff_dist_le_mul.mp hlip a b
  have hw_per : IsPeriodic w := by
    intro k a
    have h := periodicMetricSubsolution_isPeriodic (H := H) c z k a
    simp only at h
    simp only [w]
    rw [h]
  have hw_sub : IsStaticViscositySubsolution Set.univ (fun a _ p => H a p - c) w :=
    isStaticViscositySubsolution_sub_const'
      (periodicMetricSubsolution_isStaticViscositySubsolution hH hne hL z)
  have hw_mem : w ∈ periodicLipschitzSubsolutions H c := ⟨⟨L, hw_lip⟩, hw_per, hw_sub⟩
  have hle : w x - w y ≤ periodicMetricSubsolution H c x y :=
    le_periodicMetricSubsolution hH hw_mem x y
  have hwy : w y = 0 := sub_self _
  rw [hwy, sub_zero] at hle
  dsimp only [w] at hle
  linarith

end PDEBase.HamiltonJacobi

end
