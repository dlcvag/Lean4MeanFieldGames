/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.HamiltonJacobi.AubrySet.Metric
import PDEBase.HamiltonJacobi.EffectiveHamiltonianFormulas

/-!
# Strict subsolutions at points outside the projected Aubry set

If `y` is outside the projected Aubry set, the supersolution test fails for `S(·, y)` at a point
of the lattice `y + ℤⁿ`, and the periodic Perron bump gives a Lipschitz periodic subsolution that
is strict near `y` (the function `ψ_y` of Tran's proof of Proposition 7.33, `chapter-weakkam.tex`,
lines 1531–1563). Averaging finitely many such functions, which cover the torus, contradicts the
representation formula for `H̄(0)`.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A periodic function is differentiable at `z + k` exactly when it is at `z`. -/
lemma differentiableAt_add_lattice_iff_of_isPeriodic {n : ℕ} {v : Eu n → ℝ} (hv : IsPeriodic v)
    (z : Eu n) (k : Fin n → ℤ) :
    DifferentiableAt ℝ v (z + latticeVec k) ↔ DifferentiableAt ℝ v z := by
  have h : (fun x => v (x + latticeVec k)) = v := funext (hv k)
  rw [← differentiableAt_comp_add_right (f := v) (x := z) (latticeVec k), h]

/-- The gradient of a periodic function is periodic. -/
lemma gradient_add_lattice_of_isPeriodic {n : ℕ} {v : Eu n → ℝ} (hv : IsPeriodic v)
    (z : Eu n) (k : Fin n → ℤ) : gradient v (z + latticeVec k) = gradient v z := by
  have h : (fun x => v (x + latticeVec k)) = v := funext (hv k)
  have := fderiv_comp_add_right (f := v) (x := z) (𝕜 := ℝ) (latticeVec k)
  rw [h] at this
  unfold gradient
  rw [← this]

/-- **The function `ψ_y`** (Tran, proof of Proposition 7.33, `chapter-weakkam.tex`, lines
1531–1563, and of Proposition 7.37): if `y` lies outside the projected Aubry set, there is a
Lipschitz periodic subsolution `w` of `H(x, Dw) = c` that is differentiable near `y` with
`H(z, Dw(z)) ≤ c - η` there, and `Dw(y) ∈ D⁻w(y)` is a strict subgradient. -/
theorem exists_strict_subsolution_of_not_mem {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {c : ℝ} (hc : IsCellConstant H 0 c) {y : Eu n}
    (hy : y ∉ projectedAubrySet H c) :
    ∃ (w : Eu n → ℝ) (ρ η : ℝ), w ∈ periodicLipschitzSubsolutions H c ∧ 0 < ρ ∧ 0 < η ∧
      (∀ z ∈ ball y ρ, DifferentiableAt ℝ w z ∧ H z (gradient w z) ≤ c - η) ∧
      ∃ q ∈ frechetSubdiffWithin Set.univ w y, H y q < c := by
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  obtain ⟨L, hL⟩ := periodicLipschitzSubsolutions_lipschitzWith hH c
  have hlip := periodicMetricSubsolution_lipschitzWith hH hne hL y
  have hu_cont : Continuous (fun x => periodicMetricSubsolution H c x y) := hlip.continuous
  have hu_per := periodicMetricSubsolution_isPeriodic (H := H) c y
  have hsub := periodicMetricSubsolution_isStaticViscositySubsolution hH hne hL y
  have hsup := periodicMetricSubsolution_isStaticViscositySupersolution hH hne y
  have hnot : ¬ IsStaticViscositySupersolution Set.univ (fun x _ q => H x q - c)
      (fun x => periodicMetricSubsolution H c x y) := by
    intro hs
    apply hy
    refine ⟨?_, ?_⟩
    · intro x hx p hp
      simpa using hsub x hx p hp
    · intro x hx p hp
      simpa using hs x hx p hp
  rw [isStaticViscositySupersolution_iff_contDiff_strictLocalMin isOpen_univ
    hu_cont.continuousOn] at hnot
  push Not at hnot
  obtain ⟨φ₀, hφ₀, x₀, -, hstrict, hneg⟩ := hnot
  have hlt : H x₀ (gradient φ₀ x₀) < c := by linarith
  -- the failure happens on the lattice
  have hlat : ∃ k₀ : Fin n → ℤ, x₀ = y + latticeVec k₀ := by
    by_contra hx
    push Not at hx
    have hxΩ : x₀ ∈ {x : Eu n | ∀ k : Fin n → ℤ, x ≠ y + latticeVec k} := hx
    have := (isStaticViscositySupersolution_iff_contDiff_strictLocalMin (isOpen_offLattice y)
      hu_cont.continuousOn).1 hsup φ₀ hφ₀ x₀ hxΩ hstrict
    linarith
  obtain ⟨k₀, hk₀⟩ := hlat
  obtain ⟨w, e, ρ, η, hw_cont, hw_per, hw_sub, -, -, he, hρ, hη, -, hw_eq, hw_grad⟩ :=
    exists_periodic_perron_bump hH hu_cont hu_per hsub hφ₀ hlt hstrict one_pos
  obtain ⟨L', hL'⟩ := hH.exists_norm_le_of_le c
  have hw_lip : LipschitzWith L' w :=
    lipschitzWith_of_isStaticViscositySubsolution_sub hL' hw_cont hw_sub
  have hw_mem : w ∈ periodicLipschitzSubsolutions H c := ⟨⟨L', hw_lip⟩, hw_per, hw_sub⟩
  -- strictness on `ball x₀ ρ`
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ z ∈ ball x₀ ρ, w z = φ₀ z + K :=
    ⟨periodicMetricSubsolution H c x₀ y - φ₀ x₀ + e, fun z hz => by rw [hw_eq z hz]; ring⟩
  have hlocal : ∀ z' ∈ ball x₀ ρ, DifferentiableAt ℝ w z' ∧
      gradient w z' = gradient φ₀ z' := by
    intro z' hz'
    have heq : w =ᶠ[𝓝 z'] fun x => φ₀ x + K := by
      filter_upwards [isOpen_ball.mem_nhds hz'] with x hx
      exact hK x hx
    refine ⟨((hφ₀.differentiable one_ne_zero z').add_const K).congr_of_eventuallyEq heq, ?_⟩
    unfold gradient
    rw [heq.fderiv_eq, fderiv_add_const]
  have hstrict_y : ∀ z ∈ ball y ρ, DifferentiableAt ℝ w z ∧ H z (gradient w z) ≤ c - η := by
    intro z hz
    have hz' : z + latticeVec k₀ ∈ ball x₀ ρ := by
      rw [mem_ball, hk₀, dist_add_right]
      exact mem_ball.mp hz
    obtain ⟨hd, hg⟩ := hlocal _ hz'
    refine ⟨(differentiableAt_add_lattice_iff_of_isPeriodic hw_per z k₀).1 hd, ?_⟩
    rw [← gradient_add_lattice_of_isPeriodic hw_per z k₀, hg, ← hH.periodic k₀ z]
    exact hw_grad _ hz'
  have hy_mem : y ∈ ball y ρ := mem_ball_self hρ
  obtain ⟨hdy, hgy⟩ := hstrict_y y hy_mem
  refine ⟨w, ρ, η, hw_mem, hρ, hη, hstrict_y, gradient w y, ?_, by linarith⟩
  rw [frechetSubdiffWithin_univ]
  exact (AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient hdy).2
    ▸ Set.mem_singleton _

/-- **Proposition 7.37** (Tran, `chapter-weakkam.tex`, lines 1640–1664): a point `y` is outside the
projected Aubry set if and only if some Lipschitz periodic subsolution `w` is strict at `y`. -/
theorem not_mem_projectedAubrySet_iff_aux {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) {c : ℝ} (hc : IsCellConstant H 0 c) (y : Eu n) :
    y ∉ projectedAubrySet H c ↔ ∃ w ∈ periodicLipschitzSubsolutions H c,
      ∃ q ∈ frechetSubdiffWithin Set.univ w y, H y q < c := by
  constructor
  · intro hy
    obtain ⟨w, -, -, hw, -, -, -, q, hq, hlt⟩ := exists_strict_subsolution_of_not_mem hH hc hy
    exact ⟨w, hw, q, hq, hlt⟩
  · rintro ⟨w, hw, q, hq, hlt⟩ hy
    have hne := periodicLipschitzSubsolutions_nonempty hH hc
    have hself := periodicMetricSubsolution_self hne y
    have hq' : q ∈ frechetSubdiffWithin Set.univ
        (fun x => periodicMetricSubsolution H c x y) y := by
      intro ε hε
      filter_upwards [hq ε hε] with x hx
      have := le_periodicMetricSubsolution hH hw x y
      simp only [hself]
      linarith
    have := hy.2 y (mem_univ y) q hq'
    simp only [zero_add] at this
    linarith

/-- The gradient of a finite weighted sum of functions differentiable at `z`. -/
lemma hasGradientAt_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ι → Eu n → ℝ) {z : Eu n} (hd : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    HasGradientAt (fun x => ∑ i ∈ s, a i * f i x) (∑ i ∈ s, a i • gradient (f i) z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt (fun x => ∑ i ∈ s, a i * f i x)
      (∑ i ∈ s, a i • (InnerProductSpace.toDual ℝ (Eu n)) (gradient (f i) z)) z :=
    HasFDerivAt.fun_sum fun i hi =>
      (hasGradientAt_iff_hasFDerivAt.1 (hd i hi).hasGradientAt).const_mul (a i)
  convert h using 1
  simp [map_sum, map_smul]

/-- **Finite averages of subsolutions, almost everywhere form** (Tran, proof of Proposition 7.33,
`chapter-weakkam.tex`, lines 1531–1563): a convex combination `W` of Lipschitz periodic
subsolutions of `H(x, Du) = c` is Lipschitz and periodic, with `H(x, DW) ≤ c` almost everywhere,
and `H(x, DW) ≤ c - ε` almost everywhere on a set `V` such that at each point of `V` one function
with weight `aᵢ` has `H(x, Dwᵢ) ≤ c - ηᵢ` and `ε ≤ aᵢ ηᵢ`. -/
theorem ae_finite_average {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x)) {c : ℝ}
    {ι : Type*} (s : Finset ι) (a η : ι → ℝ) (w : ι → Eu n → ℝ) (ε : ℝ) (V : Set (Eu n))
    (ha_nonneg : ∀ i ∈ s, 0 ≤ a i) (ha_sum : ∑ i ∈ s, a i = 1)
    (hw : ∀ i ∈ s, w i ∈ periodicLipschitzSubsolutions H c)
    (hcover : ∀ z ∈ V, ∃ i ∈ s, ε ≤ a i * η i ∧
      (DifferentiableAt ℝ (w i) z → H z (gradient (w i) z) ≤ c - η i)) :
    (∃ K : ℝ≥0, LipschitzWith K (fun z => ∑ i ∈ s, a i * w i z)) ∧
      IsPeriodic (fun z => ∑ i ∈ s, a i * w i z) ∧
      ∀ᵐ z ∂volume, H z (gradient (fun z => ∑ i ∈ s, a i * w i z) z) ≤ c ∧
        (z ∈ V → H z (gradient (fun z => ∑ i ∈ s, a i * w i z) z) ≤ c - ε) := by
  classical
  obtain ⟨L, hL⟩ := periodicLipschitzSubsolutions_lipschitzWith hH c
  have hlip : LipschitzWith L (fun z => ∑ i ∈ s, a i * w i z) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    calc |∑ i ∈ s, (a i * w i x - a i * w i y)|
        ≤ ∑ i ∈ s, |a i * w i x - a i * w i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, a i * ((L : ℝ) * dist x y) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (ha_nonneg i hi)]
          refine mul_le_mul_of_nonneg_left ?_ (ha_nonneg i hi)
          have := lipschitzWith_iff_dist_le_mul.mp (hL _ (hw i hi)) x y
          rwa [Real.dist_eq] at this
      _ = (L : ℝ) * dist x y := by rw [← Finset.sum_mul, ha_sum, one_mul]
  refine ⟨⟨L, hlip⟩, ?_, ?_⟩
  · intro k z
    exact Finset.sum_congr rfl fun i hi => by rw [(hw i hi).2.1 k z]
  · have hae : ∀ᵐ z ∂volume, ∀ i ∈ s, DifferentiableAt ℝ (w i) z ∧
        H z (gradient (w i) z) ≤ c := by
      refine (Filter.eventually_all_finset s).2 fun i hi => ?_
      obtain ⟨K, hK⟩ := (hw i hi).1
      filter_upwards [hK.ae_differentiableAt] with z hz
      refine ⟨hz, ?_⟩
      have := staticViscositySubsolution_le_zero_of_differentiableAt (hw i hi).2.2
        (mem_univ z) hz
      linarith
    filter_upwards [hae] with z hz
    have hdiff : ∀ i ∈ s, DifferentiableAt ℝ (w i) z := fun i hi => (hz i hi).1
    have hgrad := (hasGradientAt_finset_sum s a w hdiff).gradient
    rw [hgrad]
    have hJ := (hconv z).map_sum_le (t := s) (w := a) (p := fun i => gradient (w i) z)
      ha_nonneg ha_sum (fun _ _ => mem_univ _)
    have hle : ∑ i ∈ s, a i • H z (gradient (w i) z) ≤ c := by
      calc ∑ i ∈ s, a i • H z (gradient (w i) z) ≤ ∑ i ∈ s, a i * c :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hz i hi).2 (ha_nonneg i hi)
        _ = c := by rw [← Finset.sum_mul, ha_sum, one_mul]
    refine ⟨hJ.trans hle, fun hzV => ?_⟩
    obtain ⟨j, hj, hε, hstr⟩ := hcover z hzV
    have hjs := hstr (hdiff j hj)
    have hbound : ∑ i ∈ s, a i • H z (gradient (w i) z) ≤ c - a j * η j := by
      have hterm : ∀ i ∈ s, a i • H z (gradient (w i) z) ≤
          a i * c - (if i = j then a j * η j else 0) := by
        intro i hi
        by_cases h : i = j
        · subst h
          simp only [ite_true, smul_eq_mul]
          nlinarith [ha_nonneg i hi]
        · simp only [h, ite_false, sub_zero, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hz i hi).2 (ha_nonneg i hi)
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ha_sum, one_mul]
      simp [hj]
    linarith

/-- **Finite averages of subsolutions** (Tran, proof of Proposition 7.33, `chapter-weakkam.tex`,
lines 1531–1563): a convex combination of Lipschitz periodic subsolutions of `H(x, Du) = c`, such
that at every point one function with weight `aᵢ` has `H(x, Dwᵢ) ≤ c - ηᵢ` with `ε ≤ aᵢ ηᵢ`, is a
Lipschitz periodic subsolution of `H(x, Du) = c - ε`. -/
theorem isStaticViscositySubsolution_finite_average {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x)) {c : ℝ}
    {ι : Type*} (s : Finset ι) (a η : ι → ℝ) (w : ι → Eu n → ℝ) (ε : ℝ)
    (ha_nonneg : ∀ i ∈ s, 0 ≤ a i) (ha_sum : ∑ i ∈ s, a i = 1)
    (hw : ∀ i ∈ s, w i ∈ periodicLipschitzSubsolutions H c)
    (hcover : ∀ z : Eu n, ∃ i ∈ s, ε ≤ a i * η i ∧
      (DifferentiableAt ℝ (w i) z → H z (gradient (w i) z) ≤ c - η i)) :
    (∃ K : ℝ≥0, LipschitzWith K (fun z => ∑ i ∈ s, a i * w i z)) ∧
      IsPeriodic (fun z => ∑ i ∈ s, a i * w i z) ∧
      IsStaticViscositySubsolution Set.univ (fun x _ p => H x p - (c - ε))
        (fun z => ∑ i ∈ s, a i * w i z) := by
  obtain ⟨⟨K, hK⟩, hper, hae⟩ := ae_finite_average hH hconv s a η w ε Set.univ ha_nonneg ha_sum
    hw (fun z _ => hcover z)
  refine ⟨⟨K, hK⟩, hper, ?_⟩
  refine (isStaticViscositySubsolution_iff_ae_periodic hH hconv (c - ε) hK).mpr ?_
  filter_upwards [hae] with z hz
  have := hz.2 (mem_univ z)
  linarith

/-- **Proposition 7.33** (Tran, `chapter-weakkam.tex`, lines 1522–1563): the projected Aubry set is
nonempty. If not, the functions `ψ_y` of `exists_strict_subsolution_of_not_mem` are strict on balls
that cover the cube, and the average of finitely many of them is a periodic subsolution at a level
below `c = H̄(0)`, against the representation formula for `H̄(0)`. -/
theorem projectedAubrySet_nonempty_aux {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x)) {c : ℝ}
    (hc : IsCellConstant H 0 c) : (projectedAubrySet H c).Nonempty := by
  classical
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hy : ∀ y, y ∉ projectedAubrySet H c := fun y hy => by rw [hne] at hy; exact hy
  choose w ρ η hw hρ hη hstr hq using fun y => exists_strict_subsolution_of_not_mem hH hc (hy y)
  obtain ⟨t, -, hcov⟩ := (isCompact_cellCube n).elim_nhds_subcover (fun y => ball y (ρ y))
    (fun y _ => ball_mem_nhds y (hρ y))
  have h0 : (0 : Eu n) ∈ cellCube n := fun i => by simp
  have htne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    simpa using hcov h0
  have hN : (0 : ℝ) < t.card := by exact_mod_cast htne.card_pos
  set m : ℝ := t.inf' htne η with hm
  have hm_pos : 0 < m := (Finset.lt_inf'_iff htne).2 fun i _ => hη i
  have hm_le : ∀ i ∈ t, m ≤ η i := fun i hi => Finset.inf'_le η hi
  obtain ⟨⟨K, hK⟩, hper, hsub⟩ := isStaticViscositySubsolution_finite_average hH hconv t
    (fun _ => 1 / (t.card : ℝ)) η w (m / t.card) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun i _ => hw i)
    (by
      intro z
      obtain ⟨k, hk⟩ := exists_cellCube_shift z
      obtain ⟨i, hi, hmem⟩ := Set.mem_iUnion₂.1 (hcov hk)
      refine ⟨i, hi, ?_, fun _ => ?_⟩
      · rw [div_eq_mul_one_div m, mul_comm]
        exact mul_le_mul_of_nonneg_left (hm_le i hi) (by positivity)
      · have e : z - latticeVec k + latticeVec k = z := sub_add_cancel _ _
        obtain ⟨-, hgr⟩ := hstr i (z - latticeVec k) hmem
        rw [← e, gradient_add_lattice_of_isPeriodic (hw i).2.1, hH.periodic]
        exact hgr)
  have hle := (hH.isLeast_effectiveHamiltonian 0).2 ⟨_, hK.continuous, hper, by
    intro x hx p hp
    simpa using hsub x hx p hp⟩
  have := effectiveHamiltonian_eq_of_isCellConstant hH 0 hc
  have hpos : 0 < m / t.card := by positivity
  linarith

end PDEBase.HamiltonJacobi

end
