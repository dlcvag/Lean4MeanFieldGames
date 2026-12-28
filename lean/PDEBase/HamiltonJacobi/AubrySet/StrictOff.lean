/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.HamiltonJacobi.AubrySet.Strict
import PDEBase.HamiltonJacobi.AubrySet.Local
import PDEBase.HamiltonJacobi.AubrySet.Series
import PDEBase.HamiltonJacobi.AubrySet.Compact
import PDEBase.HamiltonJacobi.ConvexSubsolutions

/-!
# A subsolution that is strict off the projected Aubry set

Proposition 7.38 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-weakkam.tex`, lines 1662–1690). The complement of the projected Aubry set is covered by
countably many balls on which the functions `ψ_y` of Proposition 7.33 are strict. The series
`w = ∑ 2^{-(i+1)} ψ_{y_i}` is the limit, locally uniformly, of its finite normalized partial sums,
which are strict on any bounded open `U` whose closure avoids the Aubry set once enough terms are
taken (the local Barron–Jensen theorem); stability of viscosity subsolutions passes to the limit.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Subtracting a constant keeps a function in `periodicLipschitzSubsolutions`. -/
lemma sub_const_mem_periodicLipschitzSubsolutions {n : ℕ} {H : Eu n → Eu n → ℝ} {c : ℝ}
    {v : Eu n → ℝ} (hv : v ∈ periodicLipschitzSubsolutions H c) (C : ℝ) :
    (fun z => v z - C) ∈ periodicLipschitzSubsolutions H c := by
  obtain ⟨⟨K, hK⟩, hper, hsub⟩ := hv
  refine ⟨⟨K, ?_⟩, fun k z => by simp [hper k z], isStaticViscositySubsolution_sub_const' hsub⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  simpa [Real.dist_eq] using lipschitzWith_iff_dist_le_mul.mp hK a b

/-- **Proposition 7.38** (Tran, `chapter-weakkam.tex`, lines 1662–1690): there is a Lipschitz
periodic subsolution of `H(x, Du) = c` that is strict, with some margin `ε_U`, on every bounded
open `U` whose closure does not meet the projected Aubry set. -/
theorem exists_strict_subsolution_off_aubry_aux {n : ℕ} {H : Eu n → Eu n → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ x, ConvexOn ℝ Set.univ (H x)) {c : ℝ}
    (hc : IsCellConstant H 0 c) :
    ∃ w ∈ periodicLipschitzSubsolutions H c, ∀ U : Set (Eu n), IsOpen U →
      Bornology.IsBounded U → Disjoint (closure U) (projectedAubrySet H c) →
        ∃ εU : ℝ, 0 < εU ∧ IsStaticViscositySubsolution U (fun x _ p => H x p - (c - εU)) w := by
  classical
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  by_cases hA : projectedAubrySet H c = Set.univ
  · obtain ⟨w, hw⟩ := hne
    refine ⟨w, hw, fun U _ _ hdis => ⟨1, one_pos, ?_⟩⟩
    rw [hA, disjoint_univ, closure_empty_iff] at hdis
    subst hdis
    intro x hx
    exact absurd hx (notMem_empty x)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∉ projectedAubrySet H c := by
    by_contra h
    push Not at h
    exact hA (eq_univ_of_forall h)
  -- the functions `ψ_y` and the countable cover of the complement
  choose! w₀ ρ η hw₀ hρ hη hstr hq using fun (y : Eu n) (hy : y ∉ projectedAubrySet H c) =>
    exists_strict_subsolution_of_not_mem hH hc hy
  have hLind : IsLindelof (projectedAubrySet H c)ᶜ := HereditarilyLindelofSpace.isLindelof _
  obtain ⟨T, hTc, hTsub, hTcov⟩ := hLind.elim_nhds_subcover (fun y => ball y (ρ y))
    (fun y hy => ball_mem_nhds y (hρ y hy))
  have hTne : T.Nonempty := by
    obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.1 (hTcov (hy₀ : y₀ ∈ (projectedAubrySet H c)ᶜ))
    exact ⟨y, hy⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  have hf_not : ∀ i, f i ∉ projectedAubrySet H c := fun i =>
    hTsub _ (hf ▸ mem_range_self i)
  let ψ : ℕ → Eu n → ℝ := fun i z => w₀ (f i) z - w₀ (f i) 0
  have hψ_mem : ∀ i, ψ i ∈ periodicLipschitzSubsolutions H c := fun i =>
    sub_const_mem_periodicLipschitzSubsolutions (hw₀ (f i) (hf_not i)) _
  have hψ0 : ∀ i, ψ i 0 = 0 := fun i => sub_self _
  have hψ_grad : ∀ i z, gradient (ψ i) z = gradient (w₀ (f i)) z := fun i z => by
    simp only [ψ, gradient, fderiv_sub_const]
  have hψ_strict : ∀ i (z : Eu n) (k : Fin n → ℤ), z - latticeVec k ∈ ball (f i) (ρ (f i)) →
      DifferentiableAt ℝ (ψ i) z → H z (gradient (ψ i) z) ≤ c - η (f i) := by
    intro i z k hz _
    obtain ⟨-, hgr⟩ := hstr (f i) (hf_not i) (z - latticeVec k) hz
    have e : z - latticeVec k + latticeVec k = z := sub_add_cancel _ _
    have hper := (hψ_mem i).2.1
    rw [← e, gradient_add_lattice_of_isPeriodic hper, hψ_grad, hH.periodic]
    simpa [hψ_grad] using hgr
  obtain ⟨B, hB⟩ := exists_bound_of_normalized hH hψ_mem hψ0
  obtain ⟨L, hL⟩ := periodicLipschitzSubsolutions_lipschitzWith hH c
  have hLψ : ∀ i, LipschitzWith L (ψ i) := fun i => hL _ (hψ_mem i)
  -- the finite partial sums
  have hWc : ∀ N, Continuous (aubryPartial ψ N) := fun N =>
    continuous_finsetSum _ fun i _ => continuous_const.mul (hLψ i).continuous
  have hq1 : ∀ N, 1 ≤ N → 0 < 1 - (1 / 2 : ℝ) ^ N := fun N hN => by
    have : (1 / 2 : ℝ) ^ N < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    linarith
  have hbsum : ∀ N, 1 ≤ N → ∑ i ∈ Finset.range N, aubryWeight i / (1 - (1 / 2 : ℝ) ^ N) = 1 := by
    intro N hN
    rw [← Finset.sum_div, sum_range_aubryWeight N]
    exact div_self (hq1 N hN).ne'
  have hbnn : ∀ N, 1 ≤ N → ∀ i ∈ Finset.range N,
      0 ≤ aubryWeight i / (1 - (1 / 2 : ℝ) ^ N) := fun N hN i _ =>
    div_nonneg (aubryWeight_pos i).le (hq1 N hN).le
  -- stability: the series is a subsolution wherever the partial sums eventually are
  have stab : ∀ (Ω : Set (Eu n)), IsOpen Ω → ∀ (ℓ : ℝ) (N₀ : ℕ), 1 ≤ N₀ →
      (∀ N, N₀ ≤ N → IsStaticViscositySubsolution Ω (fun x _ p => H x p - ℓ)
        (aubryPartial ψ N)) →
      IsStaticViscositySubsolution Ω (fun x _ p => H x p - ℓ) (aubrySeries ψ) := by
    intro Ω hΩ ℓ N₀ hN₀ hsubs
    have hF : ContinuousOn (fun q : Eu n × ℝ × Eu n => H q.1 q.2.2 - ℓ)
        (Ω ×ˢ Set.univ ×ˢ Set.univ) := by
      have h1 : Continuous (fun q : Eu n × ℝ × Eu n => H q.1 q.2.2) :=
        hH.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      exact (h1.sub continuous_const).continuousOn
    have htend : TendstoLocallyUniformly (fun k => aubryPartial ψ (k + N₀)) (aubrySeries ψ)
        atTop := by
      refine TendstoUniformly.tendstoLocallyUniformly ?_
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have h1 : Tendsto (fun k : ℕ => 2 * B * (1 / 2 : ℝ) ^ (k + N₀)) atTop (𝓝 0) := by
        have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)
        have h2 := (tendsto_add_atTop_iff_nat N₀).2 this
        simpa using h2.const_mul (2 * B)
      filter_upwards [h1.eventually (gt_mem_nhds hε)] with k hk z
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (abs_aubrySeries_sub_aubryPartial_le hB (by omega) z) hk
    exact isStaticViscositySubsolution_of_tendstoLocallyUniformly hΩ (F := fun x _ p => H x p - ℓ)
      hF (u := fun k => aubryPartial ψ (k + N₀)) (v := aubrySeries ψ) (err := fun _ => 0)
      (fun k => hWc _) htend tendsto_const_nhds
      (fun k x hx p hp => by simpa using hsubs (k + N₀) (by omega) x hx p hp)
  have hw_lip := aubrySeries_lipschitz hB hLψ
  have hw_per := aubrySeries_isPeriodic fun i => (hψ_mem i).2.1
  -- global subsolution at level `c`
  have hglobal : ∀ N, 1 ≤ N → IsStaticViscositySubsolution Set.univ
      (fun x _ p => H x p - c) (aubryPartial ψ N) := by
    intro N hN
    obtain ⟨⟨K, hK⟩, -, hae⟩ := ae_finite_average hH hconv (Finset.range N)
      (fun i => aubryWeight i / (1 - (1 / 2 : ℝ) ^ N)) (fun i => η (f i)) ψ 0 ∅
      (hbnn N hN) (hbsum N hN) (fun i _ => hψ_mem i) (fun z hz => absurd hz (notMem_empty z))
    refine (isStaticViscositySubsolution_iff_ae_periodic hH hconv c hK).mpr ?_
    filter_upwards [hae] with z hz
    linarith [hz.1]
  refine ⟨aubrySeries ψ, ⟨⟨L, hw_lip⟩, hw_per,
    stab Set.univ isOpen_univ c 1 le_rfl fun N hN => hglobal N hN⟩, ?_⟩
  -- strictness on a bounded open set away from the Aubry set
  intro U hU hUb hdis
  let V : ℕ → Set (Eu n) := fun N => {z | ∃ i < N, ∃ k : Fin n → ℤ,
    z - latticeVec k ∈ ball (f i) (ρ (f i))}
  have hVo : ∀ N, IsOpen (V N) := by
    intro N
    have : V N = ⋃ i ∈ Finset.range N, ⋃ k : Fin n → ℤ,
        (fun z => z - latticeVec k) ⁻¹' ball (f i) (ρ (f i)) := by
      ext z
      simp [V]
    rw [this]
    exact isOpen_biUnion fun i _ => isOpen_iUnion fun k =>
      isOpen_ball.preimage (continuous_sub_right _)
  have hVmono : Monotone V := fun N N' h z ⟨i, hi, k, hk⟩ => ⟨i, lt_of_lt_of_le hi h, k, hk⟩
  have hcl : closure U ⊆ ⋃ N, V N := by
    intro z hz
    have hzA : z ∈ (projectedAubrySet H c)ᶜ := fun h => Set.disjoint_left.1 hdis hz h
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (hTcov hzA)
    rw [hf] at hy
    obtain ⟨i, rfl⟩ := hy
    exact Set.mem_iUnion.2 ⟨i + 1, i, Nat.lt_succ_self i, 0, by simpa [latticeVec_zero] using hzy⟩
  obtain ⟨N₀, hN₀⟩ := hUb.isCompact_closure.elim_directed_cover V hVo hcl hVmono.directed_le
  set N₁ := N₀ + 1 with hN₁
  have hN₁pos : 1 ≤ N₁ := by omega
  have hnonempty : (Finset.range N₁).Nonempty := ⟨0, by simp [hN₁]⟩
  set ε : ℝ := (Finset.range N₁).inf' hnonempty (fun i => aubryWeight i * η (f i)) with hε
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hnonempty).2 fun i _ =>
    mul_pos (aubryWeight_pos i) (hη (f i) (hf_not i))
  refine ⟨ε, hε_pos, stab U hU (c - ε) N₁ hN₁pos fun N hN => ?_⟩
  have hN1 : 1 ≤ N := hN₁pos.trans hN
  obtain ⟨⟨K, hK⟩, -, hae⟩ := ae_finite_average hH hconv (Finset.range N)
    (fun i => aubryWeight i / (1 - (1 / 2 : ℝ) ^ N)) (fun i => η (f i)) ψ ε (V N₁)
    (hbnn N hN1) (hbsum N hN1) (fun i _ => hψ_mem i) (by
      intro z ⟨i, hi, k, hk⟩
      refine ⟨i, Finset.mem_range.2 (lt_of_lt_of_le hi hN), ?_, hψ_strict i z k hk⟩
      have h1 : ε ≤ aubryWeight i * η (f i) :=
        Finset.inf'_le (fun i => aubryWeight i * η (f i)) (Finset.mem_range.2 hi)
      have hq : 0 < 1 - (1 / 2 : ℝ) ^ N := hq1 N hN1
      have hq' : 1 - (1 / 2 : ℝ) ^ N ≤ 1 := by
        have : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
        linarith
      have hηp := hη (f i) (hf_not i)
      have h2 : aubryWeight i ≤ aubryWeight i / (1 - (1 / 2 : ℝ) ^ N) := by
        rw [le_div_iff₀ hq]
        nlinarith [aubryWeight_pos i]
      calc ε ≤ aubryWeight i * η (f i) := h1
        _ ≤ aubryWeight i / (1 - (1 / 2 : ℝ) ^ N) * η (f i) :=
          mul_le_mul_of_nonneg_right h2 hηp.le)
  exact isStaticViscositySubsolution_of_ae_strict hH hconv hε_pos hK hU hUb (hVo N₁)
    (hN₀.trans (hVmono (by omega))) hae

end PDEBase.HamiltonJacobi

end
