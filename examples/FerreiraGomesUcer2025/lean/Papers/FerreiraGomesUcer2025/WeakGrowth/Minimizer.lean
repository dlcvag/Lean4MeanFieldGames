/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.FerreiraGomesUcer2025.WeakGrowth.Kernel
import Papers.FerreiraGomesUcer2025.SimplePower.Convexity

/-!
# The minimizer of the regularized Hamiltonian

Section 6 of Ferreira, Gomes and Üçer regularizes the Hamiltonian by the infimal convolution
`H^ε(x,p,m) = inf_q {H(x,p−q,m) + K(q)/ε}` (paper, (eq:defHdelta), lines 1620–1626). The paper
observes that the infimand is coercive in `q`, so the infimum is a minimum, and that it is
strictly convex, so the minimizer `q^ε(x,p,m)` is unique (lines 1627–1632); then
`lem:inf-conv-props` (i) shows that `(p,m) ↦ q^ε(x,p,m)` is continuous (lines 1636–1660); and
the proof of `prop:boundsHepsilon` bounds `|q^ε|` (lines 1798–1806).

This file proves these facts on one slice `h = H(x,·,·)` at a time, under `SliceHyp`, which
collects what (H1), (A1) and (A4) give at almost every `x` (`ae_sliceHyp`).

* The paper states coercivity in one line. Here it is `objective_lower`:
  `h(p−q,m) + K(q)/ε ≥ ‖q‖/ε − C(m^β+1)`, from the lower bound (A4.3) and `K(q) ≥ ‖q‖`.
  The paper's display uses `(1/C)|p−q|^α` from the same bound instead of `K(q)/ε`; either
  term tends to infinity with `q`.
* The paper states attainment and uniqueness without a proof. Attainment is
  `exists_isMinimizer` (a continuous coercive function on a finite-dimensional space has a
  minimum); uniqueness is `eq_minimizer_of_isMinimizer`, from the strict convexity of
  `q ↦ h(p−q,m) + K(q)/ε` (`strictConvexOn_objective`): the first term is convex by
  `rmk:cxty`, the second strictly convex by `strictConvexOn_kernel`.
* Continuity, `continuousOn_minimizer`, follows the paper's proof of (i): along a sequence
  `(p_k,m_k) → (p₀,m₀)`, the minimizers are bounded by coercivity, every subsequence has a
  convergent subsequence, its limit `q*` satisfies `F(q*,p₀,m₀) ≤ F(q₀,p₀,m₀)`, and
  uniqueness gives `q* = q₀`.
* By the owner's decision of 10 December 2026, `H^ε` is defined for every `x` as the infimum
  over rational `q` (`regHamiltonian`), for Borel measurability. `ratInfConv_eq` proves that
  on a good slice this rational infimum equals the infimum over all `q`
  (`iInf_objective_eq`) and is attained at the unique minimizer. This replaces the paper's
  semi-explicit formula (lines 1668–1686) in how measurability will be proved, not the
  definition.
* The size bound, `euclNorm_minimizer_rpow_le` and `euclNorm_minimizer_le`, follows the
  proof of `prop:boundsHepsilon` (lines 1785–1801): test the infimum at `q = p`, and bound
  the infimand below by (A4.3) and `K(q) ≥ |q|^α`. Keeping the factor `1/ε` on `K` (the paper
  drops it using `ε ≤ 1`) gives `|q^ε|^α ≤ K(p) + ε(Cm^β + 2C)`, and then, for `ε ≤ 1`,
  `|q^ε| ≤ 2^{1/α}|p| + C^{1/α}m^{β/α} + (2C+1)^{1/α}`: the paper's
  `|q^ε| ≤ C_ε|p| + Cm^{β/α} + C` (eq:q-epsilon-estimate), with constants that do not depend
  on `ε`.

## Main declarations

* `SliceHyp`, `ae_sliceHyp`: the hypotheses on a slice, and that almost every slice has them.
* `objective`, `IsMinimizer`, `minimizer`: the infimand, its minimizers, and a chosen one.
* `exists_isMinimizer`, `minimizer_spec`, `eq_minimizer_of_isMinimizer`: attainment and
  uniqueness.
* `continuousOn_minimizer`: continuity of `(p,m) ↦ q^ε` on `m > 0`.
* `ratPoint`, `ratInfConv`, `ratInfConv_eq`, `iInf_objective_eq`: the rational infimum.
* `regHamiltonian`, `regMinimizer`: `H^ε` and `q^ε` for every `x`, and the a.e. forms
  `ae_regMinimizer_isMinimizer`, `ae_eq_regMinimizer`, `ae_regHamiltonian_eq`,
  `ae_continuousOn_regMinimizer`, `ae_euclNorm_regMinimizer_le`.
-/

open Filter Set Topology
open StationaryMFGChallenge StationaryMFGChallenge.Hamiltonian

namespace Papers.FerreiraGomesUcer2025.WeakGrowth

variable {d : ℕ}

/-! ## The hypotheses on one slice -/

/-- The hypotheses on one slice `h = H(x,·,·)` that the minimization uses: joint continuity
on `m > 0` (H1), convexity in the momentum (`rmk:cxty`, from (A1)), and the bounds (A4.1) and
(A4.3) of the weak-growth assumption. -/
structure SliceHyp (h : Point d → ℝ → ℝ) (C α β : ℝ) : Prop where
  hC : 0 < C
  hα : 1 < α
  continuousOn : ContinuousOn (fun pm : Point d × ℝ => h pm.1 pm.2) {pm | 0 < pm.2}
  convex : ∀ m, 0 < m → ConvexOn ℝ univ fun p => h p m
  lower : ∀ p m, 0 < m → ‖p‖ ^ α / C - C * (m ^ β + 1) ≤ h p m
  zero_upper : ∀ m, 0 < m → h 0 m ≤ -(m ^ β) / C + C

/-- Under (A1), (H1) and (A4), almost every slice satisfies `SliceHyp` with the constants of
the weak-growth assumption. -/
theorem ae_sliceHyp {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂Periodic.cubeMeasure d, SliceHyp (H x) hweak.C hweak.α hweak.β := by
  filter_upwards [hmon.continuous_H_pm, SimplePower.hamiltonian_convex hmon, hweak.H_lower,
    hweak.H_zero_momentum_upper] with x hc hconv hl hz
  exact ⟨hweak.hC, hweak.hα, hc, hconv, hl, hz⟩

/-! ## The infimand and its minimizers -/

/-- The infimand `q ↦ h(p − q, m) + K(q)/ε` of the infimal convolution
(paper, (eq:defHdelta)). -/
noncomputable def objective (h : Point d → ℝ → ℝ) (α ε : ℝ) (p : Point d) (m : ℝ)
    (q : Point d) : ℝ :=
  h (p - q) m + kernel α q / ε

/-- `q` minimizes the infimand at `(p, m)`. -/
def IsMinimizer (h : Point d → ℝ → ℝ) (α ε : ℝ) (p : Point d) (m : ℝ) (q : Point d) : Prop :=
  ∀ q' : Point d, objective h α ε p m q ≤ objective h α ε p m q'

/-- A chosen minimizer of the infimand, `q^ε(p, m)`. It is the unique minimizer whenever one
exists (`minimizer_spec`, `eq_minimizer_of_isMinimizer`), and an arbitrary point otherwise. -/
noncomputable def minimizer (h : Point d → ℝ → ℝ) (α ε : ℝ) (p : Point d) (m : ℝ) : Point d :=
  Classical.epsilon (IsMinimizer h α ε p m)

variable {h : Point d → ℝ → ℝ} {C α β ε : ℝ}

/-- The coercive lower bound of the infimand: `h(p−q,m) + K(q)/ε ≥ ‖q‖/ε − C(m^β+1)`
(paper, line 1628, from (A4.3)). -/
theorem objective_lower (hh : SliceHyp h C α β) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    (p q : Point d) : ‖q‖ / ε - C * (m ^ β + 1) ≤ objective h α ε p m q := by
  have h1 := hh.lower (p - q) m hm
  have h2 : 0 ≤ ‖p - q‖ ^ α / C := div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hh.hC.le
  have h3 : ‖q‖ / ε ≤ kernel α q / ε := div_le_div_of_nonneg_right (norm_le_kernel α q) hε.le
  unfold objective
  linarith

/-- The infimand is continuous in `q` at a positive density. -/
theorem continuous_objective (hh : SliceHyp h C α β) {m : ℝ} (hm : 0 < m) (p : Point d) :
    Continuous (objective h α ε p m) := by
  have h1 : Continuous fun q : Point d => h (p - q) m :=
    hh.continuousOn.comp_continuous (by fun_prop : Continuous fun q : Point d => (p - q, m))
      fun _ => hm
  exact h1.add ((continuous_kernel (by linarith [hh.hα])).div_const ε)

/-- The infimand is jointly continuous in `(p, m, q)` at a positive density, along
sequences. -/
theorem tendsto_objective (hh : SliceHyp h C α β) {p₀ q₀ : Point d} {m₀ : ℝ} (hm₀ : 0 < m₀)
    {u : ℕ → Point d × ℝ} {v : ℕ → Point d} (hu : Tendsto u atTop (𝓝 (p₀, m₀)))
    (hv : Tendsto v atTop (𝓝 q₀)) :
    Tendsto (fun k => objective h α ε (u k).1 (u k).2 (v k)) atTop
      (𝓝 (objective h α ε p₀ m₀ q₀)) := by
  have hopen : IsOpen {pm : Point d × ℝ | 0 < pm.2} := isOpen_lt continuous_const continuous_snd
  have hcont : ContinuousAt (fun pm : Point d × ℝ => h pm.1 pm.2) (p₀ - q₀, m₀) :=
    hh.continuousOn.continuousAt (hopen.mem_nhds (show (0 : ℝ) < m₀ from hm₀))
  have hpair : Tendsto (fun k => ((u k).1 - v k, (u k).2)) atTop (𝓝 (p₀ - q₀, m₀)) :=
    (hu.fst_nhds.sub hv).prodMk_nhds hu.snd_nhds
  have hK : Tendsto (fun k => kernel α (v k) / ε) atTop (𝓝 (kernel α q₀ / ε)) :=
    (((continuous_kernel (d := d) (by linarith [hh.hα])).tendsto q₀).comp hv).div_const ε
  exact (hcont.tendsto.comp hpair).add hK

/-- The infimum is attained (paper, lines 1627–1630): the infimand is continuous and tends
to infinity at infinity by `objective_lower`. -/
theorem exists_isMinimizer (hh : SliceHyp h C α β) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    (p : Point d) : ∃ q, IsMinimizer h α ε p m q := by
  refine (continuous_objective hh hm p).exists_forall_le ?_
  have hlim : Tendsto (fun q : Point d => ‖q‖ / ε + -(C * (m ^ β + 1))) (cocompact _) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_norm_cocompact_atTop.atTop_div_const hε)
  exact tendsto_atTop_mono (fun q => by
    simpa [sub_eq_add_neg] using objective_lower hh hε hm p q) hlim

/-- The chosen minimizer minimizes. -/
theorem minimizer_spec (hh : SliceHyp h C α β) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    (p : Point d) : IsMinimizer h α ε p m (minimizer h α ε p m) :=
  Classical.epsilon_spec (exists_isMinimizer hh hε hm p)

/-- The infimand is strictly convex in `q`: `q ↦ h(p − q, m)` is convex by `rmk:cxty`, and
`K/ε` is strictly convex (paper, lines 1631–1632). -/
theorem strictConvexOn_objective (hh : SliceHyp h C α β) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    (p : Point d) : StrictConvexOn ℝ univ (objective h α ε p m) := by
  have h1 : ConvexOn ℝ univ fun q => h (p - q) m := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have e : p - (a • x + b • y) = a • (p - x) + b • (p - y) := by
      calc p - (a • x + b • y) = (a + b) • p - (a • x + b • y) := by rw [hab, one_smul]
        _ = a • (p - x) + b • (p - y) := by module
    change h (p - (a • x + b • y)) m ≤ a • h (p - x) m + b • h (p - y) m
    rw [e]
    exact (hh.convex m hm).2 (mem_univ _) (mem_univ _) ha hb hab
  have h2 : StrictConvexOn ℝ univ fun q : Point d => kernel α q / ε := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hk := (strictConvexOn_kernel (d := d) hh.hα).2 (mem_univ x) (mem_univ y) hxy ha hb hab
    simp only [smul_eq_mul] at hk ⊢
    rw [show a * (kernel α x / ε) + b * (kernel α y / ε)
        = (a * kernel α x + b * kernel α y) / ε by ring]
    exact (div_lt_div_iff_of_pos_right hε).2 hk
  exact h1.add_strictConvexOn h2

/-- The minimizer is unique (paper, line 1632): any minimizer is the chosen one. -/
theorem eq_minimizer_of_isMinimizer (hh : SliceHyp h C α β) (hε : 0 < ε) {m : ℝ}
    (hm : 0 < m) {p q : Point d} (hq : IsMinimizer h α ε p m q) :
    q = minimizer h α ε p m :=
  (strictConvexOn_objective hh hε hm p).eq_of_isMinOn (isMinOn_iff.2 fun q' _ => hq q')
    (isMinOn_iff.2 fun q' _ => minimizer_spec hh hε hm p q') (mem_univ _) (mem_univ _)

/-- A point is a minimizer exactly when it is the chosen minimizer. -/
theorem isMinimizer_iff_eq (hh : SliceHyp h C α β) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    {p q : Point d} : IsMinimizer h α ε p m q ↔ q = minimizer h α ε p m :=
  ⟨eq_minimizer_of_isMinimizer hh hε hm, fun e => e ▸ minimizer_spec hh hε hm p⟩

/-! ## The infimum over all `q` and over rational `q` -/

/-- The infimum over all `q` is the value at the minimizer. -/
theorem iInf_objective_eq (hh : SliceHyp h C α β) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    (p : Point d) :
    ⨅ q, objective h α ε p m q = objective h α ε p m (minimizer h α ε p m) := by
  have hmin := minimizer_spec hh hε hm p
  have hbdd : BddBelow (range (objective h α ε p m)) := by
    refine ⟨objective h α ε p m (minimizer h α ε p m), ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hmin q
  exact le_antisymm (ciInf_le hbdd _) (le_ciInf hmin)

/-- The point of `Point d` with rational coordinates `q`. -/
def ratPoint (q : Fin d → ℚ) : Point d := fun i => (q i : ℝ)

/-- The points with rational coordinates are dense. -/
theorem denseRange_ratPoint : DenseRange (ratPoint (d := d)) :=
  DenseRange.piMap fun _ => Rat.denseRange_cast

/-- For a continuous function with a minimum, the infimum over rational points is the
minimum. -/
theorem iInf_ratPoint_eq_of_forall_le {g : Point d → ℝ} (hg : Continuous g) {q₀ : Point d}
    (hq₀ : ∀ q, g q₀ ≤ g q) : ⨅ q : Fin d → ℚ, g (ratPoint q) = g q₀ := by
  refine le_antisymm ?_ (le_ciInf fun q => hq₀ _)
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have hopen : IsOpen (g ⁻¹' Iio (g q₀ + δ)) := isOpen_Iio.preimage hg
  obtain ⟨r, hr⟩ := denseRange_ratPoint.exists_mem_open hopen
    ⟨q₀, show g q₀ < g q₀ + δ by linarith⟩
  have hbdd : BddBelow (range fun q : Fin d → ℚ => g (ratPoint q)) := by
    refine ⟨g q₀, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hq₀ _
  exact (ciInf_le hbdd r).trans_lt hr

/-- The infimal convolution as an infimum over rational `q`, defined for every slice. -/
noncomputable def ratInfConv (h : Point d → ℝ → ℝ) (α ε : ℝ) (p : Point d) (m : ℝ) : ℝ :=
  ⨅ q : Fin d → ℚ, objective h α ε p m (ratPoint q)

/-- On a good slice the rational infimum is attained at the unique minimizer and equals the
infimum over all `q` (owner's decision of 10 December 2026; paper, (eq:defHdelta) and
(eq:H-epsilon-formula)). -/
theorem ratInfConv_eq (hh : SliceHyp h C α β) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    (p : Point d) :
    ratInfConv h α ε p m = objective h α ε p m (minimizer h α ε p m) ∧
      ratInfConv h α ε p m = ⨅ q, objective h α ε p m q := by
  have e := iInf_ratPoint_eq_of_forall_le (continuous_objective hh hm p)
    (minimizer_spec hh hε hm p)
  exact ⟨e, e.trans (iInf_objective_eq hh hε hm p).symm⟩

/-! ## Continuity of the minimizer -/

/-- The paper's proof of `lem:inf-conv-props` (i) along a sequence of positive densities:
if `(p_k, m_k) → (p₀, m₀)` with `m₀ > 0`, then `q^ε(p_k, m_k) → q^ε(p₀, m₀)`. -/
theorem tendsto_minimizer_of_tendsto (hh : SliceHyp h C α β) (hε : 0 < ε) {p₀ : Point d}
    {m₀ : ℝ} (hm₀ : 0 < m₀) {u : ℕ → Point d × ℝ} (hu : Tendsto u atTop (𝓝 (p₀, m₀)))
    (hpos : ∀ k, 0 < (u k).2) :
    Tendsto (fun k => minimizer h α ε (u k).1 (u k).2) atTop
      (𝓝 (minimizer h α ε p₀ m₀)) := by
  set q₀ := minimizer h α ε p₀ m₀ with hq₀
  -- `F(q₀, p_k, m_k) → F(q₀, p₀, m₀)`.
  have hcmp : Tendsto (fun k => objective h α ε (u k).1 (u k).2 q₀) atTop
      (𝓝 (objective h α ε p₀ m₀ q₀)) := tendsto_objective hh hm₀ hu tendsto_const_nhds
  have hmβ : Tendsto (fun k => C * ((u k).2 ^ β + 1)) atTop (𝓝 (C * (m₀ ^ β + 1))) :=
    ((hu.snd_nhds.rpow_const (Or.inl hm₀.ne')).add_const 1).const_mul C
  -- The minimizers are bounded, by coercivity.
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ (hcmp.add hmβ)).bddAbove
  have hqb : ∀ k, minimizer h α ε (u k).1 (u k).2 ∈ Metric.closedBall (0 : Point d) (ε * B) := by
    intro k
    have h1 := objective_lower hh hε (hpos k) (u k).1 (minimizer h α ε (u k).1 (u k).2)
    have h2 := minimizer_spec hh hε (hpos k) (u k).1 q₀
    have h3 := hB (mem_range_self k)
    have h4 : ‖minimizer h α ε (u k).1 (u k).2‖ / ε ≤ B := by linarith
    rw [div_le_iff₀ hε, mul_comm] at h4
    simpa using h4
  -- Every subsequence has a further subsequence converging to `q₀`.
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨q', -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall (fun k => hqb (ns k))
  refine ⟨φ, ?_⟩
  have hu' : Tendsto (fun k => u (ns (φ k))) atTop (𝓝 (p₀, m₀)) :=
    hu.comp (hns.comp hφ.tendsto_atTop)
  -- Passing to the limit in `F(q_k, p_k, m_k) ≤ F(q₀, p_k, m_k)`.
  have hle : objective h α ε p₀ m₀ q' ≤ objective h α ε p₀ m₀ q₀ :=
    le_of_tendsto_of_tendsto' (tendsto_objective hh hm₀ hu' hlim)
      (tendsto_objective hh hm₀ hu' tendsto_const_nhds)
      fun k => minimizer_spec hh hε (hpos _) _ q₀
  -- So `q'` is a minimizer, and by uniqueness `q' = q₀`.
  have hmin : IsMinimizer h α ε p₀ m₀ q' := fun r =>
    hle.trans (minimizer_spec hh hε hm₀ p₀ r)
  rw [hq₀, ← eq_minimizer_of_isMinimizer hh hε hm₀ hmin]
  exact hlim

/-- `lem:inf-conv-props` (i): the minimizer `(p, m) ↦ q^ε(p, m)` is continuous on
`m > 0`. -/
theorem continuousOn_minimizer (hh : SliceHyp h C α β) (hε : 0 < ε) :
    ContinuousOn (fun pm : Point d × ℝ => minimizer h α ε pm.1 pm.2) {pm | 0 < pm.2} := by
  have hopen : IsOpen {pm : Point d × ℝ | 0 < pm.2} := isOpen_lt continuous_const continuous_snd
  refine hopen.continuousOn_iff.2 ?_
  rintro ⟨p₀, m₀⟩ hpm
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro u hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hopen.mem_nhds hpm))
  rw [← tendsto_add_atTop_iff_nat N]
  exact tendsto_minimizer_of_tendsto hh hε hpm ((tendsto_add_atTop_iff_nat N).2 hu)
    fun k => hN _ (Nat.le_add_left N k)

/-! ## The size of the minimizer -/

/-- The bound on the minimizer in the proof of `prop:boundsHepsilon` (paper, lines
1785–1801): `|q^ε|^α ≤ K(p) + ε(Cm^β + 2C)`, by testing the infimum at `q = p` and bounding
the infimand below by (A4.3) and `K(q) ≥ |q|^α`. -/
theorem euclNorm_minimizer_rpow_le (hh : SliceHyp h C α β) (hε : 0 < ε) {m : ℝ} (hm : 0 < m)
    (p : Point d) :
    euclNorm (minimizer h α ε p m) ^ α ≤ kernel α p + ε * (C * m ^ β + 2 * C) := by
  set q := minimizer h α ε p m
  have hup := minimizer_spec hh hε hm p p
  have hz := hh.zero_upper m hm
  have hlo := hh.lower (p - q) m hm
  have hK : euclNorm q ^ α / ε ≤ kernel α q / ε :=
    div_le_div_of_nonneg_right (euclNorm_rpow_le_kernel α q) hε.le
  have h1 : 0 ≤ ‖p - q‖ ^ α / C := div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hh.hC.le
  have h2 : 0 ≤ m ^ β / C := div_nonneg (Real.rpow_nonneg hm.le _) hh.hC.le
  simp only [objective, sub_self] at hup
  have h3 : euclNorm q ^ α / ε ≤ (kernel α p + ε * (C * m ^ β + 2 * C)) / ε := by
    rw [add_div, mul_div_cancel_left₀ _ hε.ne']
    rw [neg_div] at hz
    linarith
  exact (div_le_div_iff_of_pos_right hε).1 h3

/-- The linear form of the bound, for `0 < ε ≤ 1` (paper, (eq:q-epsilon-estimate)):
`|q^ε| ≤ 2^{1/α}|p| + C^{1/α} m^{β/α} + (2C+1)^{1/α}`. -/
theorem euclNorm_minimizer_le (hh : SliceHyp h C α β) (hε : 0 < ε) (hε1 : ε ≤ 1) {m : ℝ}
    (hm : 0 < m) (p : Point d) :
    euclNorm (minimizer h α ε p m)
      ≤ 2 ^ α⁻¹ * euclNorm p + C ^ α⁻¹ * m ^ (β / α) + (2 * C + 1) ^ α⁻¹ := by
  set q := minimizer h α ε p m
  have hα0 : 0 < α := zero_lt_one.trans hh.hα
  have hr : 0 ≤ euclNorm p := euclNorm_nonneg p
  have hrα : 0 ≤ euclNorm p ^ α := Real.rpow_nonneg hr α
  have hmβ : 0 ≤ m ^ β := Real.rpow_nonneg hm.le β
  -- `|p| ≤ 1 + |p|^α`.
  have hp1 : euclNorm p ≤ 1 + euclNorm p ^ α := by
    rcases le_total (euclNorm p) 1 with h1 | h1
    · linarith
    · have := Real.rpow_le_rpow_of_exponent_le h1 hh.hα.le
      rw [Real.rpow_one] at this
      linarith
  have hb := euclNorm_minimizer_rpow_le hh hε hm p
  rw [kernel_def] at hb
  have hεR : ε * (C * m ^ β + 2 * C) ≤ C * m ^ β + 2 * C := by
    have : 0 ≤ C * m ^ β + 2 * C := by nlinarith [hh.hC]
    nlinarith
  have hA : euclNorm q ^ α ≤ 2 * euclNorm p ^ α + (C * m ^ β + (2 * C + 1)) := by linarith
  have hinv0 : 0 ≤ α⁻¹ := inv_nonneg.2 hα0.le
  have hinv1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh.hα.le
  have hCm : 0 ≤ C * m ^ β := mul_nonneg hh.hC.le hmβ
  have h2C : 0 ≤ 2 * C + 1 := by linarith [hh.hC]
  calc euclNorm q = (euclNorm q ^ α) ^ α⁻¹ :=
        (Real.rpow_rpow_inv (euclNorm_nonneg q) hα0.ne').symm
    _ ≤ (2 * euclNorm p ^ α + (C * m ^ β + (2 * C + 1))) ^ α⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (euclNorm_nonneg q) α) hA hinv0
    _ ≤ (2 * euclNorm p ^ α) ^ α⁻¹ + (C * m ^ β + (2 * C + 1)) ^ α⁻¹ :=
        Real.rpow_add_le_add_rpow (by positivity) (by positivity) hinv0 hinv1
    _ ≤ (2 * euclNorm p ^ α) ^ α⁻¹ + ((C * m ^ β) ^ α⁻¹ + (2 * C + 1) ^ α⁻¹) :=
        add_le_add_right (Real.rpow_add_le_add_rpow hCm h2C hinv0 hinv1) _
    _ = 2 ^ α⁻¹ * euclNorm p + C ^ α⁻¹ * m ^ (β / α) + (2 * C + 1) ^ α⁻¹ := by
        rw [Real.mul_rpow (by norm_num) hrα, Real.rpow_rpow_inv hr hα0.ne',
          Real.mul_rpow hh.hC.le hmβ, ← Real.rpow_mul hm.le, div_eq_mul_inv]
        ring

/-! ## The regularized Hamiltonian and its minimizer, for every `x` -/

/-- The regularized Hamiltonian `H^ε(x,p,m)` (paper, (eq:defHdelta)), defined for every `x`
as the infimum over rational `q` (owner's decision of 10 December 2026). -/
noncomputable def regHamiltonian (H : Point d → Point d → ℝ → ℝ) (α ε : ℝ) (x p : Point d)
    (m : ℝ) : ℝ :=
  ratInfConv (H x) α ε p m

/-- The minimizer `q^ε(x,p,m)`, chosen for every `x`. -/
noncomputable def regMinimizer (H : Point d → Point d → ℝ → ℝ) (α ε : ℝ) (x p : Point d)
    (m : ℝ) : Point d :=
  minimizer (H x) α ε p m

section AE

variable {H : Point d → Point d → ℝ → ℝ} {DpH : Point d → Point d → ℝ → Point d}

/-- For a.e. `x`, `q^ε(x,p,m)` minimizes the infimand (paper, lines 1627–1632). -/
theorem ae_regMinimizer_isMinimizer (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂Periodic.cubeMeasure d, ∀ ε, 0 < ε → ∀ p m, 0 < m →
      IsMinimizer (H x) hweak.α ε p m (regMinimizer H hweak.α ε x p m) := by
  filter_upwards [ae_sliceHyp hmon hweak] with x hx ε hε p m hm
  exact minimizer_spec hx hε hm p

/-- For a.e. `x`, the minimizer is unique (paper, line 1632). -/
theorem ae_eq_regMinimizer (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂Periodic.cubeMeasure d, ∀ ε, 0 < ε → ∀ p m q, 0 < m →
      IsMinimizer (H x) hweak.α ε p m q → q = regMinimizer H hweak.α ε x p m := by
  filter_upwards [ae_sliceHyp hmon hweak] with x hx ε hε p m q hm hq
  exact eq_minimizer_of_isMinimizer hx hε hm hq

/-- For a.e. `x`, `H^ε` is the minimum of the infimand, attained at `q^ε`, and equals the
infimum over all `q` (paper, (eq:defHdelta) and (eq:H-epsilon-formula)). -/
theorem ae_regHamiltonian_eq (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂Periodic.cubeMeasure d, ∀ ε, 0 < ε → ∀ p m, 0 < m →
      regHamiltonian H hweak.α ε x p m
          = H x (p - regMinimizer H hweak.α ε x p m) m
            + kernel hweak.α (regMinimizer H hweak.α ε x p m) / ε ∧
        regHamiltonian H hweak.α ε x p m
          = ⨅ q, (H x (p - q) m + kernel hweak.α q / ε) := by
  filter_upwards [ae_sliceHyp hmon hweak] with x hx ε hε p m hm
  exact ratInfConv_eq hx hε hm p

/-- `lem:inf-conv-props` (i): for a.e. `x`, `(p,m) ↦ q^ε(x,p,m)` is continuous on `m > 0`. -/
theorem ae_continuousOn_regMinimizer (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂Periodic.cubeMeasure d, ∀ ε, 0 < ε →
      ContinuousOn (fun pm : Point d × ℝ => regMinimizer H hweak.α ε x pm.1 pm.2)
        {pm | 0 < pm.2} := by
  filter_upwards [ae_sliceHyp hmon hweak] with x hx ε hε
  exact continuousOn_minimizer hx hε

/-- (eq:q-epsilon-estimate): for a.e. `x` and `0 < ε ≤ 1`,
`|q^ε| ≤ 2^{1/α}|p| + C^{1/α} m^{β/α} + (2C+1)^{1/α}`. -/
theorem ae_euclNorm_regMinimizer_le (hmon : HypothesisMonotone H DpH)
    (hweak : HypothesisWeakGrowth H DpH) :
    ∀ᵐ x ∂Periodic.cubeMeasure d, ∀ ε, 0 < ε → ε ≤ 1 → ∀ p m, 0 < m →
      euclNorm (regMinimizer H hweak.α ε x p m)
        ≤ 2 ^ hweak.α⁻¹ * euclNorm p + hweak.C ^ hweak.α⁻¹ * m ^ (hweak.β / hweak.α)
          + (2 * hweak.C + 1) ^ hweak.α⁻¹ := by
  filter_upwards [ae_sliceHyp hmon hweak] with x hx ε hε hε1 p m hm
  exact euclNorm_minimizer_le hx hε hε1 hm p

end AE

end Papers.FerreiraGomesUcer2025.WeakGrowth
