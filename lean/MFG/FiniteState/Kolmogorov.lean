/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.FiniteState.Basic

/-!
# Probability Simplex and Forward Kolmogorov Evolution on Finite State Spaces

This module establishes Group 1 of the finite-state mean-field game library:

* `MFG.FiniteState.isCompact_and_convex_probSimplex`: `ProbSimplex ι` is compact and convex.
* `MFG.FiniteState.markovKernel_pushforward_mem_probSimplex`: discrete-time Markov transition
  kernels preserve `ProbSimplex ι`.
* `MFG.FiniteState.sum_mul_markovRateMatrix_eq_sum_stateDiff`: weak (adjoint) generator identity
  for Markov rate matrices in terms of `stateDiff`.
* `MFG.FiniteState.kolmogorov_sum_eq_initial`: conservation of total mass along forward Kolmogorov
  trajectories.
* `MFG.FiniteState.kolmogorov_nonneg`: preservation of componentwise nonnegativity along forward
  Kolmogorov trajectories driven by Markov rate matrices.
* `MFG.FiniteState.kolmogorov_mem_probSimplex`: invariance of `ProbSimplex ι` along forward
  Kolmogorov trajectories driven by Markov rate matrices.

## References

* D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems*,
  SpringerBriefs in Mathematics (2016), §1.1.2, eq. (1.16), p. 11, and §4.1, Propositions 4.1
  and 4.3, pp. 35–36.
* D. A. Gomes, J. Mohr, and R. R. Souza, *Discrete time, finite state space mean field games*,
  J. Math. Pures Appl. (9) **93**(2) (2010), §2, pp. 310–311.
* D. A. Gomes, J. Mohr, and R. R. Souza, *Continuous time finite state mean field games*,
  Appl. Math. Optim. **68**(1) (2013), §2, pp. 102–105.
-/

open scoped BigOperators Topology
open Set Filter

namespace MFG.FiniteState

/-- The probability simplex `ProbSimplex ι` in `ι → ℝ` is compact and convex.

Source: Gomes, Mohr, and Souza (2010), §2, p. 310; Gomes, Mohr, and Souza (2013), §2, p. 102. -/
theorem isCompact_and_convex_probSimplex (ι : Type*) [Fintype ι] :
    IsCompact (ProbSimplex ι) ∧ Convex ℝ (ProbSimplex ι) := by
  refine ⟨?_, ?_⟩
  · have hsub : ProbSimplex ι ⊆ Set.pi univ fun _ => Icc (0 : ℝ) 1 := fun m hm i _ =>
      ⟨hm.1 i, hm.2 ▸ Finset.single_le_sum (fun j _ => hm.1 j) (Finset.mem_univ i)⟩
    have hcl : IsClosed (ProbSimplex ι) := by
      have heq : ProbSimplex ι = (⋂ i, { m : ι → ℝ | 0 ≤ m i }) ∩
          { m : ι → ℝ | ∑ i, m i = 1 } := by
        ext m
        simp [ProbSimplex]
      rw [heq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
      exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hcl hsub
  · refine fun f hf g hg a b ha hb hab => ⟨fun i => add_nonneg (mul_nonneg ha (hf.1 i))
      (mul_nonneg hb (hg.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hf.2, hg.2, mul_one, hab]

/-- Pushing forward a probability distribution `m ∈ ProbSimplex ι` by a row-stochastic Markov
kernel `P` preserves `ProbSimplex ι`.

Source: Gomes, Mohr, and Souza (2010), §2, eq. (2), p. 311. -/
theorem markovKernel_pushforward_mem_probSimplex {ι : Type*} [Fintype ι]
    {P : ι → ι → ℝ} (hP : IsMarkovKernel P) {m : ι → ℝ} (hm : m ∈ ProbSimplex ι) :
    (fun j => ∑ i, m i * P i j) ∈ ProbSimplex ι := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hm.1 i) ((hP i).1 j), ?_⟩
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (hP _).2, mul_one]
  exact hm.2

/-- For a matrix with zero row sums, pairing the forward drift `i ↦ ∑ j, m j * Q j i` against `φ`
equals the state-difference pairing. -/
lemma sum_mul_rowZero_eq_sum_stateDiff {ι : Type*} [Fintype ι]
    {Q : ι → ι → ℝ} (hRow : ∀ j, ∑ i, Q j i = 0) (m φ : ι → ℝ) :
    ∑ i, (∑ j, m j * Q j i) * φ i =
      ∑ j, m j * ∑ i, Q j i * stateDiff φ j i := by
  have hrhs : ∀ j, ∑ i, Q j i * stateDiff φ j i = ∑ i, Q j i * φ i := by
    intro j
    simp only [stateDiff, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hRow j,
      zero_mul, sub_zero]
  simp_rw [hrhs, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_assoc (m j) (Q j i) (φ i)

/-- Adjoint (weak) generator identity for a Markov rate matrix: pairing the forward Kolmogorov
drift `i ↦ ∑ j, m j * Q j i` against any test vector `φ : ι → ℝ` equals the state-difference
pairing `∑ j, m j * ∑ i, Q j i * (φ i - φ j)`.

Source: Gomes, Mohr, and Souza (2013), §2, p. 104 (finite-state counterpart of Gomes, Pimentel,
and Voskanyan 2016, §1.1.2, Proposition 1.2, printed p. 11). -/
theorem sum_mul_markovRateMatrix_eq_sum_stateDiff {ι : Type*} [Fintype ι]
    {Q : ι → ι → ℝ} (hQ : IsMarkovRateMatrix Q) (m φ : ι → ℝ) :
    ∑ i, (∑ j, m j * Q j i) * φ i =
      ∑ j, m j * ∑ i, Q j i * stateDiff φ j i :=
  sum_mul_rowZero_eq_sum_stateDiff hQ.2 m φ

/-- Conservation of total mass along solutions of the forward Kolmogorov ODE when all rows of `Q t`
sum to zero.

Source: Gomes, Pimentel, and Voskanyan (2016), §4.1, Proposition 4.1 (finite-state counterpart),
printed p. 35; Gomes, Mohr, and Souza (2013), §2, p. 102. -/
theorem kolmogorov_sum_eq_initial {ι : Type*} [Fintype ι]
    {Q : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ} {T : ℝ} {m : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hSol : IsKolmogorovSolution Q m₀ T m)
    (hRow : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, ∑ i, Q t j i = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∑ i, m t i = ∑ i, m₀ i := by
  set S : ℝ → ℝ := fun s => ∑ i, m s i
  have hS_deriv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt S 0 (Icc 0 T) s := by
    intro s hs
    have hsum : HasDerivWithinAt S (∑ i, ∑ j, m s j * Q s j i) (Icc 0 T) s :=
      HasDerivWithinAt.fun_sum fun i _ => hSol.2 s hs i
    have hzero : (∑ i, ∑ j, m s j * Q s j i) = 0 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hRow s hs, mul_zero, Finset.sum_const_zero]
    rwa [hzero] at hsum
  have hS_cont : ContinuousOn S (Icc 0 T) := fun s hs => (hS_deriv s hs).continuousWithinAt
  have hS_int : ∀ s ∈ interior (Icc (0 : ℝ) T),
      HasDerivWithinAt S 0 (interior (Icc 0 T)) s :=
    fun s hs => (hS_deriv s (interior_subset hs)).mono interior_subset
  have hmono : MonotoneOn S (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hS_cont hS_int fun _ _ => le_rfl
  have hanti : AntitoneOn S (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hS_cont hS_int fun _ _ => le_rfl
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have h_eq : S t = S 0 := le_antisymm (hanti h0_mem ht ht.1) (hmono h0_mem ht ht.1)
  simpa [S, hSol.1] using h_eq

private lemma hasDerivWithinAt_min_zero_Ioi {f : ℝ → ℝ} {t₀ d : ℝ}
    (hf : HasDerivWithinAt f d (Ioi t₀) t₀) :
    HasDerivWithinAt (fun s => min (f s) 0)
      (if f t₀ < 0 then d else if f t₀ = 0 then min d 0 else 0) (Ioi t₀) t₀ := by
  rcases lt_trichotomy (f t₀) 0 with hneg | hzero | hpos
  · simp only [hneg, ↓reduceIte]
    have hev : (fun s => min (f s) 0) =ᶠ[𝓝[>] t₀] f := by
      filter_upwards [hf.continuousWithinAt.eventually (gt_mem_nhds hneg)] with s hs
      exact min_eq_left hs.le
    exact hf.congr_of_eventuallyEq hev (min_eq_left hneg.le)
  · simp only [hzero, lt_irrefl, ↓reduceIte]
    rw [hasDerivWithinAt_iff_tendsto_slope] at hf ⊢
    have hdiff : Ioi t₀ \ {t₀} = Ioi t₀ := sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)
    rw [hdiff] at hf ⊢
    have hcomp : Tendsto (fun s => min (slope f t₀ s) 0) (𝓝[>] t₀) (𝓝 (min d 0)) :=
      ((continuous_id.min continuous_const).continuousAt.tendsto).comp hf
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t₀ < s)
    simp only [slope_def_field, hzero, min_self, sub_zero, div_eq_inv_mul]
    rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr (sub_pos.mpr hs).le), mul_zero]
  · have hnotlt : ¬ f t₀ < 0 := not_lt.mpr hpos.le
    have hne : f t₀ ≠ 0 := hpos.ne'
    simp only [hnotlt, hne, ↓reduceIte]
    have hev : (fun s => min (f s) 0) =ᶠ[𝓝[>] t₀] fun _ => 0 := by
      filter_upwards [hf.continuousWithinAt.eventually (lt_mem_nhds hpos)] with s hs
      exact min_eq_right hs.le
    exact (hasDerivWithinAt_const t₀ (Ioi t₀) (0 : ℝ)).congr_of_eventuallyEq hev
      (min_eq_right hpos.le)

/-- Preservation of componentwise nonnegativity along solutions of the forward Kolmogorov ODE
driven by Markov rate matrices (`Q t j i ≥ 0` for `j ≠ i` and `∑ i, Q t j i = 0`).

Source: Gomes, Pimentel, and Voskanyan (2016), §4.1, Proposition 4.3 (finite-state counterpart),
printed p. 36; Gomes, Mohr, and Souza (2013), §2, p. 102. -/
theorem kolmogorov_nonneg {ι : Type*} [Fintype ι]
    {Q : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ} {T : ℝ} {m : ℝ → ι → ℝ}
    (_hT : 0 ≤ T)
    (hm₀ : ∀ i, 0 ≤ m₀ i)
    (hSol : IsKolmogorovSolution Q m₀ T m)
    (hQ : ∀ t ∈ Icc (0 : ℝ) T, IsMarkovRateMatrix (Q t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ i, 0 ≤ m t i := by
  classical
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · intro i
    simpa [hSol.1] using hm₀ i
  set g : ℝ → ℝ := fun s => ∑ i : ι, min (m s i) 0
  have hg_nonpos : ∀ s, g s ≤ 0 := fun s => Finset.sum_nonpos fun i _ => min_le_right _ _
  suffices hge : 0 ≤ g t by
    have hg0 : g t = 0 := le_antisymm (hg_nonpos t) hge
    have hneg_zero : ∑ i : ι, -min (m t i) 0 = 0 := by
      rw [Finset.sum_neg_distrib]
      change -g t = 0
      rw [hg0, neg_zero]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      neg_nonneg.mpr (min_le_right (m t i) 0)).mp hneg_zero
    intro i
    have hmin0 : min (m t i) 0 = 0 := neg_eq_zero.mp (hall i (Finset.mem_univ i))
    exact min_eq_right_iff.mp hmin0
  by_contra hlt
  have hgt_neg : g t < 0 := lt_of_not_ge hlt
  set δ : ℝ := -g t / (2 * t)
  have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hgt_neg) (mul_pos two_pos ht_pos)
  set S : Set ℝ := { s ∈ Icc (0 : ℝ) t | -δ * s ≤ g s }
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, ht_pos.le⟩, ?_⟩
    simp [g, hSol.1, fun i => min_eq_right (hm₀ i)]
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S := bddAbove_Icc.mono fun _ hs => hs.1
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    have hm_cont : ContinuousOn (fun s => m s i) (Icc 0 t) := fun s hs =>
      (hSol.2 s ⟨hs.1, hs.2.trans ht.2⟩ i).continuousWithinAt.mono (Icc_subset_Icc_right ht.2)
    exact ContinuousOn.inf hm_cont continuousOn_const
  have hS_closed : IsClosed S :=
    isClosed_Icc.isClosed_le (continuousOn_const.mul continuousOn_id) hg_cont
  set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_ne_t : t₀ ≠ t := by
    intro heq
    have hle : -δ * t ≤ g t := heq ▸ ht₀_mem.2
    have hhalf : -δ * t = g t / 2 := by
      simp only [δ]
      field_simp [ht_pos.ne']
    linarith
  have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_mem.1.2 ht₀_ne_t
  have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) T := ⟨ht₀_mem.1.1, ht₀_lt.le.trans ht.2⟩
  set v : ι → ℝ := fun i => ∑ j, m t₀ j * Q t₀ j i
  set w : ι → ℝ := fun i => if m t₀ i < 0 then v i else if m t₀ i = 0 then min (v i) 0 else 0
  have hm_right : ∀ i, HasDerivWithinAt (fun s => m s i) (v i) (Ioi t₀) t₀ := by
    intro i
    have hmem : Icc (0 : ℝ) T ∈ 𝓝[>] t₀ :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT (ht₀_lt.trans_le ht.2)) fun s hs =>
        ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩
    exact (hSol.2 t₀ ht₀_Icc i).mono_of_mem_nhdsWithin hmem
  have hg_right : HasDerivWithinAt g (∑ i, w i) (Ioi t₀) t₀ :=
    HasDerivWithinAt.fun_sum fun i _ => hasDerivWithinAt_min_zero_Ioi (hm_right i)
  set J : Finset ι := Finset.univ.filter fun i => m t₀ i < 0 ∨ (m t₀ i = 0 ∧ v i < 0)
  have hw_eq : ∀ i, w i = if i ∈ J then v i else 0 := by
    intro i
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, w]
    rcases lt_trichotomy (m t₀ i) 0 with hneg | hzero | hpos
    · simp [hneg]
    · by_cases hv : v i < 0
      · simp [hzero, hv, min_eq_left hv.le]
      · simp [hzero, hv, min_eq_right (not_lt.mp hv)]
    · have hnotlt : ¬ m t₀ i < 0 := not_lt.mpr hpos.le
      simp [hnotlt, hpos.ne']
  have hw_nonneg : 0 ≤ ∑ i, w i := by
    have hsumJ : ∑ i, w i = ∑ i ∈ J, v i := by
      simp_rw [hw_eq]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_univ_mem]
    rw [hsumJ]
    have hswap : ∑ i ∈ J, v i = ∑ j : ι, m t₀ j * ∑ i ∈ J, Q t₀ j i := by
      simp only [v]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum J (fun i => Q t₀ j i) (m t₀ j)).symm
    rw [hswap]
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hj : j ∈ J
    · have hmj_nonpos : m t₀ j ≤ 0 := by
        rcases (Finset.mem_filter.mp hj).2 with hneg | ⟨hzero, _⟩
        · exact hneg.le
        · exact hzero.le
      have hQJ_nonpos : ∑ i ∈ J, Q t₀ j i ≤ 0 := by
        have hsplit := Finset.sum_add_sum_compl J (fun i => Q t₀ j i)
        rw [(hQ t₀ ht₀_Icc).2 j] at hsplit
        have hcompl_nonneg : 0 ≤ ∑ i ∈ Jᶜ, Q t₀ j i := by
          refine Finset.sum_nonneg fun i hi => ?_
          have hij : j ≠ i := fun heq => (Finset.mem_compl.mp hi) (heq ▸ hj)
          exact (hQ t₀ ht₀_Icc).1 j i hij
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos hmj_nonpos hQJ_nonpos
    · have hmj_nonneg : 0 ≤ m t₀ j := by
        by_contra hneg
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inl (lt_of_not_ge hneg)⟩)
      have hQJ_nonneg : 0 ≤ ∑ i ∈ J, Q t₀ j i := by
        refine Finset.sum_nonneg fun i hi => ?_
        have hij : j ≠ i := fun heq => hj (heq ▸ hi)
        exact (hQ t₀ ht₀_Icc).1 j i hij
      exact mul_nonneg hmj_nonneg hQJ_nonneg
  have hpert : HasDerivWithinAt (fun s => g s + δ * s) ((∑ i, w i) + δ) (Ioi t₀) t₀ := by
    simpa only [id_eq, mul_one] using
      hg_right.fun_add ((hasDerivWithinAt_id t₀ (Ioi t₀)).const_mul δ)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hpert
  have hdiff : Ioi t₀ \ {t₀} = Ioi t₀ := sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)
  rw [hdiff] at hpert
  have hd_pos : 0 < (∑ i, w i) + δ := add_pos_of_nonneg_of_pos hw_nonneg hδ_pos
  have hev := (hpert.eventually (lt_mem_nhds hd_pos)).and (Ioo_mem_nhdsGT ht₀_lt)
  obtain ⟨s₁, hs₁_slope, hs₁_Ioo⟩ := (nhdsWithin_Ioi_neBot le_rfl).nonempty_of_mem hev
  simp only [slope_def_field] at hs₁_slope
  have hnum_pos : 0 < (g s₁ + δ * s₁) - (g t₀ + δ * t₀) :=
    (div_pos_iff_of_pos_right (sub_pos.mpr hs₁_Ioo.1)).mp hs₁_slope
  have hs₁_mem : s₁ ∈ S :=
    ⟨⟨ht₀_mem.1.1.trans hs₁_Ioo.1.le, hs₁_Ioo.2.le⟩, by linarith [ht₀_mem.2]⟩
  exact absurd (le_csSup hS_bdd hs₁_mem) (not_le.mpr hs₁_Ioo.1)

/-- Invariance of `ProbSimplex ι` along solutions of the forward Kolmogorov ODE driven by Markov
rate matrices.

Note: Unlike the scratch signature in `docs/FINITE_STATE_PLAN.md` §3.2 (which assumed componentwise
nonnegativity `hNonneg` on `[0, T]`), this theorem deduces nonnegativity directly from
`m₀ ∈ ProbSimplex ι` and `IsMarkovRateMatrix (Q t)` via `kolmogorov_nonneg`, matching Propositions
4.1 and 4.3 of Gomes, Pimentel, and Voskanyan (2016), printed pp. 35–36.

Source: Gomes, Pimentel, and Voskanyan (2016), §4.1, Propositions 4.1 and 4.3 (finite-state
counterparts), printed pp. 35–36; Gomes, Mohr, and Souza (2013), §2, p. 102. -/
theorem kolmogorov_mem_probSimplex {ι : Type*} [Fintype ι]
    {Q : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ} {T : ℝ} {m : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hm₀ : m₀ ∈ ProbSimplex ι)
    (hSol : IsKolmogorovSolution Q m₀ T m)
    (hQ : ∀ t ∈ Icc (0 : ℝ) T, IsMarkovRateMatrix (Q t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    m t ∈ ProbSimplex ι :=
  ⟨kolmogorov_nonneg hT hm₀.1 hSol hQ ht,
    (kolmogorov_sum_eq_initial hT hSol (fun s hs => (hQ s hs).2) ht).trans hm₀.2⟩

end MFG.FiniteState
