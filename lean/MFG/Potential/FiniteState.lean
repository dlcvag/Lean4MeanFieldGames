/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.FiniteState.Kolmogorov

/-!
# Potential Finite-State Mean-Field Games and Hamiltonian Conservation

This module establishes Group 4 of the finite-state mean-field game library:

* `MFG.Potential.exists_potential_minimizer_and_vi`: existence of a minimizer `m_star` on
  `ProbSimplex ι` for a continuous potential `Φ` together with the first-order simplex variational
  inequality `0 ≤ ∑ i, F m_star i * (ν i - m_star i)`.
* `MFG.Potential.potential_vi_iff_kkt_on_support`: equivalence between the simplex variational
  inequality and the Karush–Kuhn–Tucker active-support conditions with multiplier
  `∑ j, m_star j * F m_star j`.
* `MFG.Potential.hasDerivWithinAt_totalHamiltonian_zero`: vanishing time derivative of the total
  Hamiltonian `(∑ i, m s i * H₀ i (stateDiff (u s) i)) - Φ (m s)` along smooth solutions of
  autonomous potential finite-state MFGs.
* `MFG.Potential.totalHamiltonian_eq_initial`: conservation of the total Hamiltonian on `[0, T]`.

## References

* D. Gomes, *Continuous time finite state space mean field games — a variational approach*,
  49th Annual Allerton Conference (2011), 998–1001.
* D. A. Gomes, J. Mohr, and R. R. Souza, *Discrete time, finite state space mean field games*,
  J. Math. Pures Appl. (9) **93**(2) (2010), §3, pp. 315–316.
* D. A. Gomes, J. Mohr, and R. R. Souza, *Continuous time finite state mean field games*,
  Appl. Math. Optim. **68**(1) (2013), §7, pp. 129–132.
* D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems*,
  SpringerBriefs in Mathematics (2016), §6.7, Proposition 6.14, printed p. 67.
-/

open scoped BigOperators Topology
open Set Filter MFG.FiniteState

namespace MFG.Potential

/-- Existence of a potential minimizer and first-order variational inequality on `ProbSimplex ι`:
every continuous potential `Φ : (ι → ℝ) → ℝ` with directional derivative
`∑ i, F m i * (ν i - m i)` along simplex chords attains its minimum on `ProbSimplex ι` at some
`m_star ∈ ProbSimplex ι` satisfying `0 ≤ ∑ i, F m_star i * (ν i - m_star i)` for all
`ν ∈ ProbSimplex ι`.

Note: On the boundary `{m ∈ ProbSimplex ι | ∃ i, m i = 0}`, the unconstrained Euler–Lagrange
equality `F m_star i = λ` is replaced by the simplex variational inequality; see
`potential_vi_iff_kkt_on_support` for the equivalent support KKT conditions.

Source: Gomes (2011), §II, pp. 998–1000; Gomes, Mohr, and Souza (2013), §7, pp. 129–132. -/
theorem exists_potential_minimizer_and_vi {ι : Type*} [Fintype ι] [Nonempty ι]
    {Φ : (ι → ℝ) → ℝ} {F : (ι → ℝ) → ι → ℝ}
    (hCont : ContinuousOn Φ (ProbSimplex ι))
    (hDiff : ∀ m ∈ ProbSimplex ι, ∀ ν ∈ ProbSimplex ι,
      HasDerivWithinAt (fun s : ℝ => Φ (m + s • (ν - m)))
        (∑ i, F m i * (ν i - m i)) (Icc 0 1) 0) :
    ∃ m_star ∈ ProbSimplex ι,
      IsMinOn Φ (ProbSimplex ι) m_star ∧
      ∀ ν ∈ ProbSimplex ι, 0 ≤ ∑ i, F m_star i * (ν i - m_star i) := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  have hne : (ProbSimplex ι).Nonempty :=
    ⟨Pi.single i₀ (1 : ℝ), ⟨fun j => by by_cases h : j = i₀ <;> simp [h], by simp⟩⟩
  obtain ⟨m_star, hm_star, hmin⟩ :=
    (isCompact_and_convex_probSimplex ι).1.exists_isMinOn hne hCont
  refine ⟨m_star, hm_star, hmin, fun ν hν => ?_⟩
  set g : ℝ → ℝ := fun s => Φ (m_star + s • (ν - m_star))
  set d : ℝ := ∑ i, F m_star i * (ν i - m_star i)
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun s hs => ⟨hs.1.le, hs.2.le⟩
  have hd : HasDerivWithinAt g d (Ioi 0) 0 :=
    (hDiff m_star hm_star ν hν).mono_of_mem_nhdsWithin hmem
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hdiff_set : Ioi (0 : ℝ) \ {0} = Ioi 0 := sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)
  rw [hdiff_set] at hd
  have hslope_nn : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ slope g 0 s := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hchord_eq : m_star + s • (ν - m_star) = (1 - s) • m_star + s • ν := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hchord_mem : m_star + s • (ν - m_star) ∈ ProbSimplex ι := by
      rw [hchord_eq]
      exact (isCompact_and_convex_probSimplex ι).2 hm_star hν
        (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)
    have hg0 : g 0 = Φ m_star := by simp [g]
    have hle : g 0 ≤ g s := hg0.trans_le (hmin hchord_mem)
    simp only [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hs.1).le
  exact ge_of_tendsto hd hslope_nn

/-- Karush–Kuhn–Tucker characterization of the simplex variational inequality: for
`m_star ∈ ProbSimplex ι`, `0 ≤ ∑ i, F m_star i * (ν i - m_star i)` holds for all
`ν ∈ ProbSimplex ι` if and only if `F m_star` equals the Lagrange multiplier
`∑ j, m_star j * F m_star j` on the support `{i | 0 < m_star i}` and is bounded below by
`∑ j, m_star j * F m_star j` on `{i | m_star i = 0}`.

Source: Gomes (2011), §II, p. 999; Gomes, Mohr, and Souza (2010), §3, pp. 315–316; Gomes, Mohr,
and Souza (2013), §7, p. 130. -/
theorem potential_vi_iff_kkt_on_support {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → ι → ℝ} {m_star : ι → ℝ} (hm : m_star ∈ ProbSimplex ι) :
    (∀ ν ∈ ProbSimplex ι, 0 ≤ ∑ i, F m_star i * (ν i - m_star i)) ↔
      ((∀ i, 0 < m_star i → F m_star i = ∑ j, m_star j * F m_star j) ∧
        (∀ i, m_star i = 0 → ∑ j, m_star j * F m_star j ≤ F m_star i)) := by
  classical
  set lam : ℝ := ∑ j, m_star j * F m_star j
  have hpair : ∀ ν : ι → ℝ,
      ∑ i, F m_star i * (ν i - m_star i) = (∑ i, ν i * F m_star i) - lam := by
    intro ν
    simp only [lam, mul_sub, Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  constructor
  · intro hvi
    have hge : ∀ i, lam ≤ F m_star i := by
      intro i
      let eᵢ : ι → ℝ := Pi.single i 1
      have hsingle : eᵢ ∈ ProbSimplex ι :=
        ⟨fun j => by by_cases h : j = i <;> simp [eᵢ, h], by simp [eᵢ]⟩
      have hi := hvi eᵢ hsingle
      rw [hpair] at hi
      have heval : (∑ k, eᵢ k * F m_star k) = F m_star i := by
        simp [eᵢ, Pi.single_apply]
      linarith
    refine ⟨fun i hi_pos => ?_, fun i _ => hge i⟩
    have hsum_zero : ∑ k, m_star k * (F m_star k - lam) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm.2, one_mul]
      exact sub_self lam
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hm.1 k) (sub_nonneg.mpr (hge k))).mp hsum_zero
    have hi_mul := hall i (Finset.mem_univ i)
    have hsub_zero : F m_star i - lam = 0 :=
      (mul_eq_zero.mp hi_mul).resolve_left hi_pos.ne'
    exact sub_eq_zero.mp hsub_zero
  · rintro ⟨hsupp, hzero⟩ ν hν
    have hge : ∀ i, lam ≤ F m_star i := by
      intro i
      rcases eq_or_lt_of_le (hm.1 i) with hi0 | hi_pos
      · exact hzero i hi0.symm
      · exact (hsupp i hi_pos).symm.le
    rw [hpair]
    have hν_ge : lam ≤ ∑ i, ν i * F m_star i := by
      calc lam = (∑ i, ν i) * lam := by rw [hν.2, one_mul]
        _ = ∑ i, ν i * lam := Finset.sum_mul Finset.univ ν lam
        _ ≤ ∑ i, ν i * F m_star i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hge i) (hν.1 i)
    exact sub_nonneg.mpr hν_ge

/-- Zero time derivative of the total Hamiltonian energy
`s ↦ (∑ i, m s i * H₀ i (stateDiff (u s) i)) - Φ (m s)` along any solution `(u, m)` of an
autonomous potential finite-state MFG system on `[0, T]`, where `Q i p` is the negative gradient
of `H₀ i` along `{q | q i = 0}` and `F (m t)` is the gradient of `Φ` along the constant-mass
affine subspace `{μ | ∑ i, μ i = ∑ i, m₀ i}`.

Note: Compared to the scratch statement in `docs/FINITE_STATE_PLAN.md` §3.2 (which assumed
pre-differentiated time-composition hypotheses `hChainH` and `hChainΦ`), this statement assumes the
structural gradient relations `Q_i(p) = -∇H_{0,i}(p)` and `F(m) = ∇Φ(m)` via `HasFDerivWithinAt`
and derives the time derivatives from both ODEs in `IsFiniteStateMFGSolution` via the chain rule.
Restricting the Fréchet derivatives to `{q | q i = 0}` and `{μ | ∑ i, μ i = ∑ i, m₀ i}` allows
Hamiltonians defined solely in off-diagonal difference coordinates as well as simplex potentials
such as Gibbs entropy `Φ(m) = ∑ i, m_i log m_i` with `F_i(m) = log m_i`.

Source: Gomes, Pimentel, and Voskanyan (2016), §6.7, Proposition 6.14 (finite-state counterpart),
printed p. 67; Gomes, Mohr, and Souza (2013), §7, Proposition 7, p. 131. -/
theorem hasDerivWithinAt_totalHamiltonian_zero {ι : Type*} [Fintype ι]
    {H₀ : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ}
    {Φ : (ι → ℝ) → ℝ} {F : (ι → ℝ) → ι → ℝ}
    {m₀ : ι → ℝ} {uT : (ι → ℝ) → ι → ℝ} {T : ℝ} {u m : ℝ → ι → ℝ}
    (hSol : IsFiniteStateMFGSolution
      (fun _ i p μ => H₀ i p - F μ i) (fun _ i p _ => Q i p) m₀ uT T u m)
    (hRow : ∀ j p, ∑ i, Q j p i = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hGradH : ∀ i,
      HasFDerivWithinAt (H₀ i)
        (-∑ j : ι, Q i (stateDiff (u t) i) j •
          ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)
        {q : ι → ℝ | q i = 0} (stateDiff (u t) i))
    (hGradΦ :
      HasFDerivWithinAt Φ
        (∑ i : ι, F (m t) i • ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
        {μ : ι → ℝ | ∑ i, μ i = ∑ i, m₀ i} (m t)) :
    HasDerivWithinAt
      (fun s => (∑ i, m s i * H₀ i (stateDiff (u s) i)) - Φ (m s)) 0 (Icc 0 T) t := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  set uDot : ι → ℝ := fun k => H₀ k (stateDiff (u t) k) - F (m t) k
  set mDot : ι → ℝ := fun i => ∑ j, m t j * Q j (stateDiff (u t) j) i
  have hChainH : ∀ i, HasDerivWithinAt (fun s => H₀ i (stateDiff (u s) i))
      (-∑ j, Q i (stateDiff (u t) i) j * stateDiff uDot i j) (Icc 0 T) t := by
    intro i
    have hdiff_deriv : HasDerivWithinAt (fun s => stateDiff (u s) i)
        (stateDiff uDot i) (Icc 0 T) t :=
      hasDerivWithinAt_pi.mpr fun j => (hSol.2.2.1 t ht j).fun_sub (hSol.2.2.1 t ht i)
    have hmaps_diff : MapsTo (fun s => stateDiff (u s) i) (Icc 0 T) {q : ι → ℝ | q i = 0} :=
      fun s _ => sub_self (u s i)
    have hcomp := (hGradH i).comp_hasDerivWithinAt t hdiff_deriv hmaps_diff
    simpa [Function.comp_def, smul_eq_mul, Finset.sum_neg_distrib] using hcomp
  have hKolm : IsKolmogorovSolution (fun s j i => Q j (stateDiff (u s) j) i) m₀ T m :=
    ⟨hSol.1, hSol.2.2.2⟩
  have hmaps_m : MapsTo m (Icc 0 T) {μ : ι → ℝ | ∑ i, μ i = ∑ i, m₀ i} :=
    fun s hs => kolmogorov_sum_eq_initial hT hKolm (fun _ _ j => hRow j _) hs
  have hm_deriv : HasDerivWithinAt m mDot (Icc 0 T) t :=
    hasDerivWithinAt_pi.mpr fun i => hSol.2.2.2 t ht i
  have hChainΦ : HasDerivWithinAt (fun s => Φ (m s))
      (∑ i, F (m t) i * mDot i) (Icc 0 T) t := by
    have hcomp := hGradΦ.comp_hasDerivWithinAt t hm_deriv hmaps_m
    simpa [Function.comp_def, smul_eq_mul] using hcomp
  have hprod_sum : HasDerivWithinAt (fun s => ∑ i, m s i * H₀ i (stateDiff (u s) i))
      (∑ i, (mDot i * H₀ i (stateDiff (u t) i) +
        m t i * (-∑ j, Q i (stateDiff (u t) i) j * stateDiff uDot i j))) (Icc 0 T) t :=
    HasDerivWithinAt.fun_sum fun i _ => (hSol.2.2.2 t ht i).fun_mul (hChainH i)
  have htot := hprod_sum.fun_sub hChainΦ
  convert htot using 2
  have hgen := sum_mul_rowZero_eq_sum_stateDiff (fun j => hRow j (stateDiff (u t) j)) (m t) uDot
  have hsum_split : ∑ i, (mDot i * H₀ i (stateDiff (u t) i) +
      m t i * (-∑ j, Q i (stateDiff (u t) i) j * stateDiff uDot i j)) =
      (∑ i, mDot i * H₀ i (stateDiff (u t) i)) -
        ∑ j, m t j * ∑ i, Q j (stateDiff (u t) j) i * stateDiff uDot j i := by
    rw [Finset.sum_add_distrib]
    simp_rw [mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rw [hsum_split, ← hgen]
  simp only [mDot, uDot, ← Finset.sum_sub_distrib]
  symm
  calc ∑ i, ((∑ j, m t j * Q j (stateDiff (u t) j) i) * H₀ i (stateDiff (u t) i) -
        (∑ j, m t j * Q j (stateDiff (u t) j) i) *
          (H₀ i (stateDiff (u t) i) - F (m t) i) -
        F (m t) i * ∑ j, m t j * Q j (stateDiff (u t) j) i)
      = ∑ _i : ι, (0 : ℝ) := Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := Finset.sum_const_zero

/-- Conservation of the total Hamiltonian energy
`t ↦ (∑ i, m t i * H₀ i (stateDiff (u t) i)) - Φ (m t)` on `[0, T]` along solutions of an
autonomous potential finite-state MFG system.

Source: Gomes, Pimentel, and Voskanyan (2016), §6.7, Proposition 6.14 (finite-state counterpart),
printed p. 67; Gomes, Mohr, and Souza (2013), §7, Proposition 7, p. 131. -/
theorem totalHamiltonian_eq_initial {ι : Type*} [Fintype ι]
    {H₀ : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ}
    {Φ : (ι → ℝ) → ℝ} {F : (ι → ℝ) → ι → ℝ}
    {m₀ : ι → ℝ} {uT : (ι → ℝ) → ι → ℝ} {T : ℝ} {u m : ℝ → ι → ℝ}
    (hT : 0 ≤ T)
    (hSol : IsFiniteStateMFGSolution
      (fun _ i p μ => H₀ i p - F μ i) (fun _ i p _ => Q i p) m₀ uT T u m)
    (hRow : ∀ j p, ∑ i, Q j p i = 0)
    (hGradH : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      HasFDerivWithinAt (H₀ i)
        (-∑ j : ι, Q i (stateDiff (u s) i) j •
          ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)
        {q : ι → ℝ | q i = 0} (stateDiff (u s) i))
    (hGradΦ : ∀ s ∈ Icc (0 : ℝ) T,
      HasFDerivWithinAt Φ
        (∑ i : ι, F (m s) i • ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)
        {μ : ι → ℝ | ∑ i, μ i = ∑ i, m₀ i} (m s))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (∑ i, m t i * H₀ i (stateDiff (u t) i)) - Φ (m t) =
      (∑ i, m₀ i * H₀ i (stateDiff (u 0) i)) - Φ m₀ := by
  set E : ℝ → ℝ := fun s => (∑ i, m s i * H₀ i (stateDiff (u s) i)) - Φ (m s)
  have hE_deriv : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt E 0 (Icc 0 T) s := fun s hs =>
    hasDerivWithinAt_totalHamiltonian_zero hSol hRow hs (hGradH s hs) (hGradΦ s hs)
  have hE_cont : ContinuousOn E (Icc 0 T) := fun s hs => (hE_deriv s hs).continuousWithinAt
  have hE_int : ∀ s ∈ interior (Icc (0 : ℝ) T),
      HasDerivWithinAt E 0 (interior (Icc 0 T)) s :=
    fun s hs => (hE_deriv s (interior_subset hs)).mono interior_subset
  have hmono : MonotoneOn E (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hE_cont hE_int fun _ _ => le_rfl
  have hanti : AntitoneOn E (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hE_cont hE_int fun _ _ => le_rfl
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have h_eq : E t = E 0 := le_antisymm (hanti h0_mem ht ht.1) (hmono h0_mem ht ht.1)
  simpa [E, hSol.1] using h_eq

end MFG.Potential
