/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.JoinedDual

/-!
# Strong recovery of a minimizer, `cor:strong_grad` (packet P10, paper 2012–2038)

Record: `docs/proposals/GR-EXISTENCE-MFG.md`. No new definition.

For a minimizer `d` of `𝒦`, the recovery sequence `(v_k, S_k)` of `joined_recovery` (the sequence
`(v^n, α^n)` of `lem:regularization`) satisfies the strong convergences of the paper
(`v_k → v` in `L¹`, `∇v_k → ∇v` in `L^r`, `S_k → α` in `L^{q'}`), and, because `d` is a minimizer,

* `𝓘(v_k) → min 𝒦` (the sequence is minimizing, 2019), and
* `∫ v_k(0) m₀ → ∫ u₀ m₀`: the paper's two inequalities `liminf` (1775) and `limsup` (2021–2027).
  Here the `limsup` is obtained from the minimality (squeeze of the values: the lower bound
  `inf 𝓘 = 𝒦(d)` against the convergence of the bulk and lateral terms), and the `liminf` from
  `initial_liminf`.

The claim `v(T) = u_T` of the corollary is **not** proved here; see
`docs/proposals/GR-EXISTENCE-MFG.md`, section 0: the passage 2028–2036 is equivalent to its
conclusion, and `d.terminal : uEnd ≤ uT` is all that is established here. The equality is obtained
for some minimizer by `exists_relaxed_minimizer_terminal_eq` (`TerminalBarrierMin.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

section StrongRecovery

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **Strong recovery of a minimizer** (`cor:strong_grad`, 2012–2027, without the terminal
claim): for a minimizer `d` of `𝒦` the recovery sequence has the strong convergences, is
minimizing, and the initial traces converge against the weight `m₀`. -/
theorem strong_recovery (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) (hBH : BoundaryHolder a b T H uT q r)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    (hmin : relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d : ℝ) : EReal)) :
    ∃ (v : ℕ → C1Cyl a b T) (S : ℕ → SpaceTime N → ℝ),
      (∀ k, v k ∈ termSet a b T uT) ∧
      (∀ k, ∀ z ∈ cylinder a b T, -((v k).dt z) + H z.2 ((v k).grad z) ≤ S k z) ∧
      (∀ k, MemLp (S k) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)) ∧
      Tendsto (fun k => eLpNorm (fun z => S k z - d.α z) (ENNReal.ofReal (conjExp q))
        (cylMeasure a b T)) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fun z => (v k).val z - d.v z) 1 (cylMeasure a b T)) atTop
        (𝓝 0) ∧
      (∀ i, Tendsto (fun k => eLpNorm (fun z => (v k).grad z i - d.g z i)
        (ENNReal.ofReal r) (cylMeasure a b T)) atTop (𝓝 0)) ∧
      Tendsto (fun k => ∫ z, j z * (v k).val z ∂(lateralMeasure a b T)) atTop
        (𝓝 (∫ z, j z * d.uLat z ∂(lateralMeasure a b T))) ∧
      Tendsto (fun k => ∫ x, (v k).val (0, x) * m0 x ∂(boxMeasure a b)) atTop
        (𝓝 (∫ x, d.u0 x * m0 x ∂(boxMeasure a b))) ∧
      Tendsto (fun k => primalI f H m0 j (v k)) atTop (𝓝 (relaxedK a b T f m0 j d)) := by
  classical
  obtain ⟨v, S, hvT, hvineq, hSmem, hS1, -, hv1, hvr, hlat, h0⟩ :=
    joined_recovery hp hpos hHe hHold hBH hd
  have hbulk := tendsto_integral_Fstar hp hSmem hd.alpha_mem hS1
  have hbulk_le : ∀ n, (∫ z, Fstar f z.1 z.2 (-((v n).dt z) + H z.2 ((v n).grad z))
      ∂(cylMeasure a b T)) ≤ ∫ z, Fstar f z.1 z.2 (S n z) ∂(cylMeasure a b T) := by
    intro n
    refine integral_mono_ae (GG_Aop_eq hp (v n)).1 (integrable_Fstar_comp hp (hSmem n)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
    exact Fstar_monotone hp (Ioo_subset_Icc_self hz.1) hz.2 (hvineq n z hz)
  -- the lower bound `𝒦(d) ≤ 𝓘(v_k)`
  have hheq := relaxedValue_eq_primalValue_of_boundaryHolder hp hpos hHe hHold hBH
  have hlow : ∀ n, relaxedK a b T f m0 j d ≤ primalI f H m0 j (v n) := by
    intro n
    have h1 : primalValue a b T f H m0 j uT ≤ ((primalI f H m0 j (v n) : ℝ) : EReal) := by
      unfold primalValue
      refine (iInf_le _ (v n)).trans ?_
      rw [ite_eq_left (hvT n)]
    rw [← hheq, hmin] at h1
    exact_mod_cast h1
  set Ik : ℕ → ℝ := fun n => ∫ x, (v n).val (0, x) * m0 x ∂(boxMeasure a b) with hIk
  set I0 : ℝ := ∫ x, d.u0 x * m0 x ∂(boxMeasure a b) with hI0
  set Jk : ℕ → ℝ := fun n => ∫ z, j z * (v n).val z ∂(lateralMeasure a b T) with hJk
  set J0 : ℝ := ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) with hJ0
  set Bk : ℕ → ℝ := fun n => ∫ z, Fstar f z.1 z.2 (S n z) ∂(cylMeasure a b T) with hBk
  set B0 : ℝ := ∫ z, Fstar f z.1 z.2 (d.α z) ∂(cylMeasure a b T) with hB0
  have hK : relaxedK a b T f m0 j d = B0 - I0 - J0 := rfl
  -- upper bound on the initial term from minimality
  have hup : ∀ n, Ik n ≤ Bk n - Jk n - relaxedK a b T f m0 j d := by
    intro n
    have h1 := hlow n
    have h2 := hbulk_le n
    unfold primalI at h1
    simp only [hIk, hJk, hBk]
    linarith
  have hlim_up : Tendsto (fun n => Bk n - Jk n - relaxedK a b T f m0 j d) atTop (𝓝 I0) := by
    have := (hbulk.sub hlat).sub (tendsto_const_nhds (x := relaxedK a b T f m0 j d))
    convert this using 2
    rw [hK]; ring
  have hI : Tendsto Ik atTop (𝓝 I0) := by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · have := h0 ((I0 - c) / 2) (by linarith)
      filter_upwards [this] with n hn
      simp only [hIk]; linarith
    · exact (hlim_up.eventually (gt_mem_nhds hc)).mono fun n hn => lt_of_le_of_lt (hup n) hn
  refine ⟨v, S, hvT, hvineq, hSmem, hS1, hv1, hvr, hlat, hI, ?_⟩
  -- minimizing
  have hup2 : Tendsto (fun n => Bk n - Ik n - Jk n) atTop (𝓝 (relaxedK a b T f m0 j d)) := by
    have := (hbulk.sub hI).sub hlat
    rwa [← hK] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup2 hlow ?_
  intro n
  have h2 := hbulk_le n
  unfold primalI
  simp only [hIk, hJk, hBk]
  linarith

end StrongRecovery

end GomesRicciardiChallenge
end
