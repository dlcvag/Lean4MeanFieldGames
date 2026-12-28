/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityCompetitorBounds

/-!
# The action density is bounded above where the density is bounded below and the flux is bounded

Record: `docs/proposals/GR-DUALITY-3.md`, section 2. If `Cd⁻¹ ≤ m ≤ M` and `|w_i| ≤ W`
then `F(m) + m L(w/m) ≤ K` with `K` depending on the growth constants of `F` and `H^*`
(`Fprim_growth`, `Hstar_growth_bddAbove`). This is where the **lower bound `m₀ ≥ 1/Cd`** of
`HypothesisPositive` enters: it makes `|w/m| ≤ Cd W` bounded.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function AnalysisBase.Convex Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

theorem vnorm_le_of_abs_le {p : Point N} {B : ℝ} (hB : 0 ≤ B) (hp : ∀ i, |p i| ≤ B) :
    vnorm p ≤ Real.sqrt (N * B ^ 2) := by
  unfold vnorm
  refine Real.sqrt_le_sqrt ?_
  have : p ⬝ p = ∑ i, p i * p i := rfl
  rw [this]
  calc ∑ i, p i * p i ≤ ∑ _i : Fin N, B ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := hp i
        nlinarith [abs_nonneg (p i), sq_abs (p i)]
    _ = N * B ^ 2 := by simp

theorem actionDens_upper (hp : Hypothesis a b T H Hp f m0 j uT q r C) {Cd M W : ℝ}
    (hCd : 0 < Cd) (hW : 0 ≤ W) :
    ∃ K : ℝ, ∀ z ∈ cylinder a b T, ∀ (μ : ℝ) (w : Point N), Cd⁻¹ ≤ μ → μ ≤ M →
      (∀ i, |w i| ≤ W) → actionDens f H z μ w ≤ (K : EReal) := by
  obtain ⟨K1, hK1, hK1b⟩ := Fprim_growth hp
  obtain ⟨K2, hK2, hK2b⟩ := Hstar_growth_bddAbove hp
  set Bv := Real.sqrt (N * (Cd * W) ^ 2) with hBv
  have hq : 0 ≤ q := by linarith [hp.q_gt]
  have hρ : 0 ≤ conjExp r := (conjExp_pos hp.r_gt).le
  refine ⟨K1 * (|M| ^ q + 1) + |M| * (K2 * (Bv ^ conjExp r + 1)), ?_⟩
  intro z hz μ w hμ0 hμ1 hw
  have hμpos : 0 < μ := lt_of_lt_of_le (inv_pos.2 hCd) hμ0
  have ht : z.1 ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hz.1
  have hx : z.2 ∈ boxOpen a b := hz.2
  unfold actionDens
  rw [perspective_of_pos _ hμpos, ← EReal.coe_add, EReal.coe_le_coe_iff]
  -- the `F` part
  have hF : Fprim f z.1 z.2 μ ≤ K1 * (|M| ^ q + 1) := by
    have h1 := ((hK1b z.1 ht z.2 hx).2 μ hμpos.le).2.2
    have h2 : μ ^ q ≤ |M| ^ q :=
      Real.rpow_le_rpow hμpos.le (hμ1.trans (le_abs_self M)) hq
    nlinarith
  -- the `L` part
  have hmu : μ ≤ |M| := hμ1.trans (le_abs_self M)
  have hp1 : ∀ i, |(-(μ⁻¹ • w)) i| ≤ Cd * W := by
    intro i
    have : μ⁻¹ ≤ Cd := by
      rw [inv_le_comm₀ hμpos hCd]; exact hμ0
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, abs_neg, abs_mul]
    rw [abs_of_pos (inv_pos.2 hμpos)]
    exact mul_le_mul this (hw i) (abs_nonneg _) hCd.le
  have hv : vnorm (-(μ⁻¹ • w)) ≤ Bv := vnorm_le_of_abs_le (mul_nonneg hCd.le hW) hp1
  have hL : LagE H z.2 (μ⁻¹ • toE w) ≤ K2 * (Bv ^ conjExp r + 1) := by
    unfold LagE
    have hof : WithLp.ofLp (μ⁻¹ • toE w) = μ⁻¹ • w := by simp [toE]
    rw [hof]
    refine ((hK2b z.2 hx _).2.2).trans ?_
    have : vnorm (-(μ⁻¹ • w)) ^ conjExp r ≤ Bv ^ conjExp r :=
      Real.rpow_le_rpow (Real.sqrt_nonneg _) hv hρ
    nlinarith
  have hKb : 0 ≤ K2 * (Bv ^ conjExp r + 1) := by
    have : 0 ≤ Bv ^ conjExp r := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    positivity
  have hML : μ * LagE H z.2 (μ⁻¹ • toE w) ≤ |M| * (K2 * (Bv ^ conjExp r + 1)) := by
    calc μ * LagE H z.2 (μ⁻¹ • toE w) ≤ μ * (K2 * (Bv ^ conjExp r + 1)) :=
          mul_le_mul_of_nonneg_left hL hμpos.le
      _ ≤ |M| * (K2 * (Bv ^ conjExp r + 1)) := mul_le_mul_of_nonneg_right hmu hKb
  linarith

end GomesRicciardiChallenge
end
