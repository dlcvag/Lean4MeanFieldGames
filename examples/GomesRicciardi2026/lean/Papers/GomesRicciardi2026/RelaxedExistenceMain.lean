/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceLateral

/-!
# Existence of a minimizer of the relaxed problem (packet P9, `pro:ex_relax`, paper 1846–1999)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

`exists_relaxed_minimizer`: under `Hypothesis`, `HypothesisPositive`, the tacit `HypothesisEven`
and `HypothesisHolder` (used only through the relaxation theorem) and the two named conditions
`BoundaryHolder` (the `s = 0` instance of the one-sided Hölder estimate, used for the relaxation
theorem and for the initial term, E13) and `LateralHolder` (the lateral positive part, used in the
a priori bound `smooth_bounds`), both now proved (`boundaryHolder`, `lateralHolder`; see
`exists_relaxed_minimizer_unconditional` in `LateralHolderCorollaries.lean` for the statement
without them), there is a pair `(v̄, ᾱ) ∈ 𝒦` (with the traces of the BV
structure) with `𝒦(v̄, ᾱ) = inf 𝒦 = inf 𝓘`.

The steps are the paper's: minimizing sequence of smooth pairs (E1) and the bounds (E3–E9),
compactness (E10, `weak_limits`), membership of the limit in `𝒦` (E11, `limit_admissible`),
lower semicontinuity of the bulk term (E12, `Fstar_lsc_limit`), the initial term (E13,
`initial_limsup`), the lateral term (E14, `lateral_limit`, by the paper's route through the
Sobolev embedding and the reflexive space `L^s(0,T; W^{1,s}(Ω))`), and the conclusion (E15).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section Main

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C Cd : ℝ}

/-- The inflow `j` is bounded and measurable for the lateral measure. -/
theorem memLp_top_lateral (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) : MemLp j ⊤ (lateralMeasure a b T) := by
  have hab := hp.box_nondeg
  have hjm : AEStronglyMeasurable j (lateralMeasure a b T) := by
    have h := hp.j_continuous.aestronglyMeasurable (μ := lateralMeasure a b T)
      (measurableSet_lateralSet a b T)
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_lateralSet a b T (fun i => (hab i).le))] at h
  refine MemLp.of_bound hjm Cd ?_
  filter_upwards [ae_lateralSet a b T (fun i => (hab i).le)] with z hz
  obtain ⟨h1, h2⟩ := hpos.j_bounds z hz
  rw [Real.norm_of_nonneg (le_trans (by have := hpos.C_pos; positivity) h1)]
  exact h2

/-- **Existence of a minimizer of the relaxed problem** (`pro:ex_relax`), box of dimension
`n + 1`. -/
theorem exists_relaxed_minimizer_succ (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) (hBH : BoundaryHolder a b T H uT q r)
    (hLH : LateralHolder a b T H uT q) :
    ∃ (V : ℝ) (d : RelaxedData (n + 1)), d.IsAdmissible a b T H uT q r ∧
      relaxedK a b T f m0 j d = V ∧ relaxedValue a b T f H m0 j uT q r = (V : EReal) ∧
      primalValue a b T f H m0 j uT = (V : EReal) := by
  classical
  have hr := hp.r_gt
  have hq' := one_lt_conjExp hp.q_gt
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (conjExp q)) := ⟨ENNReal.one_le_ofReal.2 hq'.le⟩
  obtain ⟨V, hrel, hprim, -, v, hv, hvle⟩ := exists_minimizing_smooth hp hpos hHe hHold hBH
  have hE : ∀ k, primalI f H m0 j (v k) ≤ V + 1 := fun k => by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith [hvle k]
  obtain ⟨φ, vb, g, τ, v0, vEnd, vLat, G, A, hφ, hbv, hL1, hgw, hterm, hGg, hGw, hAw⟩ :=
    weak_limits hp hpos hLH (V + 1) hv hE
  have hw : ∀ m, v (φ m) ∈ termSet a b T uT := fun m => hv (φ m)
  have hEw : ∀ m, primalI f H m0 j (v (φ m)) ≤ V + 1 := fun m => hE (φ m)
  have hadm := limit_admissible hp (w := fun m => v (φ m)) hw hbv hL1 hterm hGg hGw hAw
  obtain ⟨ψ, hψ, hlat⟩ := lateral_limit hp hpos hLH (V + 1) (w := fun m => v (φ m)) hw hEw
    (memLp_top_lateral hp hpos) hbv hL1 hgw
  obtain ⟨K1, hK1⟩ := smooth_bounds hp hpos hLH (V + 1)
  set d : RelaxedData (n + 1) :=
    { v := vb, α := ⇑A, g := g, τ := τ, u0 := v0, uEnd := vEnd, uLat := vLat } with hd
  have hKle : relaxedK a b T f m0 j d ≤ V := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hI := initial_limsup hp hpos hBH (w := fun m => v (φ (ψ m))) (fun m => hw _)
      (K1 := max K1 0) (le_max_right _ _)
      (fun m => ((hK1 (v (φ (ψ m))) (hw _) (hEw _)).1).trans (le_max_left _ _)) hbv
      (hL1.comp hψ.tendsto_atTop) hδ
    set ck : ℕ → ℝ := fun m => V + 1 / (((φ (ψ m) : ℕ) : ℝ) + 1) +
      ((∫ x, v0 x * m0 x ∂(boxMeasure a b)) + δ) +
      ∫ z, j z * (v (φ (ψ m))).val z ∂(lateralMeasure a b T) with hck
    have hcklim : Tendsto ck atTop (𝓝 (V + 0 + ((∫ x, v0 x * m0 x ∂(boxMeasure a b)) + δ) +
        ∫ z, j z * vLat z ∂(lateralMeasure a b T))) := by
      have h1 : Tendsto (fun m => 1 / (((φ (ψ m) : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp ((hφ.comp hψ).tendsto_atTop)
      exact ((tendsto_const_nhds.add h1).add tendsto_const_nhds).add hlat
    have hFl := Fstar_lsc_limit hp (S := fun m => clipSrc f H (v (φ (ψ m))))
      (fun m => clipSrc_memLp hp _) (A := A) (fun ℓ => (hAw ℓ).comp hψ.tendsto_atTop)
      (c := ck) (c0 := V + 0 + ((∫ x, v0 x * m0 x ∂(boxMeasure a b)) + δ) +
        ∫ z, j z * vLat z ∂(lateralMeasure a b T))
      (hI.mono fun m hm => by
        have h1 := hvle (φ (ψ m))
        have h2 := integral_Fstar_clip hp (v (φ (ψ m)))
        unfold primalI at h1
        simp only [hck]
        have h3 : 1 / (((φ (ψ m) : ℕ) : ℝ) + 1) = 1 / (((φ (ψ m) : ℕ) : ℝ) + 1) := rfl
        rw [h2]
        linarith) hcklim
    change (∫ z, Fstar f z.1 z.2 (A z) ∂(cylMeasure a b T)) - (∫ x, v0 x * m0 x ∂(boxMeasure a b)) -
      ∫ z, j z * vLat z ∂(lateralMeasure a b T) ≤ V + δ
    linarith
  have hVle : V ≤ relaxedK a b T f m0 j d := by
    have := relaxedValue_le (f := f) (m0 := m0) (j := j) hadm
    rw [hrel] at this
    exact_mod_cast this
  exact ⟨V, d, hadm, le_antisymm hKle hVle, hrel, hprim⟩

end Main

/-- **Existence of a minimizer of the relaxed problem** (`pro:ex_relax`, 1846–1999) for a box of
any positive dimension. The hypotheses are the standing ones of the paper, the tacit ones of the
relaxation theorem (`HypothesisEven`, `HypothesisHolder`), and the two conditions
`BoundaryHolder` and `LateralHolder` (proved by `boundaryHolder` and `lateralHolder`). -/
theorem exists_relaxed_minimizer {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
    {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
    {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
    (hHe : HypothesisEven a b H) (hHold : HypothesisHolder a b H q r)
    (hBH : BoundaryHolder a b T H uT q r) (hLH : LateralHolder a b T H uT q) :
    ∃ (V : ℝ) (d : RelaxedData N), d.IsAdmissible a b T H uT q r ∧
      relaxedK a b T f m0 j d = V ∧ relaxedValue a b T f H m0 j uT q r = (V : EReal) ∧
      primalValue a b T f H m0 j uT = (V : EReal) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := hp.dim_pos; omega⟩
  exact exists_relaxed_minimizer_succ hp hpos hHe hHold hBH hLH

end GomesRicciardiChallenge
end
