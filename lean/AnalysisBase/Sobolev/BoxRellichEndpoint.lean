/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxEndpointBounds

/-!
# Endpoint Rellich compactness on a closed box

At `p = ∞`, the unit bound on the function and coordinate derivative norms gives pointwise
boundedness and a Lipschitz bound on a nondegenerate box. The mean value theorem and
Arzelà–Ascoli prove compactness, following Brezis (2011), Theorem 9.16, p. 285. Coordinatewise
clamping transfers the compact family of continuous functions on the box to ambient `L∞`.
Degenerate boxes have zero restricted volume and are handled separately.

The operator-norm estimate and compact-family argument adapt the corresponding proofs in
`AnalysisBase.Sobolev.TorusLipschitz`; no external implementation is copied.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff BoundedContinuousFunction

namespace AnalysisBase.Sobolev.BoxRellichEndpoint

noncomputable section

private lemma norm_le_sum_coord {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin n, ‖L (Pi.single i 1)‖ := by
  classical
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ i : Fin n, v i • (Pi.single i 1 : Fin n → ℝ) := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
      ((Pi.basisFun ℝ (Fin n)).sum_repr v).symm
  calc
    ‖L v‖ = ‖∑ i : Fin n, v i • L (Pi.single i 1)‖ := by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul]
    _ ≤ ∑ i : Fin n, ‖v i • L (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ‖v‖ * ‖L (Pi.single i 1)‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v i) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

private lemma pointwise_bounds {n : ℕ} {a b : Fin n → ℝ} (hlt : ∀ i, a i < b i)
    {u : (Fin n → ℝ) → ℝ} (hc : ContDiff ℝ 1 u)
    (hbd : eLpNorm u ⊤ (volume.restrict (Icc a b)) +
      ∑ i : Fin n, eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) ⊤
        (volume.restrict (Icc a b)) ≤ 1) :
    (∀ x ∈ Icc a b, ‖u x‖ ≤ 1) ∧ (∀ x ∈ Icc a b, ‖fderiv ℝ u x‖ ≤ 1) := by
  constructor
  · intro x hx
    apply ENNReal.ofReal_le_one.mp
    rw [ofReal_norm]
    exact (BoxEndpoint.enorm_le_eLpNorm_top_restrict_Icc hlt
      hc.continuous.continuousOn hx).trans (le_self_add.trans hbd)
  · intro x hx
    apply (norm_le_sum_coord (fderiv ℝ u x)).trans
    apply ENNReal.ofReal_le_one.mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simp only [ofReal_norm]
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans (le_add_self.trans hbd)
    exact BoxEndpoint.enorm_le_eLpNorm_top_restrict_Icc hlt
      (BoxEndpoint.continuousOn_partial i (fun _ _ => hc.contDiffAt)) hx

private lemma lipschitzOnWith_of_bound {n : ℕ} {a b : Fin n → ℝ}
    {u : (Fin n → ℝ) → ℝ} (hc : ContDiff ℝ 1 u)
    (hder : ∀ x ∈ Icc a b, ‖fderiv ℝ u x‖ ≤ 1) : LipschitzOnWith 1 u (Icc a b) :=
  (convex_Icc (𝕜 := ℝ) a b).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => hc.differentiable one_ne_zero x)
    (fun x hx => NNReal.coe_le_coe.mp (by simpa using hder x hx))

/-- Coordinatewise projection to a nonempty closed box. -/
private def clamp {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) (x : Fin n → ℝ) : Icc a b :=
  ⟨fun i => projIcc (a i) (b i) (hab i) (x i),
    (fun i => (projIcc (a i) (b i) (hab i) (x i)).property.1),
    (fun i => (projIcc (a i) (b i) (hab i) (x i)).property.2)⟩

private lemma lipschitzWith_clamp {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    LipschitzWith 1 (clamp hab) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (clamp hab x).val (clamp hab y).val ≤ (1 : ℝ) * dist x y
  rw [one_mul]
  apply (dist_pi_le_iff (dist_nonneg : 0 ≤ dist x y)).mpr
  intro i
  calc
    dist ((clamp hab x).val i) ((clamp hab y).val i) ≤ dist (x i) (y i) := by
      simpa [clamp, Subtype.dist_eq] using
        (LipschitzWith.projIcc (hab i)).dist_le_mul (x i) (y i)
    _ ≤ dist x y := dist_le_pi_dist x y i

private lemma clamp_of_mem {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {x : Fin n → ℝ} (hx : x ∈ Icc a b) : clamp hab x = ⟨x, hx⟩ := by
  apply Subtype.ext
  funext i
  simp [clamp, projIcc, min_eq_right (hx.2 i), max_eq_right (hx.1 i)]

/-- The uniformly bounded, 1-Lipschitz family on the box is compact. -/
private lemma isCompact_family {n : ℕ} (a b : Fin n → ℝ) :
    IsCompact {f : (Icc a b) →ᵇ ℝ | ‖f‖ ≤ 1 ∧ LipschitzWith 1 f} := by
  let A : Set ((Icc a b) →ᵇ ℝ) := {f | ‖f‖ ≤ 1 ∧ LipschitzWith 1 f}
  have hclosed : IsClosed A :=
    (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_setOfPred_lipschitzWith 1).preimage (by fun_prop))
  apply BoundedContinuousFunction.arzela_ascoli₂
    (Metric.closedBall 0 1) (isCompact_closedBall _ _) A hclosed
  · intro f x hf
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (f.norm_coe_le_norm x).trans hf.1
  · exact (LipschitzWith.uniformEquicontinuous
      (fun (f : A) x => f.val x) 1 (fun f => f.property.2)).equicontinuous

/-- The endpoint unit ball of globally `C¹` functions is totally bounded in `L∞` on a box. -/
theorem totallyBounded {n : ℕ} (a b : Fin n → ℝ) :
    TotallyBounded
      {f : Lp ℝ ⊤ (volume.restrict (Icc a b)) |
        ∃ (u : (Fin n → ℝ) → ℝ) (hu : MemLp u ⊤ (volume.restrict (Icc a b))),
          ContDiff ℝ 1 u ∧
          eLpNorm u ⊤ (volume.restrict (Icc a b)) +
            ∑ i : Fin n,
              eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) ⊤
                (volume.restrict (Icc a b)) ≤ 1 ∧
          hu.toLp u = f} := by
  by_cases hlt : ∀ i, a i < b i
  · have hab : a ≤ b := fun i => (hlt i).le
    let μ := (volume : Measure (Fin n → ℝ)).restrict (Icc a b)
    let : IsFiniteMeasure μ := ⟨by simpa [μ] using isCompact_Icc.measure_lt_top (μ := volume)⟩
    let c : C((Fin n → ℝ), Icc a b) := ⟨clamp hab, (lipschitzWith_clamp hab).continuous⟩
    let T : ((Icc a b) →ᵇ ℝ) →L[ℝ] Lp ℝ ⊤ μ :=
      (BoundedContinuousFunction.toLp ⊤ μ ℝ).comp
        (BoundedContinuousFunction.compContinuousCLM ℝ ℝ c)
    apply ((isCompact_family a b).image T.continuous).totallyBounded.subset
    rintro f ⟨u, hu, hc, hbd, rfl⟩
    obtain ⟨hval, hder⟩ := pointwise_bounds hlt hc hbd
    let v : (Icc a b) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun x => u x, hc.continuous.comp continuous_subtype_val⟩
    refine ⟨v, ⟨?_, ?_⟩, ?_⟩
    · exact (BoundedContinuousFunction.norm_le (by norm_num)).mpr fun x => hval x x.property
    · exact (lipschitzOnWith_of_bound hc hder).to_restrict
    · apply Lp.ext
      refine (BoundedContinuousFunction.coeFn_toLp ⊤ μ ℝ (v.compContinuous c)).trans ?_
      have heq : (v.compContinuous c : (Fin n → ℝ) → ℝ) =ᵐ[μ] u := by
        apply ae_restrict_of_forall_mem measurableSet_Icc
        intro x hx
        change u (clamp hab x) = u x
        rw [clamp_of_mem hab hx]
      exact heq.trans hu.coeFn_toLp.symm
  · push Not at hlt
    obtain ⟨i, hi⟩ := hlt
    have hvol : volume (Icc a b) = 0 := by
      rw [Real.volume_Icc_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hi))
    have hzero : (volume : Measure (Fin n → ℝ)).restrict (Icc a b) = 0 :=
      Measure.restrict_eq_zero.mpr hvol
    let : Subsingleton (Lp ℝ ⊤ (volume.restrict (Icc a b))) :=
      ⟨fun f g => Lp.ext (by simp [EventuallyEq, hzero])⟩
    exact (Set.toFinite _).totallyBounded

end

end AnalysisBase.Sobolev.BoxRellichEndpoint
