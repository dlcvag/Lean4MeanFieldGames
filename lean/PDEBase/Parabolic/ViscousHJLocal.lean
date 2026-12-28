/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.HeatBoundedDuhamel
import PDEBase.Parabolic.HeatDuhamelForcing
import PDEBase.Parabolic.WholeSpaceComparison
import PDEBase.Parabolic.ViscousHJLocalForcing
import PDEBase.Parabolic.ViscousHJLocalSpace

/-!
# Viscous Hamilton–Jacobi, local existence and uniqueness

Third file of three (see `ViscousHJLocalForcing`).  The contraction, the fixed point, the
classical solution, local existence, uniqueness and the quantitative form.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators BoundedContinuousFunction

noncomputable section

namespace PDEBase.Parabolic

/-! ### The contraction and the fixed point -/

section Contraction

variable {n : ℕ} {ε : ℝ} {u₀ : Eucl n → ℝ} {H : Eucl n → Eucl n → ℝ}
  {A0 A1 A2 C0 C1 C2 τ : ℝ}

theorem fderiv_viscousForcing {P : Eucl n × ℝ → (Eucl n →L[ℝ] ℝ)}
    {Q : Eucl n × ℝ → (Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ))} (hH : ContDiff ℝ 1 (hamF H))
    (hPQ : ∀ x s, HasFDerivAt (fun y => P (y, s)) (Q (x, s)) x) (p : Eucl n × ℝ) :
    fderiv ℝ (fun y => viscousForcing H P (y, p.2)) p.1 = forcingDeriv H p.1 (P p) (Q p) :=
  (hasFDerivAt_viscousForcing hH (hPQ p.1 p.2)).fderiv

theorem norm_P_sub_le (s s' : TripleSpace n) (p : Eucl n × ℝ) :
    ‖s.2.1 p - s'.2.1 p‖ ≤ dist s s' := by
  rw [← dist_eq_norm]
  calc dist (s.2.1 p) (s'.2.1 p) ≤ dist s.2.1 s'.2.1 :=
        BoundedContinuousFunction.dist_coe_le_dist p
    _ ≤ dist s.2 s'.2 := by rw [Prod.dist_eq (x := s.2) (y := s'.2)]; exact le_max_left _ _
    _ ≤ dist s s' := by rw [Prod.dist_eq (x := s) (y := s')]; exact le_max_right _ _

theorem norm_Q_sub_le (s s' : TripleSpace n) (p : Eucl n × ℝ) :
    ‖s.2.2 p - s'.2.2 p‖ ≤ dist s s' := by
  rw [← dist_eq_norm]
  calc dist (s.2.2 p) (s'.2.2 p) ≤ dist s.2.2 s'.2.2 :=
        BoundedContinuousFunction.dist_coe_le_dist p
    _ ≤ dist s.2 s'.2 := by rw [Prod.dist_eq (x := s.2) (y := s'.2)]; exact le_max_right _ _
    _ ≤ dist s s' := by rw [Prod.dist_eq (x := s) (y := s')]; exact le_max_right _ _

theorem LocalHyp.forcing_sub (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) {s s' : TripleSpace n}
    (hs : InSpace τ (A1 + 1) (A2 + 1) s) (hs' : InSpace τ (A1 + 1) (A2 + 1) s') :
    IsDuhamelForcing (fun p => viscousForcing H s.2.1 p - viscousForcing H s'.2.1 p)
      (C1 * dist s s') ((C1 + C2 * (A2 + 1)) * dist s s') := by
  have hH1 : ContDiff ℝ 1 (hamF H) := hL.hamC.of_le (by norm_num)
  have hB : 1 ≤ A2 + 1 := by linarith [hL.datum.nonneg.2.2]
  refine isDuhamelForcing_sub (hL.forcing hs) (hL.forcing hs') (fun p => ?_) (fun p => ?_)
  · refine (abs_viscousForcing_sub_le hH1 hL.hamB (hs.boundP p.1 p.2) (hs'.boundP p.1 p.2)).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_P_sub_le s s' p) hL.C1_nonneg
  · rw [fderiv_viscousForcing hH1 hs.hasQ p, fderiv_viscousForcing hH1 hs'.hasQ p]
    refine (norm_forcingDeriv_sub_le hL.hamC hL.hamB hB (hs.boundP p.1 p.2)
      (hs'.boundP p.1 p.2) (hs.boundQ p.1 p.2) (hs'.boundQ p.1 p.2)).trans ?_
    have h1 := norm_Q_sub_le s s' p
    have h2 := norm_P_sub_le s s' p
    have h3 : C1 * ‖s.2.2 p - s'.2.2 p‖ ≤ C1 * dist s s' :=
      mul_le_mul_of_nonneg_left h1 hL.C1_nonneg
    have h4 : C2 * (A2 + 1) * ‖s.2.1 p - s'.2.1 p‖ ≤ C2 * (A2 + 1) * dist s s' :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hL.C2_nonneg (by linarith))
    linarith

theorem LocalHyp.diff_estimates (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) {s s' : TripleSpace n}
    (hs : InSpace τ (A1 + 1) (A2 + 1) s) (hs' : InSpace τ (A1 + 1) (A2 + 1) s') {t : ℝ}
    (ht : t ∈ Icc 0 τ) (x : Eucl n) :
    ‖phiFun ε u₀ H s (x, t) - phiFun ε u₀ H s' (x, t)‖ ≤ 1 / 2 * dist s s' ∧
    ‖dx1 (phiFun ε u₀ H s) x t - dx1 (phiFun ε u₀ H s') x t‖ ≤ 1 / 2 * dist s s' ∧
    ‖dx2 (phiFun ε u₀ H s) x t - dx2 (phiFun ε u₀ H s') x t‖ ≤ 1 / 2 * dist s s' := by
  set d := dist s s' with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have hδ := hL.forcing_sub hs hs'
  have hg := hL.forcing hs
  have hg' := hL.forcing hs'
  have hV : (fun y => heatDuhamelBounded ε
      (fun p => viscousForcing H s.2.1 p - viscousForcing H s'.2.1 p) y t) =
      fun y => heatDuhamelBounded ε (viscousForcing H s.2.1) y t -
        heatDuhamelBounded ε (viscousForcing H s'.2.1) y t :=
    funext fun y => heatDuhamelBounded_sub hL.hε hg hg' y ht.1
  have hθ := hL.theta_le ht.1 ht.2
  have hθ0 : 0 ≤ 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have e : phiFun ε u₀ H s (x, t) - phiFun ε u₀ H s' (x, t) =
        heatDuhamelBounded ε (fun p => viscousForcing H s.2.1 p - viscousForcing H s'.2.1 p) x t := by
      unfold phiFun heatSemigroupDuhamel
      rw [heatDuhamelBounded_sub hL.hε hg hg' x ht.1]
      ring
    rw [e]
    refine (norm_heatDuhamelBounded_le hL.hε hδ.cont hδ.bound x ht.1).trans ?_
    have h1 : τ * C1 ≤ 1 / 2 := hL.coeff_le hL.tau_pos.le hL.tau_le hL.C1_nonneg hL.C1_le_K
    calc t * (C1 * d) ≤ τ * (C1 * d) :=
          mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hL.C1_nonneg hd0)
      _ = (τ * C1) * d := by ring
      _ ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right h1 hd0
  · have e : dx1 (phiFun ε u₀ H s) x t - dx1 (phiFun ε u₀ H s') x t =
        fderiv ℝ (fun y => heatDuhamelBounded ε
          (fun p => viscousForcing H s.2.1 p - viscousForcing H s'.2.1 p) y t) x := by
      unfold phiFun
      rw [total_dx1 hL.hε hL.datum hg ht.1, total_dx1 hL.hε hL.datum hg' ht.1, hV,
        fderiv_fun_sub (duhamel_diff hL.hε hg ht.1 x).1 (duhamel_diff hL.hε hg' ht.1 x).1]
      abel
    rw [e]
    refine (duhamel_diff hL.hε hδ ht.1 x).2.2.trans ?_
    have h1 := hL.coeff_le hθ0 hθ hL.C1_nonneg hL.C1_le_K
    calc 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * (C1 * d)
        = (2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * C1) * d := by ring
      _ ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right h1 hd0
  · have e : dx2 (phiFun ε u₀ H s) x t - dx2 (phiFun ε u₀ H s') x t =
        fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε
          (fun p => viscousForcing H s.2.1 p - viscousForcing H s'.2.1 p) y t)) x := by
      have h3 : fderiv ℝ (fun y => heatDuhamelBounded ε (viscousForcing H s.2.1) y t -
          heatDuhamelBounded ε (viscousForcing H s'.2.1) y t) =
          fun y => fderiv ℝ (fun y => heatDuhamelBounded ε (viscousForcing H s.2.1) y t) y -
            fderiv ℝ (fun y => heatDuhamelBounded ε (viscousForcing H s'.2.1) y t) y :=
        funext fun y => fderiv_fun_sub (duhamel_diff hL.hε hg ht.1 y).1
          (duhamel_diff hL.hε hg' ht.1 y).1
      unfold phiFun
      rw [total_dx2 hL.hε hL.datum hg ht.1, total_dx2 hL.hε hL.datum hg' ht.1, hV, h3,
        fderiv_fun_sub (duhamel_diff2 hL.hε hg ht.1 x).1 (duhamel_diff2 hL.hε hg' ht.1 x).1]
      abel
    rw [e]
    refine (duhamel_diff2 hL.hε hδ ht.1 x).2.trans ?_
    have h1 := hL.coeff_le hθ0 hθ (add_nonneg hL.C1_nonneg
      (mul_nonneg hL.C2_nonneg (by linarith [hL.datum.nonneg.2.2]))) hL.C12B_le_K
    calc 2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * ((C1 + C2 * (A2 + 1)) * d)
        = (2 * 2 ^ ((n : ℝ) / 2) * √(t / ε) * (C1 + C2 * (A2 + 1))) * d := by ring
      _ ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right h1 hd0

theorem LocalHyp.newTriple_dist_le (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) {s s' : TripleSpace n}
    (hs : InSpace τ (A1 + 1) (A2 + 1) s) (hs' : InSpace τ (A1 + 1) (A2 + 1) s') :
    dist (newTriple hL s hs) (newTriple hL s' hs') ≤ 1 / 2 * dist s s' := by
  have h0 : 0 ≤ 1 / 2 * dist s s' := by positivity
  rw [Prod.dist_eq, Prod.dist_eq (x := (newTriple hL s hs).2) (y := (newTriple hL s' hs').2)]
  refine max_le ?_ (max_le ?_ ?_)
  · refine (BoundedContinuousFunction.dist_le h0).mpr fun p => ?_
    rw [dist_eq_norm]
    exact (hL.diff_estimates hs hs' (clampTime_mem hL.tau_pos.le p.2) p.1).1
  · refine (BoundedContinuousFunction.dist_le h0).mpr fun p => ?_
    rw [dist_eq_norm]
    exact (hL.diff_estimates hs hs' (clampTime_mem hL.tau_pos.le p.2) p.1).2.1
  · refine (BoundedContinuousFunction.dist_le h0).mpr fun p => ?_
    rw [dist_eq_norm]
    exact (hL.diff_estimates hs hs' (clampTime_mem hL.tau_pos.le p.2) p.1).2.2

/-- The map `s ↦ newTriple s` on the closed set of admissible triples. -/
def phiMap (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) :
    ↥{s : TripleSpace n | InSpace τ (A1 + 1) (A2 + 1) s} →
      ↥{s : TripleSpace n | InSpace τ (A1 + 1) (A2 + 1) s} :=
  fun s => ⟨newTriple hL s.1 s.2, hL.newTriple_mem s.2⟩

theorem LocalHyp.phiMap_contracting (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) :
    ContractingWith (2⁻¹ : NNReal) (phiMap hL) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun s s' => ?_⟩
  · rw [← NNReal.coe_lt_coe]; norm_num
  · have h := hL.newTriple_dist_le s.2 s'.2
    have e : (((2⁻¹ : NNReal)) : ℝ) = 1 / 2 := by norm_num
    rw [e]
    exact h

theorem LocalHyp.exists_fixed (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) :
    ∃ s : TripleSpace n, ∃ hs : InSpace τ (A1 + 1) (A2 + 1) s, newTriple hL s hs = s := by
  have hcl : IsClosed {s : TripleSpace n | InSpace τ (A1 + 1) (A2 + 1) s} :=
    isClosed_inSpace _ _ _
  haveI : IsClosed {s : TripleSpace n | InSpace τ (A1 + 1) (A2 + 1) s} := hcl
  haveI : CompleteSpace ↥{s : TripleSpace n | InSpace τ (A1 + 1) (A2 + 1) s} :=
    hcl.completeSpace_coe
  haveI : Nonempty ↥{s : TripleSpace n | InSpace τ (A1 + 1) (A2 + 1) s} :=
    ⟨⟨0, inSpace_zero (by linarith [hL.datum.nonneg.2.1]) (by linarith [hL.datum.nonneg.2.2])⟩⟩
  have hfix := ContractingWith.fixedPoint_isFixedPt hL.phiMap_contracting
  exact ⟨_, (ContractingWith.fixedPoint (phiMap hL) hL.phiMap_contracting).2,
    congrArg Subtype.val hfix⟩

end Contraction

/-! ### Regularity of the image, and its equation -/

section Classical

variable {n : ℕ} {ε : ℝ}

theorem total_contDiff2 (hε : 0 < ε) {u₀ : Eucl n → ℝ} {A0 A1 A2 : ℝ}
    (hu₀ : InitialDatum u₀ A0 A1 A2) {g : Eucl n × ℝ → ℝ} {M L : ℝ}
    (hg : IsDuhamelForcing g M L) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ 2 (fun y => heatSemigroupDuhamel ε u₀ g (y, t)) := by
  have h1 : ContDiff ℝ 2 (fun y => heatSemigroupExt ε u₀ (y, t)) := by
    rcases ht.eq_or_lt with h | h
    · subst h
      rw [sext_slice_zero]
      exact hu₀.contDiff
    · exact (contDiffOn_heatSemigroupExt hε hu₀.contDiff.continuous hu₀.bound0).comp_contDiff
        (contDiff_id.prodMk contDiff_const) (fun y => h)
  have h2 : ContDiff ℝ 2 (fun y => heatDuhamelBounded ε g y t) := by
    rcases ht.eq_or_lt with h | h
    · subst h
      rw [duh_slice_zero]
      exact contDiff_const
    · exact contDiff_two_heatDuhamelBounded hε hg h
  exact h1.add h2

theorem IsDuhamelForcing.toOn {T : ℝ} {f : Eucl n × ℝ → ℝ} {M L : ℝ}
    (hf : IsDuhamelForcing f M L) : IsDuhamelForcingOn T f M L :=
  ⟨hf.cont.continuousOn, fun p _ => hf.bound p, fun s _ => hf.smooth s, hf.dcont.continuousOn,
    fun p _ => hf.dbound p⟩

/-- The semigroup plus the Duhamel integral is a classical solution of `w_t - ε Δw = f` on
`ℝⁿ × (0, T)`. (This is the computation inside `heat_viscous_duhamel_representation`.) -/
theorem heatSemigroupDuhamel_classical {T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    {f : Eucl n × ℝ → ℝ} {M L : ℝ} (hf : IsDuhamelForcingOn T f M L) {g : Eucl n → ℝ}
    (hg : Continuous g) {Bg : ℝ} (hBg : ∀ y, ‖g y‖ ≤ Bg) :
    IsHeatRegular T (heatSemigroupDuhamel ε g f) ∧
      ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioo (0 : ℝ) T,
        deriv (fun s => heatSemigroupDuhamel ε g f (p.1, s)) p.2 -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => heatSemigroupDuhamel ε g f (y, p.2))) p.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f p := by
  have hv := heatDuhamelBounded_isHeatRegular hε hT.le hf
  have hS := isHeatRegular_of_contDiffOn (contDiffOn_heatSemigroupExt hε hg hBg)
    (continuousOn_heatSemigroupExt (T := T) hε hg hBg)
  refine ⟨hS.add hv, ?_⟩
  rintro ⟨x, t⟩ ⟨-, ht⟩
  have ht : t ∈ Ioo 0 T := ht
  have hS1 : DifferentiableAt ℝ (fun s => heatSemigroupExt ε g (x, s)) t :=
    ((hS.t_smooth x).differentiableOn (by norm_num)).differentiableAt
      (Ioc_mem_nhds ht.1 ht.2)
  have hv1 : DifferentiableAt ℝ (fun s => heatDuhamelBounded ε f x s) t :=
    ((hv.t_smooth x).differentiableOn (by norm_num)).differentiableAt
      (Ioc_mem_nhds ht.1 ht.2)
  have hS2 : ContDiff ℝ 2 (fun y => heatSemigroupExt ε g (y, t)) :=
    hS.x_smooth t ⟨ht.1, ht.2.le⟩
  have hv2 : ContDiff ℝ 2 (fun y => heatDuhamelBounded ε f y t) :=
    hv.x_smooth t ⟨ht.1, ht.2.le⟩
  have h1 := heatSemigroupExt_pde hε hg hBg x ht.1
  have h2 : deriv (fun s => heatDuhamelBounded ε f x s) t -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε f y t)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f (x, t) :=
    heatDuhamelBounded_pde_on hε hT.le hf (x, t) ⟨trivial, ht⟩
  have e1 : deriv (fun s => heatSemigroupDuhamel ε g f (x, s)) t =
      deriv (fun s => heatSemigroupExt ε g (x, s)) t +
        deriv (fun s => heatDuhamelBounded ε f x s) t :=
    deriv_fun_add hS1 hv1
  have e2 : ∀ i j : Fin n, fderiv ℝ (fderiv ℝ (fun y => heatSemigroupDuhamel ε g f (y, t))) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ (fun y => heatSemigroupExt ε g (y, t))) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) +
      fderiv ℝ (fderiv ℝ (fun y => heatDuhamelBounded ε f y t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := fun i j => by
    have := fderiv_fderiv_add hS2 hv2 x
    show fderiv ℝ (fderiv ℝ (fun y => heatSemigroupExt ε g (y, t) +
      heatDuhamelBounded ε f y t)) x _ _ = _
    rw [this]
    rfl
  simp only [e2, Finset.sum_add_distrib]
  show deriv (fun s => heatSemigroupDuhamel ε g f (x, s)) t - _ = f (x, t)
  rw [e1]
  linarith [h1, h2]

theorem heatCauchy_neg_fun (f : Eucl n → ℝ) (x : Eucl n) (s : ℝ) :
    heatCauchy (fun y => -f y) x s = -heatCauchy f x s := by
  unfold heatCauchy
  simp only [mul_neg]
  exact integral_neg _

theorem heatDuhamelBounded_congr {f g : Eucl n × ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (x : Eucl n)
    (h : ∀ s ∈ Icc 0 t, ∀ y, f (y, s) = g (y, s)) :
    heatDuhamelBounded ε f x t = heatDuhamelBounded ε g x t := by
  unfold heatDuhamelBounded
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht] at hs
  have : (fun y => f (y, s)) = fun y => g (y, s) := funext fun y => h s hs y
  show heatCauchy (fun y => f (y, s)) x (ε * (t - s)) = heatCauchy (fun y => g (y, s)) x (ε * (t - s))
  rw [this]

theorem heatDuhamelBounded_neg (f : Eucl n × ℝ → ℝ) (x : Eucl n) (t : ℝ) :
    heatDuhamelBounded ε (fun p => -f p) x t = -heatDuhamelBounded ε f x t := by
  unfold heatDuhamelBounded
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  exact heatCauchy_neg_fun (fun y => f (y, s)) x _

end Classical

/-! ### Classical solutions, the local existence theorem, uniqueness -/

section Main

variable {n : ℕ} {ε : ℝ} {u₀ : Eucl n → ℝ} {H : Eucl n → Eucl n → ℝ}
  {A0 A1 A2 C0 C1 C2 τ : ℝ}

/-- A classical solution of `u_t + H(x, Du) = ε Δu` on `ℝⁿ × [0, T]`, bounded with bounded
gradient: `C²` in `x` and `C¹` in `t` on `ℝⁿ × (0, T]`, continuous up to `t = 0`. -/
structure IsViscousHJSolution {n : ℕ} (ε : ℝ) (H : Eucl n → Eucl n → ℝ) (T : ℝ)
    (u : Eucl n × ℝ → ℝ) : Prop where
  x_smooth : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (fun x => u (x, t))
  t_smooth : ∀ x : Eucl n, ContDiffOn ℝ 1 (fun t => u (x, t)) (Ioc 0 T)
  cont : ContinuousOn u (univ ×ˢ Icc 0 T)
  bdd : ∃ C : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, |u p| ≤ C
  grad_bdd : ∃ G : ℝ, ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
    ‖gradient (fun y => u (y, p.2)) p.1‖ ≤ G
  eq : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
    derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0

theorem IsViscousHJSolution.mono {T T' : ℝ} {u : Eucl n × ℝ → ℝ} (hTT : T' ≤ T)
    (hu : IsViscousHJSolution ε H T u) : IsViscousHJSolution ε H T' u where
  x_smooth t ht := hu.x_smooth t ⟨ht.1, ht.2.trans hTT⟩
  t_smooth x := (hu.t_smooth x).mono (Ioc_subset_Ioc_right hTT)
  cont := hu.cont.mono (prod_mono subset_rfl (Icc_subset_Icc_right hTT))
  bdd := by
    obtain ⟨C, hC⟩ := hu.bdd
    exact ⟨C, fun p hp => hC p ⟨hp.1, hp.2.1, hp.2.2.trans hTT⟩⟩
  grad_bdd := by
    obtain ⟨G, hG⟩ := hu.grad_bdd
    exact ⟨G, fun p hp => hG p ⟨hp.1, hp.2.1, hp.2.2.trans hTT⟩⟩
  eq := fun p hp => by
    have hp' : p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T := ⟨hp.1, hp.2.1, hp.2.2.trans hTT⟩
    have hd : derivWithin (fun s => u (p.1, s)) (Ioc 0 T') p.2 =
        derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 :=
      ((((hu.t_smooth p.1).differentiableOn (by norm_num)) p.2 hp'.2).hasDerivWithinAt.mono
        (Ioc_subset_Ioc_right hTT)).derivWithin (uniqueDiffOn_Ioc 0 T' p.2 hp.2)
    rw [hd]
    exact hu.eq p hp'

theorem IsBoundedHamiltonian.contDiff_two (hH : IsBoundedHamiltonian 2 H) :
    ContDiff ℝ 2 (hamF H) := by exact_mod_cast hH.contDiff

/-- **Uniqueness** (the book's uniqueness for the viscous equation, for the class of bounded
classical solutions with bounded gradient): two such solutions on `ℝⁿ × [0, T]` with the same
initial values coincide. Needs `H ∈ C²` with bounded first derivative in `p` on each
`ℝⁿ × B(0, R)`. -/
theorem viscous_hj_local_unique (hH : IsBoundedHamiltonian 2 H) (hε : 0 < ε) {T : ℝ} (hT : 0 < T)
    {u v : Eucl n × ℝ → ℝ} (hu : IsViscousHJSolution ε H T u) (hv : IsViscousHJSolution ε H T v)
    (h0 : ∀ x, u (x, 0) = v (x, 0)) : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T, u p = v p := by
  have hLip : ∀ R : ℝ, ∃ L : ℝ, ∀ x : Eucl n, ∀ p ∈ closedBall (0 : Eucl n) R,
      ∀ q ∈ closedBall (0 : Eucl n) R, |H x p - H x q| ≤ L * ‖p - q‖ := by
    intro R
    obtain ⟨C0, C1, C2, -, -, -, hb⟩ :=
      hH.exists_hamBounds (le_refl 2) (R := max R 0) (le_max_right R 0)
    refine ⟨C1, fun x p hp q hq => ?_⟩
    exact abs_ham_sub_le (hH.contDiff_two.of_le (by norm_num)) hb x
      ((mem_closedBall_zero_iff.mp hp).trans (le_max_left _ _))
      ((mem_closedBall_zero_iff.mp hq).trans (le_max_left _ _))
  exact viscous_hj_unique hT hε hLip hu.x_smooth hu.t_smooth hu.cont hv.x_smooth hv.t_smooth
    hv.cont hu.bdd hv.bdd hu.grad_bdd hv.grad_bdd hu.eq hv.eq h0

/-- The equation holds on all of `ℝⁿ × (0, T]` once it holds on `ℝⁿ × (0, T)`, for a function
with the regularity of `IsHeatRegular`, by continuity. -/
theorem viscous_eq_on_Ioc {T : ℝ} (hT : 0 < T) {u : Eucl n × ℝ → ℝ} (hreg : IsHeatRegular T u)
    (hHc : Continuous (hamF H))
    (hgrad : ContinuousOn (fun p : Eucl n × ℝ => fderiv ℝ (fun y => u (y, p.2)) p.1)
      (univ ×ˢ Ioc 0 T))
    (heq : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioo (0 : ℝ) T,
      deriv (fun s => u (p.1, s)) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0) :
    ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T,
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => u (y, p.2)) p.1) = 0 := by
  have hHcont : ContinuousOn (fun p : Eucl n × ℝ => H p.1 (gradient (fun y => u (y, p.2)) p.1))
      (univ ×ˢ Ioc 0 T) :=
    hHc.comp_continuousOn (continuousOn_fst.prodMk
      ((rieszSymm n).continuous.comp_continuousOn hgrad))
  have hF : ContinuousOn (fun p : Eucl n × ℝ =>
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => u (y, p.2)) p.1)) (univ ×ˢ Ioc 0 T) :=
    (hreg.dt_cont.sub (continuousOn_const.mul
      (continuousOn_finset_sum _ fun i _ => hreg.dxx_cont i i))).add hHcont
  have hsub : (univ : Set (Eucl n)) ×ˢ Ioc (0 : ℝ) T ⊆ closure ((univ : Set (Eucl n)) ×ˢ Ioo 0 T) := by
    rw [closure_prod_eq, closure_univ, closure_Ioo hT.ne]
    exact prod_mono subset_rfl Ioc_subset_Icc_self
  have hEq : EqOn (fun p : Eucl n × ℝ =>
      derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => u (y, p.2)) p.1)) (fun _ => 0) (univ ×ˢ Ioo 0 T) := by
    intro p hp
    have := heq p hp
    rw [← derivWithin_of_mem_nhds (Ioc_mem_nhds hp.2.1 hp.2.2)] at this
    exact this
  exact fun p hp => (hEq.of_subset_closure hF continuousOn_const
    (prod_mono subset_rfl Ioo_subset_Ioc_self) hsub) hp

/-- **Uniform convergence to the initial datum.** -/
theorem LocalHyp.tendstoUniformly_phi (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ)
    {s : TripleSpace n} (hs : InSpace τ (A1 + 1) (A2 + 1) s) :
    TendstoUniformly (fun t x => phiFun ε u₀ H s (x, t)) u₀ (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro η hη
  have hε := hL.hε
  have hu₀ := hL.datum
  have hA1 : 0 ≤ A1 := hu₀.nonneg.2.1
  have hlip : LipschitzWith (Real.toNNReal A1) u₀ :=
    lipschitzWith_of_nnnorm_fderiv_le (hu₀.contDiff.differentiable (by norm_num))
      (fun x => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hA1]; exact hu₀.bound1 x)
  obtain ⟨δ, hδ, hδ'⟩ := heatCauchy_sub_le_of_uniformContinuous hlip.uniformContinuous
    hu₀.bound0 (η := η / 4) (by positivity)
  have hC0 := hL.C0_nonneg
  have hm : 0 < min (min (δ / ε) τ) (η / (4 * (C0 + 1))) :=
    lt_min (lt_min (div_pos hδ hε) hL.tau_pos) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hm] with t ht x
  have ht0 : 0 < t := ht.1
  have h1 : t < δ / ε := ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : t ≤ τ := ht.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : t < η / (4 * (C0 + 1)) := ht.2.trans_le (min_le_right _ _)
  have hεt : ε * t < δ := by rwa [lt_div_iff₀ hε, mul_comm] at h1
  have hS := hδ' (ε * t) (mul_pos hε ht0) hεt x
  have hV := norm_heatDuhamelBounded_le hε (hL.forcing hs).cont (hL.forcing hs).bound x ht0.le
  have hVt : t * C0 < η / 4 := by
    have : t * (C0 + 1) < η / 4 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C0 + 1))] at h3
      linarith
    nlinarith
  have e : phiFun ε u₀ H s (x, t) - u₀ x =
      (heatCauchy u₀ x (ε * t) - u₀ x) + heatDuhamelBounded ε (viscousForcing H s.2.1) x t := by
    show heatSemigroupExt ε u₀ (x, t) + heatDuhamelBounded ε (viscousForcing H s.2.1) x t - u₀ x = _
    rw [heatSemigroupExt_of_pos ε u₀ x ht0]
    ring
  rw [dist_comm, dist_eq_norm, e]
  calc ‖(heatCauchy u₀ x (ε * t) - u₀ x) + heatDuhamelBounded ε (viscousForcing H s.2.1) x t‖
      ≤ ‖heatCauchy u₀ x (ε * t) - u₀ x‖ + ‖heatDuhamelBounded ε (viscousForcing H s.2.1) x t‖ :=
        norm_add_le _ _
    _ < η := by
      have : (hL.forcing hs).bound = (hL.forcing hs).bound := rfl
      linarith [hS, hV]

/-- **Local existence for the viscous Hamilton–Jacobi equation** (items 1 and 2). -/
theorem viscous_hj_local_existence (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) :
    ∃ u : Eucl n × ℝ → ℝ,
      ContinuousOn u (univ ×ˢ Icc 0 τ) ∧
      (∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) τ, |u p| ≤ A0 + τ * C0) ∧
      (∀ t ∈ Icc (0 : ℝ) τ, ContDiff ℝ 2 (fun x => u (x, t))) ∧
      ContinuousOn (fun p : Eucl n × ℝ => fderiv ℝ (fun y => u (y, p.2)) p.1) (univ ×ˢ Icc 0 τ) ∧
      ContinuousOn (fun p : Eucl n × ℝ => fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1)
        (univ ×ˢ Icc 0 τ) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) τ, ‖fderiv ℝ (fun y => u (y, t)) x‖ ≤ A1 + 1) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) τ, ‖fderiv ℝ (fderiv ℝ (fun y => u (y, t))) x‖ ≤ A2 + 1) ∧
      (∀ x, ∀ t ∈ Icc (0 : ℝ) τ, u (x, t) = heatSemigroupExt ε u₀ (x, t) -
        heatDuhamelBounded ε (fun q => H q.1 (gradient (fun y => u (y, q.2)) q.1)) x t) ∧
      IsHeatRegular τ u ∧ IsViscousHJSolution ε H τ u ∧ (∀ x, u (x, 0) = u₀ x) ∧
      TendstoUniformly (fun t x => u (x, t)) u₀ (𝓝[>] 0) := by
  obtain ⟨s, hs, hfix⟩ := hL.exists_fixed
  have hg := hL.forcing hs
  have hτ := hL.tau_pos
  have hε := hL.hε
  have hP : ∀ x, ∀ t ∈ Icc (0 : ℝ) τ, s.2.1 (x, t) = dx1 (phiFun ε u₀ H s) x t := by
    intro x t ht
    have h1 : (newTriple hL s hs).2.1 (x, t) = s.2.1 (x, t) :=
      congrArg (fun z : TripleSpace n => z.2.1 (x, t)) hfix
    have e : (newTriple hL s hs).2.1 (x, t) = dx1 (phiFun ε u₀ H s) x t := by
      show dx1 (phiFun ε u₀ H s) x (clampTime τ t) = _
      rw [clampTime_of_mem ht]
    exact h1.symm.trans e
  have hcls := heatSemigroupDuhamel_classical (ε := ε) hε hτ hg.toOn
    hL.datum.contDiff.continuous hL.datum.bound0
  have hreg : IsHeatRegular τ (phiFun ε u₀ H s) := hcls.1
  have hdx1c : ContinuousOn (fun p : Eucl n × ℝ =>
      fderiv ℝ (fun y => phiFun ε u₀ H s (y, p.2)) p.1) (univ ×ˢ Icc 0 τ) :=
    total_continuousOn1 hε hL.datum hg τ
  have heq : ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Ioo (0 : ℝ) τ,
      deriv (fun σ => phiFun ε u₀ H s (p.1, σ)) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => phiFun ε u₀ H s (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        H p.1 (gradient (fun y => phiFun ε u₀ H s (y, p.2)) p.1) = 0 := by
    rintro ⟨x, t⟩ hp
    have h := hcls.2 (x, t) hp
    have hpt : viscousForcing H s.2.1 (x, t) =
        -H x (gradient (fun y => phiFun ε u₀ H s (y, t)) x) := by
      unfold viscousForcing
      rw [hP x t ⟨hp.2.1.le, hp.2.2.le⟩]
      rfl
    rw [hpt] at h
    have h' : deriv (fun σ => phiFun ε u₀ H s (x, σ)) t -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => phiFun ε u₀ H s (y, t))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        -H x (gradient (fun y => phiFun ε u₀ H s (y, t)) x) := h
    show deriv (fun σ => phiFun ε u₀ H s (x, σ)) t -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => phiFun ε u₀ H s (y, t))) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
        H x (gradient (fun y => phiFun ε u₀ H s (y, t)) x) = 0
    linarith
  have hsol : IsViscousHJSolution ε H τ (phiFun ε u₀ H s) :=
    { x_smooth := fun t ht => total_contDiff2 hε hL.datum hg ht.1.le
      t_smooth := hreg.t_smooth
      cont := total_continuousOn0 hε hL.datum hg τ
      bdd := ⟨A0 + τ * C0, fun p hp => by
        have h := hL.phi_bound0 hs (t := p.2) ⟨hp.2.1, hp.2.2⟩ p.1
        rw [Real.norm_eq_abs] at h
        exact h⟩
      grad_bdd := ⟨A1 + 1, fun p hp => by
        rw [← rieszSymm_gradient, norm_rieszSymm]
        exact hL.phi_bound1 hs (t := p.2) ⟨hp.2.1.le, hp.2.2⟩ p.1⟩
      eq := viscous_eq_on_Ioc hτ hreg hL.hamC.continuous
        (hdx1c.mono (prod_mono subset_rfl Ioc_subset_Icc_self)) heq }
  refine ⟨phiFun ε u₀ H s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreg, hsol, ?_,
    hL.tendstoUniformly_phi hs⟩
  · exact total_continuousOn0 hε hL.datum hg τ
  · intro p hp
    have h := hL.phi_bound0 hs (t := p.2) ⟨hp.2.1, hp.2.2⟩ p.1
    rw [Real.norm_eq_abs] at h
    exact h
  · intro t ht
    exact total_contDiff2 hε hL.datum hg ht.1
  · exact hdx1c
  · exact total_continuousOn2 hε hL.datum hg τ
  · intro x t ht
    exact hL.phi_bound1 hs ht x
  · intro x t ht
    exact hL.phi_bound2 hs ht x
  · intro x t ht
    have e1 : heatDuhamelBounded ε (viscousForcing H s.2.1) x t =
        heatDuhamelBounded ε (fun p : Eucl n × ℝ =>
          -(H p.1 (gradient (fun y => phiFun ε u₀ H s (y, p.2)) p.1))) x t := by
      refine heatDuhamelBounded_congr ht.1 x (fun σ hσ y => ?_)
      show -H y (rieszSymm n (s.2.1 (y, σ))) =
        -H y (gradient (fun z => phiFun ε u₀ H s (z, σ)) y)
      rw [hP y σ ⟨hσ.1, hσ.2.trans ht.2⟩]
      rfl
    have e2 : heatDuhamelBounded ε (fun p : Eucl n × ℝ =>
          -(H p.1 (gradient (fun y => phiFun ε u₀ H s (y, p.2)) p.1))) x t =
        -heatDuhamelBounded ε (fun q : Eucl n × ℝ =>
          H q.1 (gradient (fun y => phiFun ε u₀ H s (y, q.2)) q.1)) x t :=
      heatDuhamelBounded_neg (fun q : Eucl n × ℝ =>
        H q.1 (gradient (fun y => phiFun ε u₀ H s (y, q.2)) q.1)) x t
    show heatSemigroupExt ε u₀ (x, t) + heatDuhamelBounded ε (viscousForcing H s.2.1) x t = _
    rw [e1, e2]
    ring
  · intro x
    simp [phiFun, heatSemigroupDuhamel, heatSemigroupExt, heatDuhamelBounded]

/-- Solutions started at time `t₀`: `u` on `ℝⁿ × [t₀, t₀ + T]` is a solution when its time
translate `(x, t) ↦ u (x, t₀ + t)` is a solution on `[0, T]` (the equation does not depend on `t`). -/
def IsViscousHJSolutionFrom (ε : ℝ) (H : Eucl n → Eucl n → ℝ) (t₀ T : ℝ)
    (u : Eucl n × ℝ → ℝ) : Prop :=
  IsViscousHJSolution ε H T (fun p => u (p.1, t₀ + p.2))

/-- **Item 4: the existence time depends only on the bounds.** For every `t₀` and every datum
`w` with the bounds `A0, A1, A2`, there is a solution on `ℝⁿ × [t₀, t₀ + τ]` with `u(·, t₀) = w`
and `‖Du‖ ≤ A1 + 1`, `‖D²u‖ ≤ A2 + 1`, with the same `τ`. -/
theorem viscous_hj_local_existence_from (hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 τ) (t₀ : ℝ) :
    ∃ u : Eucl n × ℝ → ℝ, IsViscousHJSolutionFrom ε H t₀ τ u ∧ (∀ x, u (x, t₀) = u₀ x) ∧
      (∀ x, ∀ t ∈ Icc t₀ (t₀ + τ), ‖fderiv ℝ (fun y => u (y, t)) x‖ ≤ A1 + 1) ∧
      (∀ x, ∀ t ∈ Icc t₀ (t₀ + τ), ‖fderiv ℝ (fderiv ℝ (fun y => u (y, t))) x‖ ≤ A2 + 1) := by
  obtain ⟨u, -, -, -, -, -, h1, h2, -, -, hsol, hinit, -⟩ := viscous_hj_local_existence hL
  refine ⟨fun p => u (p.1, p.2 - t₀), ?_, fun x => by simpa using hinit x, fun x t ht => ?_,
    fun x t ht => ?_⟩
  · unfold IsViscousHJSolutionFrom
    simpa using hsol
  · exact h1 x (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact h2 x (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem viscous_hj_local_unique_from (hH : IsBoundedHamiltonian 2 H) (hε : 0 < ε) {t₀ T : ℝ}
    (hT : 0 < T) {u v : Eucl n × ℝ → ℝ} (hu : IsViscousHJSolutionFrom ε H t₀ T u)
    (hv : IsViscousHJSolutionFrom ε H t₀ T v) (h0 : ∀ x, u (x, t₀) = v (x, t₀)) :
    ∀ x, ∀ t ∈ Icc t₀ (t₀ + T), u (x, t) = v (x, t) := by
  intro x t ht
  have := viscous_hj_local_unique hH hε hT hu hv (fun x => by simpa using h0 x) (x, t - t₀)
    ⟨trivial, sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  simpa using this

/-- **Local well-posedness** (items 1 to 3): with `C₀, C₁, C₂` the bounds of `H` and its first two
derivatives on `ℝⁿ × B(0, A₁ + 1)`, and `τ` the local time, there is a solution on `[0, τ]`, and it
is the only one, on every `[0, τ']` with `τ' ≤ τ`, among bounded classical solutions with bounded
gradient. -/
theorem viscous_hj_local_wellPosed (hε : 0 < ε) (hH : IsBoundedHamiltonian 2 H)
    (hu₀ : InitialDatum u₀ A0 A1 A2) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ HamBounds H (A1 + 1) C0 C1 C2 ∧
      0 < localTime n ε A2 C0 C1 C2 ∧
      ∃ u : Eucl n × ℝ → ℝ, IsViscousHJSolution ε H (localTime n ε A2 C0 C1 C2) u ∧
        (∀ x, u (x, 0) = u₀ x) ∧
        ∀ τ' ∈ Ioc 0 (localTime n ε A2 C0 C1 C2), ∀ v : Eucl n × ℝ → ℝ,
          IsViscousHJSolution ε H τ' v → (∀ x, v (x, 0) = u₀ x) →
          ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) τ', v p = u p := by
  obtain ⟨C0, C1, C2, h0, h1, h2, hb⟩ :=
    hH.exists_hamBounds (le_refl 2) (R := A1 + 1) (by linarith [hu₀.nonneg.2.1])
  have hL : LocalHyp ε u₀ H A0 A1 A2 C0 C1 C2 (localTime n ε A2 C0 C1 C2) :=
    ⟨hε, hu₀, hH.contDiff_two, hb, h0, h1, h2, rfl⟩
  obtain ⟨u, -, -, -, -, -, -, -, -, -, hsol, hinit, -⟩ := viscous_hj_local_existence hL
  refine ⟨C0, C1, C2, h0, h1, h2, hb, hL.tau_pos, u, hsol, hinit, fun τ' hτ' v hv hv0 p hp => ?_⟩
  exact (viscous_hj_local_unique hH hε hτ'.1 hv (hsol.mono hτ'.2) (fun x => by rw [hv0, hinit])
    p hp)

end Main

end PDEBase.Parabolic

end
