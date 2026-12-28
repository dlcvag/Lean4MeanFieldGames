/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Elliptic.StaticViscousBernstein
import PDEBase.Parabolic.ViscousHJRegularityHJ
import PDEBase.Parabolic.ViscousHJStaticExistence

/-! # Regularity of the static viscous solution

Tran, Lemma 1.48 (`lem: new estimate in convex setting`, `chapter1-HJ.tex`, lines 2449–2464),
differentiates the equation twice. We justify this for bounded classical solutions by viewing
them as stationary heat evolutions. The first gain is the parabolic Hamilton–Jacobi regularity
theorem. The second uses the linear equation for a derivative and its heat representation.
Bounds for higher derivatives in this argument may depend on the viscosity.
-/

open Set
open PDEBase.Parabolic PDEBase.Elliptic

noncomputable section

namespace PDEBase.HamiltonJacobi

variable {n : ℕ} {ε : ℝ} {H : Eucl n → Eucl n → ℝ} {w : Eucl n → ℝ}

/-- For Lemma 1.48 (Tran, lines 2449–2464), uniqueness transfers the common gradient bound
and the viscosity-dependent Hessian bound to every solution in the stated class. -/
theorem static_viscous_solution_bounds (hn : 0 < n) (hH : IsBoundedHamiltonian 3 H)
    (hΦ : IsCoercivePhi H) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ε * n ≤ 1 →
      ∀ w : Eucl n → ℝ, ContDiff ℝ 2 w → (∃ A, ∀ x, |w x| ≤ A) →
        (∃ G, ∀ x, ‖gradient w x‖ ≤ G) →
        (∀ x, w x + H x (gradient w x) - ε * sbLap w x = 0) →
        (∀ x, ‖gradient w x‖ ≤ R) ∧ (∃ K, ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K) := by
  obtain ⟨R, hR, hex⟩ := viscous_hj_static_existence_coercive hn hH hΦ
  refine ⟨R, hR, ?_⟩
  intro ε hε hεn w hw hw0 hw1 heq
  obtain ⟨u, _, _, hgrad, hess, _, huniq⟩ := hex ε hε hεn
  rw [show w = u from funext (huniq w hw hw0 hw1 heq)]
  exact ⟨hgrad, hess⟩

private theorem staticHeat_regular (hw : ContDiff ℝ 2 w) (T : ℝ) :
    IsHeatRegular T (fun p : Eucl n × ℝ => w p.1) :=
  isHeatRegular_of_contDiffOn (hw.comp contDiff_fst).contDiffOn
    (hw.continuous.comp continuous_fst).continuousOn

/-- The first spatial derivative gains two bounded derivatives at positive time. Since
the evolution is stationary, this holds for the original solution (Tran, Lemma 1.48,
`chapter1-HJ.tex`, lines 2449–2454). -/
theorem static_viscous_contDiff_three (hn : 0 < n) (hε : 0 < ε)
    (hH : IsBoundedHamiltonian 3 H) (hw : ContDiff ℝ 2 w) (hw0 : ∃ A, ∀ x, |w x| ≤ A)
    (hw1 : ∃ G, ∀ x, ‖gradient w x‖ ≤ G) (hw2 : ∃ K, ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K)
    (heq : ∀ x, w x + H x (gradient w x) - ε * sbLap w x = 0) :
    ContDiff ℝ 3 w ∧ ∀ i : Fin n, ∃ M, ∀ x, ‖fderiv ℝ (fderiv ℝ (sbPd w i)) x‖ ≤ M := by
  obtain ⟨A, hA⟩ := hw0
  obtain ⟨G, hG⟩ := hw1
  obtain ⟨K, hK⟩ := hw2
  have hD : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (by norm_num)
  have hu : IsRegularHJSolution ε 1 H 1 (fun p => w p.1) A G K := by
    refine ⟨staticHeat_regular hw _, fun _ _ => hw, ?_,
      (hD.continuous.comp continuous_fst).continuousOn,
      ((hD.continuous_fderiv (by norm_num)).comp continuous_fst).continuousOn,
      fun x _ _ => (Real.norm_eq_abs _).trans_le (hA x), ?_, fun x _ _ => hK x⟩
    · intro p _
      change deriv (fun _ : ℝ => w p.1) p.2 - ε * sbLap w p.1 +
        1 * w p.1 + H p.1 (gradient w p.1) = 0
      rw [deriv_const]
      linarith [heq p.1]
    · intro x _ _
      change ‖fderiv ℝ w x‖ ≤ G
      rw [← norm_rieszSymm]
      exact hG x
  obtain ⟨C0, C1, C2, _, hc1, hc2, hb⟩ :=
    hH.exists_hamBounds (by decide : 2 ≤ 3) ((norm_nonneg _).trans (hG 0))
  have ht : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  refine ⟨hj_contDiff_three hn hε zero_le_one hH zero_lt_one hu hb hc1 hc2 ht, ?_⟩
  intro i
  have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by simp
  have h := ((hj_regularity_positive_time hn hε zero_le_one hH zero_lt_one hu hb hc1 hc2
    _ hi).2.1 1 ht).2
  exact ⟨_, h⟩

/-- Differentiate the heat representation of a stationary solution. If the derivative of
the forcing has the form of a linearized equation, positive-time regularity applies to it.
This is the second gain required in Tran, Lemma 1.48, lines 2449–2454. -/
private theorem staticHeat_gain (hn : 0 < n) (hε : 0 < ε) {A0 A1 A2 M L : ℝ}
    {v F : Eucl n → ℝ} {b : Eucl n → Eucl n} {c : Eucl n → ℝ} {B0 B1 C0 C1 : ℝ}
    (hv : InitialDatum v A0 A1 A2)
    (hF : IsDuhamelForcing (fun p : Eucl n × ℝ => F p.1) M L)
    (hc : LinCoeff ε (fun p => b p.1) (fun p => c p.1) B0 B1 C0 C1)
    (heq : ∀ x, 0 - ε * sbLap v x = F x) (i : Fin n)
    (hdir : ∀ x, sbPd F i x = -(sbPd v i x + fderiv ℝ (sbPd v i) x (b x) + c x)) :
    ContDiff ℝ 2 (sbPd v i) ∧ (∃ M, ∀ x, ‖fderiv ℝ (fderiv ℝ (sbPd v i)) x‖ ≤ M) := by
  let e := EuclideanSpace.single i (1 : ℝ)
  have he : ‖e‖ ≤ 1 := by simp [e]
  have hD : ContDiff ℝ 1 (fderiv ℝ v) := hv.contDiff.fderiv_right (by norm_num)
  have hpd : ContDiff ℝ 1 (sbPd v i) := (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp hD
  have hb : ∀ x, ‖sbPd v i x‖ ≤ A1 := fun x =>
    ((fderiv ℝ v x).le_opNorm e).trans
      ((mul_le_of_le_one_right (norm_nonneg _) he).trans (hv.bound1 x))
  have hdb : ∀ x, ‖fderiv ℝ (sbPd v i) x‖ ≤ A2 := by
    intro x
    rw [show fderiv ℝ (sbPd v i) x = (fderiv ℝ (fderiv ℝ v) x).flip e from
      (hasFDerivAt_fderiv_apply hv.contDiff x e).fderiv]
    exact norm_dx1_dir_le (u := fun p => v p.1) (t := 0) (x := x) (hv.bound2 x) he
  let g : Eucl n × ℝ → ℝ := fun p => F p.1
  have hrep := heat_viscous_duhamel_representation hn hε zero_lt_one hF.toOn
    hv.contDiff.continuous hv.bound0 (staticHeat_regular hv.contDiff 1)
    (fun p _ => by
      change deriv (fun _ : ℝ => v p.1) p.2 - ε * sbLap v p.1 = _
      rw [deriv_const]
      exact heq p.1) (fun _ => rfl)
    (B := A0) (fun x _ _ => (Real.norm_eq_abs _).symm.trans_le (hv.bound0 x))
  have hmild : ∀ T : ℝ, T ≤ 1 →
      IsMildLinear ε 1 (fun p => b p.1) (fun p => c p.1)
        (heatSemigroupExt ε (sbPd v i)) (fun p => sbPd v i p.1) T := by
    intro T hT x t ht
    have hs := fderiv_heatCauchy_eq (hv.contDiff.of_le (by norm_num)) hv.bound0 hv.bound1
      x (mul_pos hε ht.1)
    have hfun : v = fun z => heatCauchy v z (ε * t) + heatDuhamelBounded ε g z t :=
      funext fun z => hrep z t ⟨ht.1, ht.2.trans hT⟩
    have hd := hs.1.hasFDerivAt.add
      (hasFDerivAt_heatDuhamelBounded hε hF.cont hF.bound x ht.1)
    have hd' : fderiv ℝ v x e = heatCauchy (sbPd v i) x (ε * t) +
        heatDuhamelBounded ε (dirDeriv g e) x t := by
      have hu := (hv.contDiff.differentiable (by norm_num) x).hasFDerivAt
      have hu' : HasFDerivAt (fun z => heatCauchy v z (ε * t) + heatDuhamelBounded ε g z t)
          (fderiv ℝ v x) x := by rw [← hfun]; exact hu
      have h := congrArg (fun D : Eucl n →L[ℝ] ℝ => D e) (hu'.unique hd)
      simp only [add_apply] at h
      rw [h, hs.2.1 e, heatDuhamelBoundedGrad_apply hε hF x ht.1 e]
      rfl
    change fderiv ℝ v x e = heatSemigroupExt ε (sbPd v i) (x, t) + _
    rw [hd', heatSemigroupExt_of_pos ε _ x ht.1]
    congr 1
    apply heatDuhamelBounded_congr' ht.1.le _ x
    intro y s _ _
    change sbPd F i y = -(1 * sbPd v i y + fderiv ℝ (sbPd v i) y (b y) + c y)
    rw [one_mul, hdir]
  have h := lin_regularity_positive_time 1 hc zero_lt_one (w := fun p => sbPd v i p.1)
    (hpd.continuous.comp continuous_fst).continuousOn
    ((hpd.continuous_fderiv (by norm_num)).comp continuous_fst).continuousOn
    (fun x _ _ => hb x) (fun x _ _ => hdb x) (fun _ _ => hpd)
    (fun τ hτ => hmild (1 - τ) (sub_le_self _ hτ.1.le))
  have hr := h.2 1 ⟨zero_lt_one, le_rfl⟩
  exact ⟨hr.1, _, hr.2⟩

section Bounds

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem staticHeat_apply {a : Eucl n → E →L[ℝ] V} {z : Eucl n → E}
    (ha : ContDiff ℝ 1 a) (hz : ContDiff ℝ 1 z)
    (ba : ∃ A B : ℝ, ∀ x, ‖a x‖ ≤ A ∧ ‖fderiv ℝ a x‖ ≤ B)
    (bz : ∃ A B : ℝ, ∀ x, ‖z x‖ ≤ A ∧ ‖fderiv ℝ z x‖ ≤ B) :
    ∃ A B : ℝ, ∀ x, ‖a x (z x)‖ ≤ A ∧ ‖fderiv ℝ (fun y => a y (z y)) x‖ ≤ B := by
  obtain ⟨A, B, hab⟩ := ba
  obtain ⟨U, V', huz⟩ := bz
  have hA := (norm_nonneg _).trans (hab 0).1
  have hB := (norm_nonneg _).trans (hab 0).2
  refine ⟨A * U, A * V' + B * U, fun x => ⟨?_, ?_⟩⟩
  · exact ((a x).le_opNorm _).trans (mul_le_mul (hab x).1 (huz x).1 (norm_nonneg _) hA)
  · rw [fderiv_clm_apply (ha.differentiable (by norm_num) x) (hz.differentiable (by norm_num) x)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hab x).1 (huz x).2 (norm_nonneg _) hA)
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [ContinuousLinearMap.opNorm_flip]
      exact mul_le_mul (hab x).2 (huz x).1 (norm_nonneg _) hB

private theorem staticHeat_graph {K : ℝ} (hw : ContDiff ℝ 2 w)
    (hK : ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K)
    {a : Eucl n × Eucl n → E} (ha : ContDiff ℝ 1 a) {A B : ℝ}
    (hb : ∀ x, ‖a (x, gradient w x)‖ ≤ A ∧ ‖fderiv ℝ a (x, gradient w x)‖ ≤ B) :
    ∃ U V' : ℝ, ∀ x, ‖a (x, gradient w x)‖ ≤ U ∧
      ‖fderiv ℝ (fun y => a (y, gradient w y)) x‖ ≤ V' := by
  have hD : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (by norm_num)
  refine ⟨A, B * max 1 K, fun x => ⟨(hb x).1, ?_⟩⟩
  have hG : HasFDerivAt (fun y => (y, gradient w y)) (jacHam (fderiv ℝ (fderiv ℝ w) x)) x :=
    (hasFDerivAt_id x).prodMk ((rieszSymm n).hasFDerivAt.comp x
      (hD.differentiable (by norm_num) x).hasFDerivAt)
  have hd := ((ha.differentiable (by norm_num) _).hasFDerivAt.comp x hG).fderiv
  simp only [Function.comp_def] at hd
  rw [hd]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hb x).2
    (norm_jacHam_le (le_max_left _ _) ((hK x).trans (le_max_right _ _))) (norm_nonneg _)
    ((norm_nonneg _).trans (hb x).2))

private theorem staticHeat_pair {G K : ℝ} (hw : ContDiff ℝ 2 w)
    (hG : ∀ x, ‖gradient w x‖ ≤ G) (hK : ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K)
    (e : Eucl n) : ∃ A B : ℝ, ∀ x, ‖(e, gradient w x)‖ ≤ A ∧
      ‖fderiv ℝ (fun y => (e, gradient w y)) x‖ ≤ B := by
  have hD : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (by norm_num)
  refine ⟨max ‖e‖ G, max 0 K, fun x => ⟨?_, ?_⟩⟩
  · rw [Prod.norm_def]
    exact max_le_max le_rfl (hG x)
  · have hp : HasFDerivAt (fun y => (e, gradient w y))
        ((0 : Eucl n →L[ℝ] Eucl n).prod
          ((rieszSymm n).comp (fderiv ℝ (fderiv ℝ w) x))) x :=
      (hasFDerivAt_const e x).prodMk ((rieszSymm n).hasFDerivAt.comp x
        (hD.differentiable (by norm_num) x).hasFDerivAt)
    rw [hp.fderiv, ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero]
    refine max_le_max le_rfl ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_rieszSymm_le n)).trans (hK x)

end Bounds

private theorem staticHeat_gradient_pd (hw : ContDiff ℝ 2 w) (i : Fin n) (x : Eucl n) :
    gradient (sbPd w i) x =
      rieszSymm n (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single i 1)) := by
  rw [← rieszSymm_gradient]
  congr 1
  ext v
  exact (fderiv_fderiv_apply hw x v _).trans (fderiv_fderiv_symm hw x v _)

private theorem staticHeat_pd_datum {G K M : ℝ} (hw : ContDiff ℝ 3 w)
    (hG : ∀ x, ‖gradient w x‖ ≤ G) (hK : ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K)
    (i : Fin n) (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ (sbPd w i)) x‖ ≤ M) :
    InitialDatum (sbPd w i) G K M := by
  refine ⟨sbPd_contDiff hw i, fun x => ?_, fun x => ?_, hM⟩
  · have h := (fderiv ℝ w x).le_opNorm (EuclideanSpace.single i 1)
    rw [show ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 by simp, mul_one] at h
    exact h.trans (by rw [← norm_rieszSymm]; exact hG x)
  · rw [← norm_rieszSymm, rieszSymm_gradient, staticHeat_gradient_pd (hw.of_le (by norm_num)),
      norm_rieszSymm]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using hK x)

private theorem staticHeat_second_direction (hH : IsBoundedHamiltonian 3 H)
    (hw : ContDiff ℝ 2 w) {v : Eucl n → ℝ} (hv : ContDiff ℝ 2 v)
    (i : Fin n) (e x : Eucl n) :
    sbPd (fun y => -(v y + fderiv ℝ (hamF H) (y, gradient w y) (e, gradient v y))) i x =
      -(sbPd v i x + fderiv ℝ (sbPd v i) x
          (rieszSymm n (restrInr n (fderiv ℝ (hamF H) (x, gradient w x)))) +
        fderiv ℝ (fderiv ℝ (hamF H)) (x, gradient w x)
          (EuclideanSpace.single i 1, gradient (sbPd w i) x) (e, gradient v x)) := by
  let d := EuclideanSpace.single i (1 : ℝ)
  let M := fderiv ℝ (hamF H) (x, gradient w x)
  have hwD : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (by norm_num)
  have hvD : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hHD : ContDiff ℝ 1 (fderiv ℝ (hamF H)) := hH.contDiff.fderiv_right (by norm_num)
  have hz : HasFDerivAt (fun y => (y, gradient w y)) (jacHam (fderiv ℝ (fderiv ℝ w) x)) x :=
    (hasFDerivAt_id x).prodMk ((rieszSymm n).hasFDerivAt.comp x
      (hwD.differentiable (by norm_num) x).hasFDerivAt)
  have hz' : HasFDerivAt (fun y => (e, gradient v y))
      ((0 : Eucl n →L[ℝ] Eucl n).prod ((rieszSymm n).comp (fderiv ℝ (fderiv ℝ v) x))) x :=
    (hasFDerivAt_const e x).prodMk ((rieszSymm n).hasFDerivAt.comp x
      (hvD.differentiable (by norm_num) x).hasFDerivAt)
  have hcomp := ((hHD.differentiable (by norm_num) _).hasFDerivAt.comp x hz).clm_apply hz'
  have hd := ((hv.differentiable (by norm_num) x).hasFDerivAt.add hcomp).neg
  have hdot : M (0, rieszSymm n (fderiv ℝ (fderiv ℝ v) x d)) =
      fderiv ℝ (sbPd v i) x (rieszSymm n (restrInr n M)) := by
    unfold d
    rw [← staticHeat_gradient_pd hv i x, ← rieszSymm_gradient, ← inner_rieszSymm,
      real_inner_comm, inner_rieszSymm]
    rfl
  simp only [Function.comp_def] at hd
  refine (congrArg (fun L : Eucl n →L[ℝ] ℝ => L d) hd.fderiv).trans ?_
  simp only [neg_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearMap.flip_apply, jacHam, ContinuousLinearMap.id_apply]
  rw [staticHeat_gradient_pd hw i x, ← add_assoc]
  unfold M d at hdot
  rw [← hdot]
  rfl

private theorem staticHeat_forcing {v a : Eucl n → ℝ} {A0 A1 A2 : ℝ}
    (hv : InitialDatum v A0 A1 A2) (ha : ContDiff ℝ 1 a)
    (hb : ∃ A B : ℝ, ∀ x, ‖a x‖ ≤ A ∧ ‖fderiv ℝ a x‖ ≤ B) :
    ∃ M L, IsDuhamelForcing (fun p : Eucl n × ℝ => -(v p.1 + a p.1)) M L := by
  obtain ⟨A, B, h⟩ := hb
  have hf : ContDiff ℝ 1 (fun x => -(v x + a x)) :=
    ((hv.contDiff.of_le (by norm_num)).add ha).neg
  refine ⟨A0 + A, A1 + B, (hf.continuous.comp continuous_fst), ?_, fun _ => hf,
    (hf.continuous_fderiv (by norm_num)).comp continuous_fst, ?_⟩
  · intro p
    rw [norm_neg]
    exact (norm_add_le _ _).trans (add_le_add (hv.bound0 p.1) (h p.1).1)
  · intro p
    change ‖fderiv ℝ (fun x => -(v x + a x)) p.1‖ ≤ _
    rw [fderiv_fun_neg, norm_neg, fderiv_fun_add (hv.contDiff.differentiable (by norm_num) p.1)
      (ha.differentiable (by norm_num) p.1)]
    exact (norm_add_le _ _).trans (add_le_add (hv.bound1 p.1) (h p.1).2)

private theorem staticHeat_coeff (hε : 0 < ε) {c : Eucl n → ℝ}
    {a : Eucl n → (Eucl n × Eucl n →L[ℝ] ℝ)} (ha : ContDiff ℝ 1 a)
    (ba : ∃ A B : ℝ, ∀ x, ‖a x‖ ≤ A ∧ ‖fderiv ℝ a x‖ ≤ B)
    (hc : ContDiff ℝ 1 c) (bc : ∃ A B : ℝ, ∀ x, ‖c x‖ ≤ A ∧ ‖fderiv ℝ c x‖ ≤ B) :
    ∃ B0 B1 C0 C1, LinCoeff ε (fun p => rieszSymm n (restrInr n (a p.1)))
      (fun p => c p.1) B0 B1 C0 C1 := by
  let L := (rieszSymm n).comp (restrInr n)
  have hL : ContDiff ℝ 1 (fun x : Eucl n => L) := contDiff_const
  have bL : ∃ A B : ℝ, ∀ x : Eucl n, ‖L‖ ≤ A ∧ ‖fderiv ℝ (fun _ : Eucl n => L) x‖ ≤ B :=
    ⟨‖L‖, 0, fun _ => ⟨le_rfl, by simp⟩⟩
  obtain ⟨B0, B1, hb⟩ := staticHeat_apply hL ha bL ba
  obtain ⟨C0, C1, hc'⟩ := bc
  have hD := hL.clm_apply ha
  exact ⟨B0, B1, C0, C1, hε, (norm_nonneg _).trans (hb 0).1,
    (norm_nonneg _).trans (hb 0).2, (norm_nonneg _).trans (hc' 0).1,
    (norm_nonneg _).trans (hc' 0).2, (hD.continuous.comp continuous_fst).continuousOn,
    fun _ _ => hD, ((hD.continuous_fderiv (by norm_num)).comp continuous_fst).continuousOn,
    fun x _ _ => (hb x).1, fun x _ _ => (hb x).2,
    (hc.continuous.comp continuous_fst).continuousOn, fun _ _ => hc,
    ((hc.continuous_fderiv (by norm_num)).comp continuous_fst).continuousOn,
    fun x _ _ => (hc' x).1, fun x _ _ => (hc' x).2⟩

private theorem staticHeat_ham_bounds (hH : IsBoundedHamiltonian 3 H)
    {G : ℝ} (hG : ∀ x, ‖gradient w x‖ ≤ G) :
    ∃ C, ∀ x, ‖fderiv ℝ (hamF H) (x, gradient w x)‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (hamF H)) (x, gradient w x)‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (hamF H))) (x, gradient w x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hH.bounded G
  refine ⟨C, fun x => ?_⟩
  have h := hC x _ (hG x)
  refine ⟨?_, ?_, ?_⟩
  · rw [← norm_iteratedFDeriv_one]
    exact h 1 (by decide)
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h 2 (by decide)
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact h 3 le_rfl

private theorem staticHeat_second_pd (hn : 0 < n) (hε : 0 < ε) (hH : IsBoundedHamiltonian 3 H)
    (hw : ContDiff ℝ 3 w) {G K : ℝ} (hG : ∀ x, ‖gradient w x‖ ≤ G)
    (hK : ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K)
    (hM : ∀ i : Fin n, ∃ M, ∀ x, ‖fderiv ℝ (fderiv ℝ (sbPd w i)) x‖ ≤ M)
    (heq : ∀ x, w x + H x (gradient w x) - ε * sbLap w x = 0) (i j : Fin n) :
    ContDiff ℝ 2 (sbPd (sbPd w i) j) ∧
      ∃ M, ∀ x, ‖fderiv ℝ (fderiv ℝ (sbPd (sbPd w i) j)) x‖ ≤ M := by
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  let e := EuclideanSpace.single i (1 : ℝ)
  let Z := fun k x => (EuclideanSpace.single k (1 : ℝ), gradient (sbPd w k) x)
  have hZ : ∀ k, ContDiff ℝ 1 (Z k) := fun k => contDiff_const.prodMk
    ((rieszSymm n).contDiff.comp ((sbPd_contDiff hw k).fderiv_right (by norm_num)))
  have bZ : ∀ k, ∃ A B : ℝ, ∀ x, ‖Z k x‖ ≤ A ∧ ‖fderiv ℝ (Z k) x‖ ≤ B := by
    intro k
    obtain ⟨M, hM'⟩ := hM k
    have hk := staticHeat_pd_datum hw hG hK k hM'
    exact staticHeat_pair hk.contDiff (G := K)
      (fun x => by rw [← rieszSymm_gradient, norm_rieszSymm]; exact hk.bound1 x) hM' _
  obtain ⟨Mi, hMi⟩ := hM i
  have hv := staticHeat_pd_datum hw hG hK i hMi
  have hz : ContDiff ℝ 1 (fun x => (x, gradient w x)) :=
    contDiff_id.prodMk ((rieszSymm n).contDiff.comp (hw2.fderiv_right (by norm_num)))
  have hdH : ContDiff ℝ 2 (fderiv ℝ (hamF H)) := hH.contDiff.fderiv_right (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ (hamF H)) := hdH.of_le (by norm_num)
  have hQ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (hamF H))) := hdH.fderiv_right (by norm_num)
  obtain ⟨C, hC⟩ := staticHeat_ham_bounds hH hG
  have bD := staticHeat_graph hw2 hK hD (A := C) (B := C) (fun x => ⟨(hC x).1, (hC x).2.1⟩)
  have bQ := staticHeat_graph hw2 hK hQ (A := C) (B := C) (fun x => (hC x).2)
  have hc := ((hQ.comp hz).clm_apply (hZ j)).clm_apply (hZ i)
  have bc := staticHeat_apply ((hQ.comp hz).clm_apply (hZ j)) (hZ i)
    (staticHeat_apply (hQ.comp hz) (hZ j) bQ (bZ j)) (bZ i)
  obtain ⟨_, _, _, _, hcoeff⟩ := staticHeat_coeff hε (hD.comp hz) bD hc bc
  obtain ⟨_, _, hF⟩ := staticHeat_forcing hv ((hD.comp hz).clm_apply (hZ i))
    (staticHeat_apply (hD.comp hz) (hZ i) bD (bZ i))
  refine staticHeat_gain hn hε hv hF hcoeff ?_ j
    (staticHeat_second_direction hH hw2 hv.contDiff j e)
  intro x
  have h := static_bernstein_linearized (hH.contDiff.of_le (by norm_num)) hw heq x i
  change 0 - ε * sbLap (sbPd w i) x = -(sbPd w i x +
    fderiv ℝ (hamF H) (x, gradient w x) (EuclideanSpace.single i 1, gradient (sbPd w i) x))
  rw [staticHeat_gradient_pd hw2]
  rw [add_assoc, ← map_add] at h
  simp only [Prod.mk_add_mk, add_zero, zero_add] at h
  linarith

private theorem staticHeat_raise {m : ℕ} (hw : Differentiable ℝ w)
    (hp : ∀ i, ContDiff ℝ m (sbPd w i)) : ContDiff ℝ (m + 1 : ℕ) w := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
  refine ⟨hw, by simp, ?_⟩
  rw [contDiff_clm_apply_iff]
  intro e
  have he : e = ∑ i : Fin n, e i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [EuclideanSpace.single, Pi.single_apply]
  have hfun : (fun x => fderiv ℝ w x e) = fun x => ∑ i : Fin n, e i • sbPd w i x := by
    funext x
    conv_lhs => rw [he, map_sum]
    simp only [map_smul, sbPd]
  rw [hfun]
  exact ContDiff.sum fun i _ => (hp i).const_smul _

/-- The two differentiations in Tran, Lemma 1.48 (`lem: new estimate in convex setting`,
`chapter1-HJ.tex`, lines 2449–2454) are valid for a bounded classical solution with bounded
gradient and Hessian. Every third and fourth partial derivative is bounded. Only the first
three derivatives of the Hamiltonian on the gradient slab are needed. -/
theorem static_viscous_contDiff_four (hn : 0 < n) (hε : 0 < ε) (hH : IsBoundedHamiltonian 3 H)
    (hw : ContDiff ℝ 2 w) (hw0 : ∃ A, ∀ x, |w x| ≤ A) (hw1 : ∃ G, ∀ x, ‖gradient w x‖ ≤ G)
    (hw2 : ∃ K, ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K)
    (heq : ∀ x, w x + H x (gradient w x) - ε * sbLap w x = 0) :
    ContDiff ℝ 4 w ∧ (∀ i, ∃ M, ∀ x, ‖fderiv ℝ (fderiv ℝ (sbPd w i)) x‖ ≤ M) ∧
      ∀ i j, ∃ M, ∀ x, ‖fderiv ℝ (fderiv ℝ (sbPd (sbPd w i) j)) x‖ ≤ M := by
  obtain ⟨h3, hb⟩ := static_viscous_contDiff_three hn hε hH hw hw0 hw1 hw2 heq
  obtain ⟨_, hG⟩ := hw1
  obtain ⟨_, hK⟩ := hw2
  have h := staticHeat_second_pd hn hε hH h3 hG hK hb heq
  refine ⟨?_, hb, fun i j => (h i j).2⟩
  have hh : ∀ i, ContDiff ℝ (3 : ℕ) (sbPd w i) := fun i =>
    staticHeat_raise (m := 2) ((sbPd_contDiff h3 i).differentiable (by norm_num))
      (fun j => (h i j).1)
  exact staticHeat_raise (m := 3) (hw.differentiable (by norm_num)) hh

private theorem staticHeat_raise_bounds {m : ℕ} (hw : ContDiff ℝ m (fderiv ℝ w))
    (hp : ∀ i, ∃ C, ∀ x, ‖iteratedFDeriv ℝ m (sbPd w i) x‖ ≤ C) :
    ∃ C, ∀ x, ‖iteratedFDeriv ℝ (m + 1) w x‖ ≤ C := by
  choose C hC using hp
  have h0 : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (norm_nonneg _).trans (hC i 0)
  refine ⟨∑ i, C i, fun x => ?_⟩
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound h0 fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg h0 (by positivity)) fun e => ?_
  have he : e = ∑ i : Fin n, e i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [he, map_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, mul_comm, ← iteratedFDeriv_clm_apply_const_apply hw le_rfl]
  have h := (iteratedFDeriv ℝ m (sbPd w i) x).le_opNorm u
  exact mul_le_mul (h.trans (mul_le_mul_of_nonneg_right (hC i x) (by positivity)))
    (PiLp.norm_apply_le e i) (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans (hC i x)) (by positivity))

private theorem staticHeat_bound_two {f : Eucl n → ℝ}
    (hb : ∃ M, ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) :
    ∃ M, ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M := by
  obtain ⟨M, h⟩ := hb
  refine ⟨M, fun x => ?_⟩
  have e := h x
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] at e
  exact e

/-- Operator-norm form of the higher derivative bounds for Tran, Lemma 1.48
(`chapter1-HJ.tex`, lines 2449–2464). The constants need not be uniform in viscosity. -/
theorem static_viscous_higher_bounds (hn : 0 < n) (hε : 0 < ε) (hH : IsBoundedHamiltonian 3 H)
    (hw : ContDiff ℝ 2 w) (hw0 : ∃ A, ∀ x, |w x| ≤ A) (hw1 : ∃ G, ∀ x, ‖gradient w x‖ ≤ G)
    (hw2 : ∃ K, ∀ x, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K)
    (heq : ∀ x, w x + H x (gradient w x) - ε * sbLap w x = 0) :
    ContDiff ℝ 4 w ∧ (∃ K, ∀ x, ‖iteratedFDeriv ℝ 2 w x‖ ≤ K) ∧
      (∃ K, ∀ x, ‖iteratedFDeriv ℝ 3 w x‖ ≤ K) ∧ (∃ K, ∀ x, ‖iteratedFDeriv ℝ 4 w x‖ ≤ K) := by
  obtain ⟨h4, h3b, h4b⟩ := static_viscous_contDiff_four hn hε hH hw hw0 hw1 hw2 heq
  have hD : ContDiff ℝ 3 (fderiv ℝ w) := h4.fderiv_right (by norm_num)
  refine ⟨h4, staticHeat_bound_two hw2, ?_, ?_⟩
  · exact staticHeat_raise_bounds (m := 2) (hD.of_le (by norm_num))
      (fun i => staticHeat_bound_two (h3b i))
  · refine staticHeat_raise_bounds (m := 3) hD (fun i => ?_)
    have hp : ContDiff ℝ 3 (sbPd w i) := hD.clm_apply contDiff_const
    exact staticHeat_raise_bounds (m := 2) (hp.fderiv_right (by norm_num))
      (fun j => staticHeat_bound_two (h4b i j))

end PDEBase.HamiltonJacobi

end
