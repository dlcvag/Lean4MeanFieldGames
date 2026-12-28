/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityIdentify

/-!
# The dual maximizer as a pair `(m,w)` on the cylinder (paper 1255–1265)

Record: `docs/proposals/GR-DUALITY-2.md`. From the abstract maximizer of
`dual_maximizer_affine` (a functional on `C(Q̄_T; ℝ^{N+1})` represented by signed measures
`ν₀,…,ν_N ≪ muK`) this file builds the pair `m = -dν₀/dμ`, `w = -(dν₁/dμ,…,dν_N/dμ)` on the open
cylinder and proves everything about it that does not need the Lipschitz tests:

* `m`, `w` are measurable and integrable, `m ≥ 0` a.e., `m ∈ L^q`, `w ∈ L^β` with the paper's
  `β = qr/(qr-q+1)` (finite action: `finite_action_memLp`);
* the continuity equation holds against **every `C¹` pair `ξ` with `ξ(T,·) = 0`**;
* the action `𝓜(m,w)` is finite and **`inf_{v ∈ 𝓘} 𝓘(v) = -𝓜(m,w)`**, given a finite primal value.

What is not here: the Lipschitz tests (`gap:affine-tests`, second half) and the minimality of
`(m,w)` in `𝓜` (it needs them), and the finiteness of the primal value (`gap:properness`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

theorem measurable_extendByZero (g : CylK a b T → ℝ) (hg : Measurable g) :
    Measurable (extendByZero (closedCylinder a b T) g) := by
  classical
  refine measurable_of_restrict_of_restrict_compl (measurableSet_closedCylinder a b T) ?_ ?_
  · have : (closedCylinder a b T).domRestrict (extendByZero (closedCylinder a b T) g) = g := by
      funext z; exact extendByZero_of_mem _ _ z.2
    rw [this]; exact hg
  · have : (closedCylinder a b T)ᶜ.domRestrict (extendByZero (closedCylinder a b T) g) =
        fun _ => 0 := by
      funext z
      have hz : z.1 ∉ closedCylinder a b T := z.2
      simp [Set.domRestrict, extendByZero, hz]
    rw [this]; exact measurable_const

theorem lamFun_datum (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x₀ : C1Cyl a b T}
    (hx0v : ∀ z ∈ closedCylinder a b T, x₀.val z = uT z.2) :
    lamFun a b T m0 j x₀ = (∫ x, uT x * m0 x ∂(boxMeasure a b)) +
      ∫ z, j z * uT z.2 ∂(lateralMeasure a b T) := by
  have hab : ∀ i, a i ≤ b i := fun i => (hp.box_nondeg i).le
  unfold lamFun
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [ae_boxOpen a b] with x hx
    rw [hx0v (0, x) ⟨⟨le_rfl, hp.time_pos.le⟩, boxOpen_subset a b hx⟩]
  · refine integral_congr_ae ?_
    filter_upwards [ae_lateralSet a b T hab] with z hz
    rw [hx0v z (lateralSet_subset a b T hz)]

section Pair

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)

include hp hpos

/-- **The dual maximizer as a pair on the cylinder** (paper 1219–1265, up to the Lipschitz tests).
Assume the primal value is finite from below (`gap:properness`). Then there are measurable
`m, w` on the cylinder, integrable, `m ≥ 0` a.e., `m ∈ L^q`, `w ∈ L^β` (`β = qr/(qr-q+1)`),
satisfying the continuity equation against every `C¹` test vanishing at `T`, of finite action, with
`inf_{v ∈ 𝓘} 𝓘(v) = -𝓜(m,w)`. -/
theorem dual_pair {x₀ : C1Cyl a b T}
    (hx0v : ∀ z ∈ closedCylinder a b T, x₀.val z = uT z.2)
    (hx0t : ∀ z ∈ closedCylinder a b T, x₀.dt z = 0)
    (hx0g : ∀ z ∈ cylinder a b T, x₀.grad z = gradField uT z.2)
    (hP : (⊥ : EReal) < primalValue a b T f H m0 j uT) :
    ∃ (m : SpaceTime N → ℝ) (w : SpaceTime N → Point N),
      Measurable m ∧ Measurable w ∧ Integrable m (cylMeasure a b T) ∧
      (∀ i, Integrable (fun z => w z i) (cylMeasure a b T)) ∧
      (∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z) ∧
      MemLp m (ENNReal.ofReal q) (cylMeasure a b T) ∧
      MemLp (fun z => toE (w z)) (ENNReal.ofReal (fluxExp q r)) (cylMeasure a b T) ∧
      (∀ ξ ∈ topVanish a b T,
        (∫ z, (m z * ξ.dt z + w z ⬝ ξ.grad z) ∂(cylMeasure a b T)) + lamFun a b T m0 j ξ = 0) ∧
      actionM a b T f H m0 j uT m w < ⊤ ∧
      primalValue a b T f H m0 j uT = -(actionM a b T f H m0 j uT m w) := by
  classical
  obtain ⟨Λ, hΛ⟩ := exists_Lam hp hpos (T := T)
  have hPV := primalValue_eq hp hpos hx0v Λ hΛ
  obtain ⟨r', q', ν, hν, hveq, hacν, hint, hr, hr2⟩ :=
    dual_maximizer_affine hp Λ x₀ (by rw [← hPV]; exact hP)
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_closedCylinder a b T)
  set μK := muK a b T with hμK
  let ρ : Fin (N + 1) → CylK a b T → ℝ := fun i x => (ν i).rnDeriv μK x
  let ρv : CylK a b T → EuclideanSpace ℝ (Fin (N + 1)) := fun x => WithLp.toLp 2 (fun i => ρ i x)
  let mK : CylK a b T → ℝ := fun x => -(ρ 0 x)
  let wE : CylK a b T → EuclideanSpace ℝ (Fin N) :=
    fun x => WithLp.toLp 2 (fun k => -(ρ k.succ x))
  let mS : SpaceTime N → ℝ := extendByZero (closedCylinder a b T) mK
  let wS : SpaceTime N → Point N := fun z k =>
    extendByZero (closedCylinder a b T) (fun x => -(ρ k.succ x)) z
  have hρm : ∀ i, Measurable (ρ i) := fun i => SignedMeasure.measurable_rnDeriv _ _
  have hρi : ∀ i, Integrable (ρ i) μK := fun i => SignedMeasure.integrable_rnDeriv _ _
  have hmS : ∀ x : CylK a b T, mS x.1 = mK x := fun x => extendByZero_of_mem _ _ x.2
  have hwS : ∀ (x : CylK a b T) (k : Fin N), wS x.1 k = -(ρ k.succ x) := fun x k =>
    extendByZero_of_mem _ (fun x => -(ρ k.succ x)) x.2
  have hmSm : Measurable mS := measurable_extendByZero _ (hρm 0).neg
  have hwSm : Measurable wS :=
    measurable_pi_iff.mpr fun k => measurable_extendByZero _ (hρm k.succ).neg
  -- the pairing
  have habs : ∀ i, ν i ≪ᵥ μK.toENNRealVectorMeasure := fun i =>
    (vectorAbsolutelyContinuous_iff μK (ν i)).mpr (hacν i)
  have hpair : ∀ u : C(CylK a b T, EuclideanSpace ℝ (Fin (N + 1))),
      q' u = ∫ x, inner ℝ (ρv x) (u x) ∂μK := fun u => by
    rw [hν u]
    exact pairing_eq_integral_inner (N + 1) μK ν habs u
  have hkey : ∀ (ξ : C1Cyl a b T) (x : CylK a b T),
      inner ℝ (ρv x) (Aop a b T ξ x) = -(mS x.1 * ξ.dt x.1 + wS x.1 ⬝ ξ.grad x.1) := by
    intro ξ x
    have h0 := Aop_zero ξ x
    have ht : ∀ k : Fin N, Aop a b T ξ x k.succ = ξ.grad x.1 k := fun k =>
      congrFun (Aop_tail ξ x) k
    simp only [PiLp.inner_apply, Fin.sum_univ_succ, h0, ht, hmS, hwS, mK, ρv, dotProduct,
      RCLike.inner_apply, conj_trivial]
    have hc : ∀ k : Fin N, ξ.grad x.1 k * ρ k.succ x = ρ k.succ x * ξ.grad x.1 k :=
      fun k => mul_comm _ _
    simp only [hc, neg_mul, Finset.sum_neg_distrib]
    ring
  have hqxi : ∀ ξ : C1Cyl a b T, q' (Aop a b T ξ) =
      -∫ z, (mS z * ξ.dt z + wS z ⬝ ξ.grad z) ∂(cylMeasure a b T) := fun ξ => by
    rw [hpair]
    simp_rw [hkey ξ]
    rw [integral_neg]
    congr 1
    exact integral_muK a b T (fun z => mS z * ξ.dt z + wS z ⬝ ξ.grad z)
  -- finite action
  obtain ⟨K1, hK1, hK1b⟩ := Fprim_growth hp
  obtain ⟨K2, hK2, hK2b⟩ := Hstar_growth_bddAbove hp
  have hKc : 0 < max K1 K2 := lt_max_of_lt_left hK1
  have hF : ∀ᵐ x ∂μK, ∀ s : ℝ, 0 ≤ s →
      (max K1 K2)⁻¹ * s ^ q - max K1 K2 ≤ Fprim f x.1.1 x.1.2 s := by
    filter_upwards [ae_muK_mem a b T] with x hx s hs
    have h := ((hK1b x.1.1 (Ioo_subset_Icc_self hx.1) x.1.2 hx.2).2 s hs).2.1
    have h1 : (max K1 K2)⁻¹ ≤ K1⁻¹ := inv_anti₀ hK1 (le_max_left _ _)
    have h2 : 0 ≤ s ^ q := Real.rpow_nonneg hs q
    have := mul_le_mul_of_nonneg_right h1 h2
    linarith [le_max_left K1 K2]
  have hL : ∀ᵐ x ∂μK, ∀ v : EuclideanSpace ℝ (Fin N),
      (max K1 K2)⁻¹ * ‖v‖ ^ conjExp r - max K1 K2 ≤ LagE H x.1.2 v := by
    filter_upwards [ae_muK_mem a b T] with x hx v
    have h := (hK2b x.1.2 hx.2 (-(WithLp.ofLp v))).2.1
    have hn : vnorm (-(WithLp.ofLp v)) = ‖v‖ := by
      rw [vnorm_eq_norm]
      have : toE (-(WithLp.ofLp v)) = -v := by ext; simp [toE]
      rw [this, norm_neg]
    rw [hn] at h
    have h1 : (max K1 K2)⁻¹ ≤ K2⁻¹ := inv_anti₀ hK2 (le_max_right _ _)
    have h2 : 0 ≤ ‖v‖ ^ conjExp r := Real.rpow_nonneg (norm_nonneg _) _
    have := mul_le_mul_of_nonneg_right h1 h2
    unfold LagE
    linarith [le_max_right K1 K2]
  have hpt : ∀ x : CylK a b T, x.1.2 ∈ boxOpen a b →
      conjugate (fun z => ((jG (a := a) (b := b) (T := T) f H x z : ℝ) : EReal))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) (ρv x)) =
      (Fprim f x.1.1 x.1.2 (mK x) : EReal) + perspective (LagE H x.1.2) (mK x, wE x) := by
    intro x hx
    rw [conjugate_jG_eq_action hp hx (ρv x)]
    have e2 : -(toE (tailE (ρv x))) = wE x := by ext k; simp [toE, tailE, ρv, wE]
    rw [e2]
  have hfin : erealIntegral μK (fun x =>
      (Fprim f x.1.1 x.1.2 (mK x) : EReal) + perspective (LagE H x.1.2) (mK x, wE x)) < ⊤ := by
    rw [erealIntegral_congr_ae (g := fun x => conjugate
      (fun z => ((jG (a := a) (b := b) (T := T) f H x z : ℝ) : EReal))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) (ρv x)))]
    · exact hint
    · filter_upwards [ae_muK_mem a b T] with x hx
      exact (hpt x hx.2).symm
  have hwEm : Measurable wE := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun k => (hρm k.succ).neg)
  obtain ⟨hnn, hmL, hwL, -⟩ := finite_action_memLp μK
    (fun x s => Fprim f x.1.1 x.1.2 s) (fun x v => LagE H x.1.2 v) q (conjExp r) (max K1 K2)
    hp.q_gt (one_lt_conjExp hp.r_gt) hKc hF hL mK wE (hρm 0).neg.aestronglyMeasurable
    hwEm.aestronglyMeasurable hfin
  -- transfer to the cylinder
  have hmSK : (mS ∘ Subtype.val) = mK := funext hmS
  have hwSK : ((fun z => toE (wS z)) ∘ Subtype.val) = wE := by
    funext x; ext k; simp [toE, hwS, wE]
  have hmL' : MemLp mS (ENNReal.ofReal q) (cylMeasure a b T) := by
    rw [← map_val_muK a b T, hemb.memLp_map_measure_iff, hmSK]; exact hmL
  have hflux : fluxExp q r = conjExp r * q / (conjExp r + q - 1) :=
    fluxExp_eq_conjExp_mul hp.q_gt hp.r_gt
  have hwL' : MemLp (fun z => toE (wS z)) (ENNReal.ofReal (fluxExp q r)) (cylMeasure a b T) := by
    rw [← map_val_muK a b T, hemb.memLp_map_measure_iff, hwSK, hflux]
    convert hwL using 3
    ring
  have hmI : Integrable mS (cylMeasure a b T) := by
    rw [← integrable_muK a b T mS]
    exact (hρi 0).neg.congr (Eventually.of_forall fun x => (hmS x).symm)
  have hwI : ∀ i, Integrable (fun z => wS z i) (cylMeasure a b T) := fun i => by
    rw [← integrable_muK a b T (fun z => wS z i)]
    exact (hρi i.succ).neg.congr (Eventually.of_forall fun x => (hwS x i).symm)
  have hmnn : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ mS z := by
    rw [← map_val_muK a b T, hemb.ae_map_iff]
    exact hnn.mono fun x hx => by rw [hmS]; exact hx.1
  -- the continuity equation against `C¹` tests
  have heq : ∀ ξ ∈ topVanish a b T,
      (∫ z, (mS z * ξ.dt z + wS z ⬝ ξ.grad z) ∂(cylMeasure a b T)) + lamFun a b T m0 j ξ = 0 := by
    intro ξ hξ
    have h1 := hveq ξ hξ
    rw [hqxi ξ, hΛ ξ] at h1
    linarith
  -- the value
  have hconjGG : conjugate (fun u : C(CylK a b T, EuclideanSpace ℝ (Fin (N + 1))) =>
      ((GG (a := a) (b := b) (T := T) f H u : ℝ) : EReal)) q' =
      erealIntegral μK (fun x => conjugate
        (fun z => ((jG (a := a) (b := b) (T := T) f H x z : ℝ) : EReal))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) (ρv x))) :=
    conjugate_continuous_integral_of_absolutelyContinuous μK
      (fun x z => jG (a := a) (b := b) (T := T) f H x z)
      (fun z => ((jG_measurable hp (T := T)).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (Eventually.of_forall (jG_continuous hp)) (jG_dominated hp (T := T)) q' ν hν hacν
  have hAeq : erealIntegral μK (fun x => conjugate
        (fun z => ((jG (a := a) (b := b) (T := T) f H x z : ℝ) : EReal))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) (ρv x))) =
      erealIntegral (cylMeasure a b T) (fun z => actionDens f H z (mS z) (wS z)) := by
    rw [← erealIntegral_map_val a b T (fun z => actionDens f H z (mS z) (wS z))]
    refine erealIntegral_congr_ae ?_
    filter_upwards [ae_muK_mem a b T] with x hx
    rw [hpt x hx.2]
    have e2 : toE (wS x.1) = wE x := by ext k; simp [toE, hwS, wE]
    simp only [actionDens, hmS, e2]
  have hAfin : erealIntegral (cylMeasure a b T) (fun z => actionDens f H z (mS z) (wS z)) < ⊤ := by
    rw [← hAeq]; exact hint
  have hTP : q' (Aop a b T x₀) - Λ x₀ = -(terminalPairing a b T m0 j uT wS) := by
    rw [hqxi x₀, hΛ x₀, lamFun_datum hp hx0v]
    have : (∫ z, (mS z * x₀.dt z + wS z ⬝ x₀.grad z) ∂(cylMeasure a b T)) =
        ∫ z, wS z ⬝ gradField uT z.2 ∂(cylMeasure a b T) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_cylinder a b T)] with z hz
      rw [hx0t z (cylinder_subset_closedCylinder a b T hz), hx0g z hz]
      simp
    rw [this]
    unfold terminalPairing
    ring
  refine ⟨mS, wS, hmSm, hwSm, hmI, hwI, hmnn, hmL', hwL', heq, ?_, ?_⟩
  · unfold actionM
    induction h : erealIntegral (cylMeasure a b T) (fun z => actionDens f H z (mS z) (wS z))
      using EReal.rec with
    | bot => simp
    | top => rw [h] at hAfin; exact absurd hAfin (lt_irrefl _)
    | coe g => rw [← EReal.coe_add]; exact EReal.coe_lt_top _
  · rw [hPV, hr, ← hr2, hTP, hconjGG, hAeq]
    unfold actionM
    rw [EReal.neg_add (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _)),
      EReal.coe_neg, sub_eq_add_neg, add_comm]
    rw [sub_eq_add_neg]

end Pair

end GomesRicciardiChallenge
end
