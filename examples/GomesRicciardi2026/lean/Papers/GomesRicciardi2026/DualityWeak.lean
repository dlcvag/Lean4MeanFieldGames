/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityMeasurable
import AnalysisBase.Convex.FiniteAction

/-!
# Weak duality and the lower bound of the primal value (`gap:properness`)

Record: `docs/proposals/GR-DUALITY-2.md`. The paper applies the Fenchel–Rockafellar
theorem to `inf_{v ∈ 𝓘} 𝓘(v)` without saying that the infimum is finite (1183–1186, 1119–1120); the
theorem gives a dual maximizer only if it is. A finite lower bound follows from **weak duality
with any finite-action competitor**, which this file proves:

* `fstar_action_ge`: the pointwise Fenchel–Young inequality
  `-(m v_t + w ⬝ ∇v) ≤ F^*(-v_t + H(x,∇v)) + F(m) + m L(x,w/m)` (for `m ≥ 0`);
* `weak_duality`: if `(m,w)` has finite action and satisfies the continuity equation against the
  `C¹` tests vanishing at `T` (the only tests available for `C¹` primal functions), then
  `-𝓜(m,w) ≤ 𝓘(v)` for every `v ∈ 𝓘`;
* `primal_lower_bound`: hence the primal value is `> -∞` as soon as one such competitor exists.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-! ### Derivatives of a `C¹` pair -/

theorem C1Cyl.der_sub (v w : C1Cyl a b T) (z : SpaceTime N) :
    (v - w).der z = v.der z - w.der z := by
  by_cases hz : z ∈ closedCylinder a b T <;> simp [C1Cyl.der, extendDeriv, hz]

theorem C1Cyl.dt_sub (v w : C1Cyl a b T) (z : SpaceTime N) : (v - w).dt z = v.dt z - w.dt z := by
  simp [C1Cyl.dt, C1Cyl.der_sub]

theorem C1Cyl.grad_sub (v w : C1Cyl a b T) (z : SpaceTime N) :
    (v - w).grad z = v.grad z - w.grad z := by
  funext i
  simp [C1Cyl.grad, C1Cyl.der_sub]

theorem C1Cyl.val_sub (v w : C1Cyl a b T) (z : SpaceTime N) :
    (v - w).val z = v.val z - w.val z := by
  by_cases hz : z ∈ closedCylinder a b T <;> simp [C1Cyl.val, extendByZero, hz]

theorem norm_unit_time_le : ‖((1 : ℝ), (0 : Point N))‖ ≤ 1 := by
  simp [Prod.norm_def]

theorem norm_unit_space_le (i : Fin N) : ‖((0 : ℝ), (Pi.single i 1 : Point N))‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le (by simp) ?_
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  by_cases hk : k = i <;> simp [hk]

theorem C1Cyl.norm_der_le (v : C1Cyl a b T) (z : SpaceTime N) : ‖v.der z‖ ≤ ‖v‖ := by
  by_cases hz : z ∈ closedCylinder a b T
  · rw [C1Cyl.der_of_mem v hz]
    calc ‖v.1.2 ⟨z, hz⟩‖ ≤ ‖v.1.2‖ := v.1.2.norm_coe_le_norm _
      _ ≤ ‖v.1‖ := norm_snd_le v.1
      _ = ‖v‖ := rfl
  · simp [C1Cyl.der, extendDeriv, hz]

theorem C1Cyl.abs_dt_le (v : C1Cyl a b T) (z : SpaceTime N) : |v.dt z| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs, C1Cyl.dt]
  calc ‖v.der z (1, 0)‖ ≤ ‖v.der z‖ * ‖((1 : ℝ), (0 : Point N))‖ := (v.der z).le_opNorm _
    _ ≤ ‖v‖ * 1 := mul_le_mul (v.norm_der_le z) norm_unit_time_le (norm_nonneg _) (norm_nonneg _)
    _ = ‖v‖ := mul_one _

theorem C1Cyl.abs_grad_le (v : C1Cyl a b T) (z : SpaceTime N) (i : Fin N) :
    |v.grad z i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs, C1Cyl.grad]
  calc ‖v.der z (0, Pi.single i 1)‖ ≤ ‖v.der z‖ * ‖((0 : ℝ), (Pi.single i 1 : Point N))‖ :=
        (v.der z).le_opNorm _
    _ ≤ ‖v‖ * 1 := mul_le_mul (v.norm_der_le z) (norm_unit_space_le i) (norm_nonneg _)
        (norm_nonneg _)
    _ = ‖v‖ := mul_one _

theorem C1Cyl.continuousOn_der_apply (v : C1Cyl a b T) (y : SpaceTime N) :
    ContinuousOn (fun z => v.der z y) (closedCylinder a b T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (closedCylinder a b T).domRestrict (fun z => v.der z y) =
      fun z : ↥(closedCylinder a b T) => v.1.2 z y := by
    funext z; simp [Set.domRestrict, C1Cyl.der_of_mem v z.2]
  rw [this]
  exact (ContinuousLinearMap.apply ℝ ℝ y).continuous.comp v.1.2.continuous

theorem C1Cyl.aestronglyMeasurable_der_apply (v : C1Cyl a b T) (y : SpaceTime N) :
    AEStronglyMeasurable (fun z => v.der z y) (cylMeasure a b T) := by
  have h := ContinuousOn.aestronglyMeasurable (μ := volume) (v.continuousOn_der_apply y)
    (measurableSet_closedCylinder a b T)
  exact h.mono_measure (Measure.restrict_mono (cylinder_subset_closedCylinder a b T) le_rfl)

/-! ### The pointwise Fenchel–Young inequality -/

section Pointwise

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)

include hp

/-- **Pointwise weak duality** (paper 1255–1261, the inequality behind `dualityA`). For `z` in the
open cylinder, `m ≥ 0`, any flux `w`, `p = ∇v` and `s₀ = v_t`:
`-(m s₀ + w ⬝ p) ≤ F^*(-s₀ + H(z,p)) + F(m) + m L(z,w/m)`, with the vacuum convention. -/
theorem fstar_action_ge {z : SpaceTime N} (hz : z ∈ cylinder a b T) {m : ℝ} (hm : 0 ≤ m)
    (w p : Point N) (s0 : ℝ) :
    ((-(m * s0 + w ⬝ p) : ℝ) : EReal) ≤
      ((Fstar f z.1 z.2 (-s0 + H z.2 p) : ℝ) : EReal) + actionDens f H z m w := by
  have ht : z.1 ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self hz.1
  have hx : z.2 ∈ boxOpen a b := hz.2
  have FY := fenchel_young_F hp ht hx hm (-s0 + H z.2 p)
  have hFs := Fstar_nonneg hp ht hx (-s0 + H z.2 p)
  unfold actionDens
  by_cases hmpos : 0 < m
  · rw [perspective_of_pos _ hmpos, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hv : WithLp.ofLp (m⁻¹ • toE w) = m⁻¹ • w := by simp [toE]
    have hy : p ⬝ (-(m⁻¹ • w)) - H z.2 p ≤ LagE H z.2 (m⁻¹ • toE w) := by
      unfold LagE
      rw [hv]
      exact le_ciSup (Hstar_bddAbove hp hx (-(m⁻¹ • w))) p
    have e : p ⬝ (-(m⁻¹ • w)) = -(m⁻¹ * (p ⬝ w)) := by
      rw [dotProduct_neg, dotProduct_smul, smul_eq_mul]
    rw [e] at hy
    have h2 := mul_le_mul_of_nonneg_left hy hm
    have h3 : m * (-(m⁻¹ * (p ⬝ w)) - H z.2 p) = -(p ⬝ w) - m * H z.2 p := by
      field_simp
    have h4 : w ⬝ p = p ⬝ w := dotProduct_comm _ _
    nlinarith
  · have hm0 : m = 0 := le_antisymm (not_lt.mp hmpos) hm
    subst hm0
    by_cases hw : w = 0
    · subst hw
      have h0 : perspective (LagE H z.2) ((0 : ℝ), toE (0 : Point N)) = 0 := by
        have : ((0 : ℝ), toE (0 : Point N)) = (0 : ℝ × EuclideanSpace ℝ (Fin N)) := by
          ext <;> simp [toE]
        rw [this, perspective_zero]
      rw [h0, ← EReal.coe_zero, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      simpa [Fprim_zero] using hFs
    · have hne : ((0 : ℝ), toE w) ≠ (0 : ℝ × EuclideanSpace ℝ (Fin N)) := by
        intro h
        apply hw
        have h' : toE w = toE (0 : Point N) := (congrArg Prod.snd h).trans (by simp [toE])
        exact toE_injective h'
      rw [perspective_of_not_pos _ (lt_irrefl 0) hne]
      simp

end Pointwise

/-- Integrability of `m ξ_t + w ⬝ ∇ξ` for a `C¹` pair `ξ` and integrable `m`, `w`. -/
theorem integrable_pairing {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}
    (hmI : Integrable m (cylMeasure a b T))
    (hwI : ∀ i, Integrable (fun z => w z i) (cylMeasure a b T)) (v : C1Cyl a b T) :
    Integrable (fun z => m z * v.dt z + w z ⬝ v.grad z) (cylMeasure a b T) := by
  refine Integrable.add ?_ ?_
  · exact hmI.mul_bdd (v.aestronglyMeasurable_der_apply _) (c := ‖v‖)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact v.abs_dt_le z)
  · unfold dotProduct
    refine integrable_finsetSum _ fun i _ => ?_
    exact (hwI i).mul_bdd (c := ‖v‖)
      (v.aestronglyMeasurable_der_apply (0, Pi.single i 1))
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact v.abs_grad_le z i)

theorem ereal_lb {c P : ℝ} {y : EReal} (hy : y ≠ ⊥) (h : ((-c : ℝ) : EReal) ≤ (P : EReal) + y) :
    ((-P - c : ℝ) : EReal) ≤ y := by
  induction y using EReal.rec with
  | bot => exact absurd rfl hy
  | top => exact le_top
  | coe g =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (by linarith)

section WeakDuality

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)

include hp hpos

/-- **Weak duality** (the easy half of `dualityA`; paper 1255–1262). Let `(m,w)` be an integrable
pair, `m ≥ 0`, satisfying the continuity equation against every `C¹` test vanishing at `T`, with
finite action. Then `-𝓜(m,w) ≤ 𝓘(v)` for every `v ∈ C¹(Q̄_T)` with `v(T,·) = u_T`. `x₀` is the
terminal datum. Uses `m₀, j ≤ Cd` (through `Λ`) and the hypotheses `item2`, `item3` (through the
Fenchel–Young inequalities and the bounds on `F^*`). -/
theorem weak_duality {x₀ : C1Cyl a b T}
    (hx0v : ∀ z ∈ closedCylinder a b T, x₀.val z = uT z.2)
    (hx0t : ∀ z ∈ closedCylinder a b T, x₀.dt z = 0)
    (hx0g : ∀ z ∈ cylinder a b T, x₀.grad z = gradField uT z.2)
    {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}
    (hmm : Measurable m) (hwm : Measurable w)
    (hmI : Integrable m (cylMeasure a b T))
    (hwI : ∀ i, Integrable (fun z => w z i) (cylMeasure a b T))
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z)
    (heq : ∀ ξ ∈ topVanish a b T,
      (∫ z, (m z * ξ.dt z + w z ⬝ ξ.grad z) ∂(cylMeasure a b T))
        + lamFun a b T m0 j ξ = 0)
    (hfin : actionM a b T f H m0 j uT m w < ⊤)
    {v : C1Cyl a b T} (hv : v ∈ termSet a b T uT) :
    -(actionM a b T f H m0 j uT m w) ≤ ((primalI f H m0 j v : ℝ) : EReal) := by
  classical
  set μ := cylMeasure a b T with hμ
  obtain ⟨Λ, hΛ⟩ := exists_Lam hp hpos (T := T)
  obtain ⟨hPint, hGG⟩ := GG_Aop_eq hp v
  set P : SpaceTime N → ℝ := fun z => Fstar f z.1 z.2 (-(v.dt z) + H z.2 (v.grad z)) with hP
  set c : SpaceTime N → ℝ := fun z => m z * v.dt z + w z ⬝ v.grad z with hc
  have hcI : Integrable c μ := integrable_pairing hmI hwI v
  set G : SpaceTime N → EReal := fun z => actionDens f H z (m z) (w z) with hG
  have hae_cyl : ∀ᵐ z ∂μ, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
  -- pointwise inequality
  have hpt : ∀ᵐ z ∂μ, ((-(c z) : ℝ) : EReal) ≤ (P z : EReal) + G z := by
    filter_upwards [hae_cyl, hm0] with z hz hmz
    exact fstar_action_ge hp hz hmz (w z) (v.grad z) (v.dt z)
  -- the extended integral of the density is finite
  have hA : erealIntegral μ G < ⊤ := by
    by_contra hcon
    have h' : erealIntegral μ G = ⊤ := not_lt_top_iff.mp hcon
    unfold actionM at hfin
    rw [h'] at hfin
    simp at hfin
  -- measurable representative
  set Gc : SpaceTime N → EReal := fun z => (Fcut a b T f z (m z) : EReal) +
    perspective (Lcut a b H z) (m z, toE (w z)) with hGc
  have hGcm : Measurable Gc :=
    measurable_action (Fcut a b T f) (Lcut a b H) (Fcut_measurable hp) (Lcut_measurable hp) m
      (fun z => toE (w z)) hmm ((PiLp.continuous_toLp 2 _).measurable.comp hwm)
  have hGGc : G =ᵐ[μ] Gc := by
    filter_upwards [hae_cyl, hm0] with z hz hmz
    have h1 : Fcut a b T f z (m z) = Fprim f z.1 z.2 (m z) := by
      simp [Fcut, hz, max_eq_left hmz]
    have h2 : Lcut a b H z = LagE H z.2 := by
      funext v; simp [Lcut, hz.2]
    simp only [hG, hGc, actionDens, h1, h2]
  have hAc : erealIntegral μ Gc < ⊤ := by rwa [← erealIntegral_congr_ae hGGc]
  have hGne : ∀ z, G z ≠ ⊥ := fun z => by
    simp only [hG, actionDens]
    intro h
    exact perspective_ne_bot _ _ (by
      rcases EReal.add_eq_bot_iff.mp h with h | h
      · exact absurd h (EReal.coe_ne_bot _)
      · exact h)
  have hbd : ∀ᵐ z ∂μ, ((-P z - c z : ℝ) : EReal) ≤ Gc z := by
    filter_upwards [hpt, hGGc] with z h1 h2
    rw [← h2]
    exact ereal_lb (hGne z) h1
  obtain ⟨hGcfin, hGcint⟩ := ae_ne_top_integrable_of_erealIntegral_lt_top Gc hGcm
    (fun z => -P z - c z) ((hPint.neg).sub hcI) hbd hAc
  set g : SpaceTime N → ℝ := fun z => (Gc z).toReal with hg
  have hAg : erealIntegral μ G = ((∫ z, g z ∂μ : ℝ) : EReal) := by
    rw [erealIntegral_congr_ae hGGc]
    have : Gc =ᵐ[μ] fun z => (g z : EReal) := by
      filter_upwards [hGcfin, hbd] with z h1 h2
      exact (EReal.coe_toReal h1 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h2)).symm
    rw [erealIntegral_congr_ae this, erealIntegral_coe_eq _ hGcint]
  have hnn : ∀ᵐ z ∂μ, 0 ≤ g z + P z + c z := by
    filter_upwards [hpt, hGGc, hGcfin, hbd] with z h1 h2 h3 h4
    have h5 : G z = (g z : EReal) := by
      rw [h2]
      exact (EReal.coe_toReal h3 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h4)).symm
    rw [h5, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith
  have hint : 0 ≤ ∫ z, (g z + P z + c z) ∂μ := integral_nonneg_of_ae hnn
  have e1 : ∫ z, (g z + P z + c z) ∂μ = (∫ z, g z ∂μ) + (∫ z, P z ∂μ) + ∫ z, c z ∂μ := by
    rw [integral_add (f := fun z => g z + P z) (g := c) (hGcint.add hPint) hcI,
      integral_add (f := g) (g := P) hGcint hPint]
  rw [e1] at hint
  -- the continuity equation, tested with `v - x₀`
  have hξ : v - x₀ ∈ topVanish a b T := by
    intro z hzT
    have hxB : z.1.2 ∈ boxClosed a b := (show z.1 ∈ closedCylinder a b T from z.2).2
    have h1 : v.val z.1 = uT z.1.2 := by
      have h3 : v.val z.1 = v.val (T, z.1.2) := congrArg v.val (Prod.ext hzT rfl)
      rw [h3]; exact hv z.1.2 hxB
    have h2 : x₀.val z.1 = uT z.1.2 := hx0v z.1 z.2
    have : (v - x₀).1.1 z = v.val z.1 - x₀.val z.1 := by
      rw [C1Cyl.val_of_mem v z.2, C1Cyl.val_of_mem x₀ z.2]; rfl
    rw [this, h1, h2, sub_self]
  have hE := heq (v - x₀) hξ
  have hwg : Integrable (fun z => w z ⬝ gradField uT z.2) μ := by
    have := (integrable_pairing hmI hwI x₀).sub (hmI.mul_bdd (c := ‖x₀‖)
      (x₀.aestronglyMeasurable_der_apply _)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact x₀.abs_dt_le z))
    refine this.congr ?_
    filter_upwards [hae_cyl] with z hz
    simp only [Pi.sub_apply]
    rw [hx0g z hz]
    unfold C1Cyl.dt
    ring
  have hI1 : (∫ z, (m z * (v - x₀).dt z + w z ⬝ (v - x₀).grad z) ∂μ) =
      (∫ z, c z ∂μ) - ∫ z, w z ⬝ gradField uT z.2 ∂μ := by
    rw [← integral_sub hcI hwg]
    refine integral_congr_ae ?_
    filter_upwards [hae_cyl] with z hz
    rw [C1Cyl.dt_sub, C1Cyl.grad_sub, hx0t z (cylinder_subset_closedCylinder a b T hz),
      hx0g z hz, dotProduct_sub]
    simp only [hc]; ring
  have hlam0 : lamFun a b T m0 j x₀ = (∫ x, uT x * m0 x ∂(boxMeasure a b)) +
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
  have hΛsub : lamFun a b T m0 j (v - x₀) = lamFun a b T m0 j v - lamFun a b T m0 j x₀ := by
    have := map_sub Λ v x₀
    rw [hΛ, hΛ, hΛ] at this
    exact this
  rw [hI1, hΛsub, hlam0] at hE
  -- conclusion
  have hprimal : primalI f H m0 j v = (∫ z, P z ∂μ) - lamFun a b T m0 j v := by
    rw [primalI_eq hp v, hGG]
  unfold actionM
  rw [hAg, hprimal, ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  unfold terminalPairing
  linarith

end WeakDuality

end GomesRicciardiChallenge
end
