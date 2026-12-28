/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.PointwiseDefects
import Papers.GomesRicciardi2026.DualityWeak
import Papers.GomesRicciardi2026.RelaxedClass

/-!
# The dual inequality `cor:dual` for finite-action pairs (1801–1834)

Record: `docs/proposals/GR-POINTWISE.md`.

The paper's `cor:dual` says: for `(m,w) ∈ 𝓜` and `(v,α) ∈ 𝒦`,
`∫ v(0) m₀ + ∫∫ j v ≤ ∫ m(T) u_T + ∫∫ [m L(x,w/m) + m α]`, "if the right-hand side is bounded".
The proof regularizes `(v,α)` by `(v^ε, α^ε) ∈ 𝓘 × C^∞` (Lemma `regularization`), pairs `v^ε` with
the continuity equation, uses the pointwise bound `w ⬝ ∇v^ε + m H(x,∇v^ε) ≥ -m L(x, w/m)` and
passes to the limit with `(liminf)`.

This file proves everything except the recovery sequence, which is another packet:

* `integrable_mul_of_Lq`, `tendsto_integral_mul_of_Lp`: `∫ m α_k → ∫ m α` for `m ∈ L^q` and
  `α_k → α` in `L^{q'}` (Hölder);
* `pairing_identity`: for `v ∈ 𝓘` (a `C¹` function with `v(T) = u_T`) and `(m,w)` integrable with
  the continuity equation against the tests vanishing at `T`,
  `∫ (m v_t + w ⬝ ∇v) + ∫ v(0) m₀ + ∫∫ j v = terminalPairing` (the identity inside
  `weak_duality`);
* `dual_inequality_of_recovery`: **conditional** version of `cor:dual`. It assumes
  a recovery sequence `(v_k, α_k)` as explicit hypotheses: `v_k ∈ 𝓘`,
  `-∂_t v_k + H(x,∇v_k) ≤ α_k` pointwise in the open cylinder, `α_k ∈ L^{q'}`, `α_k → α` in
  `L^{q'}` (in the form `∫ |α_k - α|^{q'} → 0`), and the convergences of the two trace terms,
  `∫ v_k(0) m₀ → ∫ u0 m₀` and `∫∫ j v_k → ∫∫ j uLat`. It does **not** prove that such a sequence
  exists for `(v,α) ∈ 𝒦` (`P8`/`P10`, the recovery lemma, including the terminal trace question
  `Q7`; such a sequence is `joined_recovery`, `JoinedRecovery.lean`), and it needs no Fatou
  argument: the pointwise lower bound `-I_k ≥ -c_k - m α_k` is integrable for every `k`, so the
  limit passes through the plain integral of the finite function `m L(x,w/m)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-! ### Hölder -/

/-- `m α` is integrable for `m ∈ L^q`, `α ∈ L^{q'}` (Young's inequality pointwise). -/
theorem integrable_mul_of_Lq {μ : Measure (SpaceTime N)} (hq : 1 < q)
    {m α : SpaceTime N → ℝ} (hm : MemLp m (ENNReal.ofReal q) μ)
    (hα : MemLp α (ENNReal.ofReal (conjExp q)) μ) : Integrable (fun z => m z * α z) μ := by
  have hq' := one_lt_conjExp hq
  have hH := holderConjugate_conjExp hq
  have h1 := hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at h1
  have h2 := hα.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at h2
  have hG : Integrable (fun z => ‖m z‖ ^ q / q + ‖α z‖ ^ conjExp q / conjExp q) μ :=
    (h1.div_const _).add (h2.div_const _)
  refine hG.mono' (hm.aestronglyMeasurable.mul hα.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  exact Real.young_inequality_of_nonneg (norm_nonneg _) (norm_nonneg _) hH

/-- **Hölder continuity of the pairing**: if `m ∈ L^q`, `α_k, α ∈ L^{q'}` and
`∫ |α_k - α|^{q'} → 0` then `∫ m α_k → ∫ m α`. -/
theorem tendsto_integral_mul_of_Lp {μ : Measure (SpaceTime N)} (hq : 1 < q)
    {m α₀ : SpaceTime N → ℝ} {αk : ℕ → SpaceTime N → ℝ}
    (hm : MemLp m (ENNReal.ofReal q) μ) (hα₀ : MemLp α₀ (ENNReal.ofReal (conjExp q)) μ)
    (hαk : ∀ k, MemLp (αk k) (ENNReal.ofReal (conjExp q)) μ)
    (hconv : Tendsto (fun k => ∫ z, ‖αk k z - α₀ z‖ ^ conjExp q ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, m z * αk k z ∂μ) atTop (𝓝 (∫ z, m z * α₀ z ∂μ)) := by
  have hq' := one_lt_conjExp hq
  have hH := holderConjugate_conjExp hq
  set A : ℝ := ∫ z, ‖m z‖ ^ q ∂μ with hA
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hB0 : Tendsto (fun k => (∫ z, ‖αk k z - α₀ z‖ ^ conjExp q ∂μ) ^ (1 / conjExp q))
      atTop (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (1 / conjExp q)
      (Or.inr (by positivity))).tendsto).comp hconv
    rwa [Function.comp_def, Real.zero_rpow (by positivity)] at h
  have hlim : Tendsto (fun k => A ^ (1 / q) *
      (∫ z, ‖αk k z - α₀ z‖ ^ conjExp q ∂μ) ^ (1 / conjExp q)) atTop (𝓝 0) := by
    have := hB0.const_mul (A ^ (1 / q))
    rwa [mul_zero] at this
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim
  have hδ : MemLp (fun z => αk k z - α₀ z) (ENNReal.ofReal (conjExp q)) μ := (hαk k).sub hα₀
  have hi1 := integrable_mul_of_Lq hq hm (hαk k)
  have hi2 := integrable_mul_of_Lq hq hm hα₀
  rw [← integral_sub hi1 hi2]
  calc ‖∫ z, (m z * αk k z - m z * α₀ z) ∂μ‖
      ≤ ∫ z, ‖m z * αk k z - m z * α₀ z‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ z, ‖m z‖ * ‖αk k z - α₀ z‖ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [← mul_sub, norm_mul]
    _ ≤ _ := integral_mul_norm_le_Lp_mul_Lq hH hm hδ

/-! ### The pairing identity -/

section Pairing

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
include hp hpos

/-- **The pairing identity** (inside `weak_duality`, 1255–1262, and the first display of the proof
of `cor:dual`): if `(m,w)` is integrable with the continuity equation against the `C¹` tests that
vanish at `T`, then for every `v ∈ 𝓘`,
`∫ (m v_t + w ⬝ ∇v) + ∫ v(0) m₀ + ∫∫ j v = terminalPairing`. -/
theorem pairing_identity {x₀ : C1Cyl a b T}
    (hx0v : ∀ z ∈ closedCylinder a b T, x₀.val z = uT z.2)
    (hx0t : ∀ z ∈ closedCylinder a b T, x₀.dt z = 0)
    (hx0g : ∀ z ∈ cylinder a b T, x₀.grad z = gradField uT z.2)
    {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}
    (hmI : Integrable m (cylMeasure a b T))
    (hwI : ∀ i, Integrable (fun z => w z i) (cylMeasure a b T))
    (heq : ∀ ξ ∈ topVanish a b T,
      (∫ z, (m z * ξ.dt z + w z ⬝ ξ.grad z) ∂(cylMeasure a b T))
        + lamFun a b T m0 j ξ = 0)
    {v : C1Cyl a b T} (hv : v ∈ termSet a b T uT) :
    (∫ z, (m z * v.dt z + w z ⬝ v.grad z) ∂(cylMeasure a b T)) + lamFun a b T m0 j v =
      terminalPairing a b T m0 j uT w := by
  classical
  set μ := cylMeasure a b T with hμ
  obtain ⟨Λ, hΛ⟩ := exists_Lam hp hpos (T := T)
  set c : SpaceTime N → ℝ := fun z => m z * v.dt z + w z ⬝ v.grad z with hc
  have hcI : Integrable c μ := integrable_pairing hmI hwI v
  have hae_cyl : ∀ᵐ z ∂μ, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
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
  unfold terminalPairing
  linarith

end Pairing

/-! ### The conditional dual inequality -/

/-- If `0 ≤ y + s` in `EReal` with `y ≠ ⊥`, then `-s ≤ y`. -/
theorem ereal_neg_le_of_nonneg_add {s : ℝ} {y : EReal} (hy : y ≠ ⊥)
    (h : 0 ≤ y + ((s : ℝ) : EReal)) : ((-s : ℝ) : EReal) ≤ y := by
  induction y using EReal.rec with
  | bot => exact absurd rfl hy
  | top => exact le_top
  | coe g =>
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (by linarith)

section Dual

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
include hp hpos

/-- **The dual inequality `cor:dual`, conditional on a recovery sequence** (1801–1834).

Let `(m,w)` be a measurable integrable pair, `m ≥ 0`, satisfying the continuity equation against
the `C¹` tests vanishing at `T` (`heq`), with `m ∈ L^q` (it follows from finite action, `D1`) and
with finite Lagrangian cost `∫ m L(x,w/m) < ∞`. Let `d` be an element of `𝒦` and
`(v_k, α_k)` a recovery sequence for it, given by the following **hypotheses** (this lemma does
not prove their existence, which is the recovery lemma of the paper, `lem:regularization` and
`eq:liminf`):

* `v_k ∈ 𝓘` (a `C¹` function with `v_k(T) = u_T`) and `-∂_t v_k + H(x,∇v_k) ≤ α_k` in the open
  cylinder;
* `α_k ∈ L^{q'}` with `∫ |α_k - α|^{q'} → 0`;
* `∫ v_k(0) m₀ → ∫ u0 m₀` and `∫∫ j v_k → ∫∫ j uLat`, the traces of `d` (`d.u0`, `d.uLat`).

Conclusion (in `EReal`, the right side being finite since the Lagrangian cost is):
`∫ u0 m₀ + ∫∫ j uLat ≤ terminalPairing + ∫∫ m α + ∫∫ m L(x,w/m)`. -/
theorem dual_inequality_of_recovery {x₀ : C1Cyl a b T}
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
    (hmq : MemLp m (ENNReal.ofReal q) (cylMeasure a b T))
    (hL : erealIntegral (cylMeasure a b T)
      (fun z => perspective (LagE H z.2) (m z, toE (w z))) < ⊤)
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    {vk : ℕ → C1Cyl a b T} {αk : ℕ → SpaceTime N → ℝ}
    (hvk : ∀ k, vk k ∈ termSet a b T uT)
    (hHJ : ∀ k, ∀ z ∈ cylinder a b T, -((vk k).dt z) + H z.2 ((vk k).grad z) ≤ αk k z)
    (hαk : ∀ k, MemLp (αk k) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hαconv : Tendsto (fun k => ∫ z, ‖αk k z - d.α z‖ ^ conjExp q ∂(cylMeasure a b T))
      atTop (𝓝 0))
    (h0 : Tendsto (fun k => ∫ x, (vk k).val (0, x) * m0 x ∂(boxMeasure a b)) atTop
      (𝓝 (∫ x, d.u0 x * m0 x ∂(boxMeasure a b))))
    (hlat : Tendsto (fun k => ∫ z, j z * (vk k).val z ∂(lateralMeasure a b T)) atTop
      (𝓝 (∫ z, j z * d.uLat z ∂(lateralMeasure a b T)))) :
    (((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
        ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) : ℝ) : EReal) ≤
      ((terminalPairing a b T m0 j uT w + ∫ z, m z * d.α z ∂(cylMeasure a b T) : ℝ) : EReal)
        + erealIntegral (cylMeasure a b T)
          (fun z => perspective (LagE H z.2) (m z, toE (w z))) := by
  classical
  set μ := cylMeasure a b T with hμ
  have hq := hp.q_gt
  have hae_cyl : ∀ᵐ z ∂μ, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
  set Glag : SpaceTime N → EReal := fun z => perspective (LagE H z.2) (m z, toE (w z)) with hGlag
  set Gc : SpaceTime N → EReal := fun z => perspective (Lcut a b H z) (m z, toE (w z)) with hGc
  have hGcm : Measurable Gc := by
    have := measurable_action (fun (_ : SpaceTime N) (_ : ℝ) => (0 : ℝ)) (Lcut a b H)
      measurable_const (Lcut_measurable hp) m (fun z => toE (w z)) hmm
      ((PiLp.continuous_toLp 2 _).measurable.comp hwm)
    simpa using this
  have hGGc : Glag =ᵐ[μ] Gc := by
    filter_upwards [hae_cyl] with z hz
    have h2 : Lcut a b H z = LagE H z.2 := by
      funext v; simp [Lcut, hz.2]
    simp only [hGlag, hGc, h2]
  have hGne : ∀ z, Glag z ≠ ⊥ := fun z => perspective_ne_bot _ _
  have hGcne : ∀ᵐ z ∂μ, Gc z ≠ ⊥ := by
    filter_upwards [hGGc] with z hz
    rw [← hz]; exact hGne z
  have hLc : erealIntegral μ Gc < ⊤ := by rwa [← erealIntegral_congr_ae hGGc]
  -- the integrals `∫ c_k` and the pointwise bounds
  set c : ℕ → SpaceTime N → ℝ := fun k z => m z * (vk k).dt z + w z ⬝ (vk k).grad z with hc
  have hcI : ∀ k, Integrable (c k) μ := fun k => integrable_pairing hmI hwI (vk k)
  have hmαI : ∀ k, Integrable (fun z => m z * αk k z) μ :=
    fun k => integrable_mul_of_Lq hq hmq (hαk k)
  have hbd : ∀ k, ∀ᵐ z ∂μ, ((-(c k z + m z * αk k z) : ℝ) : EReal) ≤ Gc z := by
    intro k
    filter_upwards [hae_cyl, hm0, hGGc] with z hz hmz hzG
    have hx : z.2 ∈ boxOpen a b := hz.2
    have h1 := hamDefectE_nonneg hp hx hmz (w z) ((vk k).grad z)
    have h2 := ereal_neg_le_of_nonneg_add (hGne z) h1
    rw [hzG] at h2
    refine le_trans ?_ h2
    rw [EReal.coe_le_coe_iff]
    have h3 := mul_nonneg hmz (sub_nonneg.mpr (hHJ k z hz))
    simp only [hc]
    nlinarith
  obtain ⟨hGcfin, hGcint⟩ := ae_ne_top_integrable_of_erealIntegral_lt_top Gc hGcm
    (fun z => -(c 0 z + m z * αk 0 z)) ((hcI 0).add (hmαI 0)).neg (hbd 0) hLc
  set g : SpaceTime N → ℝ := fun z => (Gc z).toReal with hg
  have hAg : erealIntegral μ Glag = ((∫ z, g z ∂μ : ℝ) : EReal) := by
    rw [erealIntegral_congr_ae hGGc]
    have : Gc =ᵐ[μ] fun z => (g z : EReal) := by
      filter_upwards [hGcfin, hGcne] with z h1 h2
      exact (EReal.coe_toReal h1 h2).symm
    rw [erealIntegral_congr_ae this, erealIntegral_coe_eq _ hGcint]
  -- for each `k`
  have hk : ∀ k, (∫ x, (vk k).val (0, x) * m0 x ∂(boxMeasure a b)) +
      (∫ z, j z * (vk k).val z ∂(lateralMeasure a b T)) ≤
      terminalPairing a b T m0 j uT w + (∫ z, m z * αk k z ∂μ) + ∫ z, g z ∂μ := by
    intro k
    have hPI := pairing_identity hp hpos hx0v hx0t hx0g hmI hwI heq (hvk k)
    have hle : ∫ z, -(c k z + m z * αk k z) ∂μ ≤ ∫ z, g z ∂μ := by
      refine integral_mono_ae ((hcI k).add (hmαI k)).neg hGcint ?_
      filter_upwards [hbd k, hGcfin, hGcne] with z h1 h2 h3
      have := EReal.toReal_le_toReal h1 (EReal.coe_ne_bot _) h2
      rw [EReal.toReal_coe] at this
      exact this
    rw [integral_neg, integral_add (hcI k) (hmαI k)] at hle
    unfold lamFun at hPI
    simp only [hc] at hle
    linarith
  -- the limit
  have hlim : Tendsto (fun k => ((∫ x, (vk k).val (0, x) * m0 x ∂(boxMeasure a b)) +
      (∫ z, j z * (vk k).val z ∂(lateralMeasure a b T))) - ∫ z, m z * αk k z ∂μ) atTop
      (𝓝 (((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
        ∫ z, j z * d.uLat z ∂(lateralMeasure a b T)) - ∫ z, m z * d.α z ∂μ)) :=
    (h0.add hlat).sub (tendsto_integral_mul_of_Lp hq hmq hd.alpha_mem hαk hαconv)
  have hfin : ((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
        ∫ z, j z * d.uLat z ∂(lateralMeasure a b T)) - ∫ z, m z * d.α z ∂μ ≤
      terminalPairing a b T m0 j uT w + ∫ z, g z ∂μ :=
    le_of_tendsto' hlim fun k => by linarith [hk k]
  rw [hAg, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

omit hpos in
/-- **Finite action gives the hypotheses of the conditional dual inequality** (`D1`, `D4`;
`prop_regM`, 913–967): if `𝓜(m,w) < ⊤`, then `m ∈ L^q` and the Lagrangian cost
`∫ m L(x,w/m)` is `< ⊤` (it is a finite real integral, since `F(m)` is integrable for `m ∈ L^q`
and the cost is bounded below by `-m H(x,0)`). -/
theorem finite_action_dual_data
    {m : SpaceTime N → ℝ} {w : SpaceTime N → Point N}
    (hmm : Measurable m) (hwm : Measurable w)
    (hm0 : ∀ᵐ z ∂(cylMeasure a b T), 0 ≤ m z)
    (hfin : actionM a b T f H m0 j uT m w < ⊤) :
    MemLp m (ENNReal.ofReal q) (cylMeasure a b T) ∧
      erealIntegral (cylMeasure a b T)
        (fun z => perspective (LagE H z.2) (m z, toE (w z))) < ⊤ := by
  classical
  set μ := cylMeasure a b T with hμ
  have : IsFiniteMeasure μ :=
    ⟨by
      rw [hμ, Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono (cylinder_subset_closedCylinder a b T))
        (isCompact_closedCylinder a b T).measure_lt_top⟩
  have hq := hp.q_gt
  have hae_cyl : ∀ᵐ z ∂μ, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
  set G : SpaceTime N → EReal := fun z => actionDens f H z (m z) (w z) with hG
  have hA : erealIntegral μ G < ⊤ := by
    by_contra hcon
    have h' : erealIntegral μ G = ⊤ := not_lt_top_iff.mp hcon
    unfold actionM at hfin
    rw [h'] at hfin
    simp at hfin
  -- `m ∈ L^q`
  obtain ⟨K1, hK1, hK1b⟩ := Fprim_growth hp
  obtain ⟨K2, hK2, hK2b⟩ := Hstar_growth_bddAbove hp
  have hKc : 0 < max K1 K2 := lt_max_of_lt_left hK1
  have hF : ∀ᵐ z ∂μ, ∀ s : ℝ, 0 ≤ s →
      (max K1 K2)⁻¹ * s ^ q - max K1 K2 ≤ Fprim f z.1 z.2 s := by
    filter_upwards [hae_cyl] with z hz s hs
    have h := ((hK1b z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2).2 s hs).2.1
    have h1 : (max K1 K2)⁻¹ ≤ K1⁻¹ := inv_anti₀ hK1 (le_max_left _ _)
    have h2 : 0 ≤ s ^ q := Real.rpow_nonneg hs q
    have := mul_le_mul_of_nonneg_right h1 h2
    linarith [le_max_left K1 K2]
  have hL : ∀ᵐ z ∂μ, ∀ v : EuclideanSpace ℝ (Fin N),
      (max K1 K2)⁻¹ * ‖v‖ ^ conjExp r - max K1 K2 ≤ LagE H z.2 v := by
    filter_upwards [hae_cyl] with z hz v
    have h := (hK2b z.2 hz.2 (-(WithLp.ofLp v))).2.1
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
  have hwE : Measurable (fun z => toE (w z)) := (PiLp.continuous_toLp 2 _).measurable.comp hwm
  obtain ⟨-, hmq, -, -⟩ := finite_action_memLp μ
    (fun z s => Fprim f z.1 z.2 s) (fun z v => LagE H z.2 v) q (conjExp r) (max K1 K2)
    hq (one_lt_conjExp hp.r_gt) hKc hF hL m (fun z => toE (w z)) hmm.aestronglyMeasurable
    hwE.aestronglyMeasurable hA
  refine ⟨hmq, ?_⟩
  -- the integrable part `Φ = F(m)`
  set Φ : SpaceTime N → ℝ := fun z => Fprim f z.1 z.2 (m z) with hΦ
  set Φc : SpaceTime N → ℝ := fun z => Fcut a b T f z (m z) with hΦc
  have hΦcm : Measurable Φc :=
    (Fcut_measurable hp).comp (measurable_id.prodMk hmm)
  have hΦΦc : Φ =ᵐ[μ] Φc := by
    filter_upwards [hae_cyl, hm0] with z hz hmz
    simp [hΦ, hΦc, Fcut, hz, max_eq_left hmz]
  have hmqi : Integrable (fun z => ‖m z‖ ^ q) μ := by
    have := hmq.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hΦI : Integrable Φ μ := by
    have hG' : Integrable (fun z => K1 * (‖m z‖ ^ q + 1)) μ :=
      (hmqi.add (integrable_const 1)).const_mul K1
    refine hG'.mono' (hΦcm.aestronglyMeasurable.congr hΦΦc.symm) ?_
    filter_upwards [hae_cyl, hm0] with z hz hmz
    obtain ⟨-, h1, h2⟩ := (hK1b z.1 (Ioo_subset_Icc_self hz.1) z.2 hz.2).2 (m z) hmz
    rw [Real.norm_eq_abs, abs_le, Real.norm_of_nonneg hmz]
    have h3 : 0 ≤ m z ^ q := Real.rpow_nonneg hmz q
    have h4 : 0 ≤ K1⁻¹ * m z ^ q := mul_nonneg (inv_nonneg.mpr hK1.le) h3
    constructor <;> nlinarith
  -- the lower bound `-m H(x,0)`
  have hbLI : Integrable (fun z => -(m z * H z.2 0)) μ := by
    have hmI : Integrable m μ := hmq.integrable (ENNReal.one_le_ofReal.mpr hq.le)
    have hcont : ContinuousOn (fun z : SpaceTime N => H z.2 0) (cylinder a b T) :=
      hp.H_continuous.comp (continuous_snd.prodMk continuous_const).continuousOn
        (fun z (hz : z ∈ cylinder a b T) => ⟨hz.2, mem_univ _⟩)
    have hmeasH : AEStronglyMeasurable (fun z : SpaceTime N => H z.2 0) μ :=
      hcont.aestronglyMeasurable (measurableSet_cylinder a b T)
    refine (hmI.mul_bdd hmeasH (c := C) ?_).neg
    filter_upwards [hae_cyl] with z hz
    have h := hp.H_growth z.2 hz.2 0
    have h0 : vnorm (0 : Point N) = 0 := by simp [vnorm]
    rw [h0, Real.zero_rpow (by linarith [hp.r_gt]), mul_zero, zero_sub, zero_add, mul_one] at h
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]
  have hGLb : ∀ᵐ z ∂μ, ((-(m z * H z.2 0) : ℝ) : EReal) ≤
      perspective (LagE H z.2) (m z, toE (w z)) := by
    filter_upwards [hae_cyl, hm0] with z hz hmz
    have h1 := hamDefectE_nonneg hp hz.2 hmz (w z) 0
    have h2 := ereal_neg_le_of_nonneg_add (perspective_ne_bot _ _) h1
    simpa using h2
  -- `G` is a.e. a finite real function
  set Gc : SpaceTime N → EReal := fun z => (Fcut a b T f z (m z) : EReal) +
    perspective (Lcut a b H z) (m z, toE (w z)) with hGc
  have hGcm : Measurable Gc :=
    measurable_action (Fcut a b T f) (Lcut a b H) (Fcut_measurable hp) (Lcut_measurable hp) m
      (fun z => toE (w z)) hmm hwE
  have hGGc : G =ᵐ[μ] Gc := by
    filter_upwards [hae_cyl, hm0] with z hz hmz
    have h1 : Fcut a b T f z (m z) = Fprim f z.1 z.2 (m z) := by
      simp [Fcut, hz, max_eq_left hmz]
    have h2 : Lcut a b H z = LagE H z.2 := by
      funext v; simp [Lcut, hz.2]
    simp only [hG, hGc, actionDens, h1, h2]
  have hAc : erealIntegral μ Gc < ⊤ := by rwa [← erealIntegral_congr_ae hGGc]
  have hbd : ∀ᵐ z ∂μ, ((Φ z + -(m z * H z.2 0) : ℝ) : EReal) ≤ Gc z := by
    filter_upwards [hGGc, hGLb] with z h1 h2
    rw [← h1]
    simp only [hG, actionDens, hΦ, EReal.coe_add]
    exact add_le_add_right h2 _
  obtain ⟨hGcfin, hGcint⟩ := ae_ne_top_integrable_of_erealIntegral_lt_top Gc hGcm
    (fun z => Φ z + -(m z * H z.2 0)) (hΦI.add hbLI) hbd hAc
  set gG : SpaceTime N → ℝ := fun z => (Gc z).toReal with hgG
  -- `Glag = coe (gG - Φ)` a.e.
  have hGLeq : (fun z => perspective (LagE H z.2) (m z, toE (w z))) =ᵐ[μ]
      fun z => ((gG z - Φ z : ℝ) : EReal) := by
    filter_upwards [hGGc, hGcfin, hbd] with z h1 h2 h3
    have hne : Gc z ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h3
    have h4 : G z = (gG z : EReal) := by
      rw [h1]; exact (EReal.coe_toReal h2 hne).symm
    simp only [hG, actionDens] at h4
    induction hy : perspective (LagE H z.2) (m z, toE (w z)) using EReal.rec with
    | bot => exact absurd hy (perspective_ne_bot _ _)
    | top =>
      rw [hy] at h4
      rw [EReal.coe_add_top] at h4
      exact absurd h4.symm (EReal.coe_ne_top _)
    | coe t =>
      rw [hy, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h4
      rw [EReal.coe_eq_coe_iff]
      linarith
  rw [erealIntegral_congr_ae hGLeq, erealIntegral_coe_eq (fun z => gG z - Φ z) (hGcint.sub hΦI)]
  exact EReal.coe_lt_top _

/-- **The dual inequality `cor:dual` for finite-action pairs, conditional on a recovery
sequence.** As `dual_inequality_of_recovery`, with the hypotheses `m ∈ L^q` and `∫ m L < ∞`
replaced by the finiteness of the action `𝓜(m,w)` of the paper (`finite_action_dual_data`). -/
theorem dual_inequality_finite_action_of_recovery {x₀ : C1Cyl a b T}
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
    {d : RelaxedData N} (hd : d.IsAdmissible a b T H uT q r)
    {vk : ℕ → C1Cyl a b T} {αk : ℕ → SpaceTime N → ℝ}
    (hvk : ∀ k, vk k ∈ termSet a b T uT)
    (hHJ : ∀ k, ∀ z ∈ cylinder a b T, -((vk k).dt z) + H z.2 ((vk k).grad z) ≤ αk k z)
    (hαk : ∀ k, MemLp (αk k) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hαconv : Tendsto (fun k => ∫ z, ‖αk k z - d.α z‖ ^ conjExp q ∂(cylMeasure a b T))
      atTop (𝓝 0))
    (h0 : Tendsto (fun k => ∫ x, (vk k).val (0, x) * m0 x ∂(boxMeasure a b)) atTop
      (𝓝 (∫ x, d.u0 x * m0 x ∂(boxMeasure a b))))
    (hlat : Tendsto (fun k => ∫ z, j z * (vk k).val z ∂(lateralMeasure a b T)) atTop
      (𝓝 (∫ z, j z * d.uLat z ∂(lateralMeasure a b T)))) :
    (((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
        ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) : ℝ) : EReal) ≤
      ((terminalPairing a b T m0 j uT w + ∫ z, m z * d.α z ∂(cylMeasure a b T) : ℝ) : EReal)
        + erealIntegral (cylMeasure a b T)
          (fun z => perspective (LagE H z.2) (m z, toE (w z))) := by
  obtain ⟨hmq, hL⟩ := finite_action_dual_data hp hmm hwm hm0 hfin
  exact dual_inequality_of_recovery hp hpos hx0v hx0t hx0g hmm hwm hmI hwI hm0 heq hmq hL hd
    hvk hHJ hαk hαconv h0 hlat

end Dual

end GomesRicciardiChallenge
end
