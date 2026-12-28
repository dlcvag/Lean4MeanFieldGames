/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Subgradient
import MFG.Spec.Potential.Basic

/-!
# Pointwise Fenchel Defects and Vacuum Complementarity for Potential MFGs

This module establishes the pointwise convex-analytic identities underlying variational
(potential) mean-field games (Group P1 of `docs/POTENTIAL_MFG_PLAN.md`):

* `MFG.Potential.perspective`: extended-real perspective functional
  `Φ(m, w) = m L(-w / m)` for `m > 0`, `0` at `(0, 0)`, and `⊤` otherwise.
* `MFG.Potential.coupling_fenchel_defect_nonneg_and_eq_zero_iff`: nonnegativity of the
  half-line coupling Fenchel defect `(F^*(α)).toReal + F(m) - α m` on `[0, ∞)` and its
  characterization by the vacuum complementarity relation
  `(0 < m ∧ α = f m) ∨ (m = 0 ∧ α ≤ f 0)`.
* `MFG.Potential.clipped_source_preserves_conjugate_and_identifies_coupling`: source clipping
  `max α (f 0)` preserves `F^*` in `EReal` and collapses vacuum complementarity to
  `max α (f 0) = f m`.
* `MFG.Potential.hamiltonian_flux_defect_nonneg`: pointwise Fenchel–Young nonnegativity
  `0 ≤ m H(p) + Φ(m, w).toReal + ⟪w, p⟫` on any real inner product space.
* `MFG.Potential.hamiltonian_flux_defect_eq_zero_iff`: characterization of finite perspective
  and vanishing Hamiltonian-flux defect by the optimal momentum flux `w = -m • g`.

## References

* D. A. Gomes and M. Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann
  Boundary Conditions*, ESAIM: Control Optim. Calc. Var. **32** (2026), Paper No. 20
  (`gomesTimeDependentFirstOrder2024`), §2.2, pp. 6–7, §3.1, pp. 9–10, and §6, pp. 26–28.
* I. Ekeland and R. Témam, *Convex Analysis and Variational Problems*, SIAM (1999) (`Ekeland`),
  Chapter I, §4–5, Propositions 4.1 & 5.1, pp. 17–22.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
open AnalysisBase.Convex

namespace MFG.Potential

/-! ### Convex-Analytic Helpers -/

/-- Strict convexity of a half-line primitive `F` whose right derivative `f` is strictly
increasing on `[0, ∞)`. -/
theorem halfLine_strictConvex {f F : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0))
    (hF_deriv : ∀ m : ℝ, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m) :
    StrictConvexOn ℝ (Ici 0) F := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
    (fun m hm => (hF_deriv m hm).continuousWithinAt) ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  have hdx : deriv F x = f x :=
    ((hF_deriv x hx.le).hasDerivAt (Ici_mem_nhds hx)).deriv
  have hdy : deriv F y = f y :=
    ((hF_deriv y hy.le).hasDerivAt (Ici_mem_nhds hy)).deriv
  rw [hdx, hdy]
  exact hf_mono (mem_Ici.mpr hx.le) (mem_Ici.mpr hy.le) hxy

private theorem halfLine_convex {f F : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0))
    (hF_deriv : ∀ m : ℝ, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m) :
    ConvexOn ℝ (Ici 0) F :=
  (halfLine_strictConvex hf_mono hF_deriv).convexOn

/-- First-order supporting inequality on `[0, ∞)` for a convex primitive `F` with right
derivative `f`. -/
theorem halfLine_support {f F : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) F)
    (hd : ∀ m : ℝ, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
    {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    F m + f m * (n - m) ≤ F n := by
  rcases lt_trichotomy m n with h | rfl | h
  · have hh := hc.le_slope_of_hasDerivWithinAt hm hn h (hd m hm)
    rw [slope_def_field] at hh
    have hmul := (le_div_iff₀ (sub_pos.mpr h)).mp hh
    linarith
  · simp
  · have hh := hc.slope_le_of_hasDerivWithinAt hn hm h (hd m hm)
    rw [slope_def_field] at hh
    have hmul := (div_le_iff₀ (sub_pos.mpr h)).mp hh
    nlinarith

private theorem halfLine_le_conjugate (F : ℝ → ℝ) (α : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    ((α * n - F n : ℝ) : EReal) ≤
      conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) := by
  unfold conjugate halfLineExtend
  refine le_iSup_of_le n ?_
  simp [hn, EReal.coe_sub]

private theorem halfLine_conjugate_le_of_bound (F : ℝ → ℝ) (α B : ℝ)
    (hB : ∀ n : ℝ, 0 ≤ n → α * n - F n ≤ B) :
    conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) ≤ (B : EReal) := by
  unfold conjugate halfLineExtend
  refine iSup_le fun n => ?_
  by_cases hn : 0 ≤ n
  · simp only [ite_eq_left hn, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hB n hn
  · simp [hn]

private theorem halfLine_unique_max {F : ℝ → ℝ} (hstrict : StrictConvexOn ℝ (Ici 0) F)
    {s m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hmx : ∀ x : ℝ, 0 ≤ x → s * x - F x ≤ s * m - F m)
    (hnx : ∀ x : ℝ, 0 ≤ x → s * x - F x ≤ s * n - F n) : n = m := by
  have hlin : ConcaveOn ℝ (Ici 0) (fun x : ℝ => s * x) :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ => by simp only [smul_eq_mul]; exact le_of_eq (by ring)⟩
  exact (hlin.sub_strictConvexOn hstrict).eq_of_isMaxOn hnx hmx
    (mem_Ici.mpr hn) (mem_Ici.mpr hm)

/-- Scalar half-line optimizer selection and envelope derivative under sequential coercivity of
`f` on `[0, ∞)`. -/
theorem halfLine_coercive_optimizer {f F : ℝ → ℝ} {M_seq : ℕ → ℝ}
    (hf_mono : StrictMonoOn f (Ici 0)) (hf_cont : ContinuousOn f (Ici 0))
    (hF_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt F (f s) (Ici 0) s)
    (hM_nonneg : ∀ k : ℕ, 0 ≤ M_seq k)
    (hM_coercive : ∀ k : ℕ, (k : ℝ) ≤ f (M_seq k)) :
    ∃ M : ℝ → ℝ,
      (∀ s : ℝ, 0 ≤ M s) ∧
      (∀ s : ℝ, conjugate (halfLineExtend F) (s • ContinuousLinearMap.id ℝ ℝ) =
        ((s * M s - F (M s) : ℝ) : EReal)) ∧
      (∀ s : ℝ, HasDerivAt (fun t =>
        (conjugate (halfLineExtend F) (t • ContinuousLinearMap.id ℝ ℝ)).toReal) (M s) s) ∧
      (∀ s : ℝ, s ≤ f (M s) ∧ (0 < M s → s = f (M s))) ∧
      (∀ (k : ℕ) (s : ℝ), s ≤ (k : ℝ) → M s ≤ M_seq k) := by
  classical
  have hstrict : StrictConvexOn ℝ (Ici 0) F := halfLine_strictConvex hf_mono hF_deriv
  have hex : ∀ s : ℝ, ∃ m : ℝ, 0 ≤ m ∧ (s ≤ f m ∧ (0 < m → s = f m)) ∧
      ∀ n : ℝ, 0 ≤ n → s * n - F n ≤ s * m - F m := by
    intro s
    by_cases hs0 : s ≤ f 0
    · refine ⟨0, le_rfl, ⟨hs0, fun h => absurd h (lt_irrefl 0)⟩, fun n hn => ?_⟩
      nlinarith [halfLine_support hstrict.convexOn hF_deriv le_rfl hn]
    · have hgt : f 0 < s := lt_of_not_ge hs0
      let k : ℕ := Nat.ceil s
      have hm_ivt : s ∈ Icc (f 0) (f (M_seq k)) := ⟨hgt.le, (Nat.le_ceil s).trans (hM_coercive k)⟩
      obtain ⟨m, hm_mem, hfm⟩ := intermediate_value_Icc (hM_nonneg k)
        (hf_cont.mono Icc_subset_Ici_self) hm_ivt
      refine ⟨m, hm_mem.1, ⟨hfm.symm.le, fun _ => hfm.symm⟩, fun n hn => ?_⟩
      have hsupp := halfLine_support hstrict.convexOn hF_deriv hm_mem.1 hn
      rw [hfm] at hsupp
      linarith
  choose M hM_nn hM_comp hM_max using hex
  have hM_mono : Monotone M := by
    intro s t hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · by_contra hgt
      have hpos := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (lt_of_not_ge hgt))
      nlinarith [hM_max s (M t) (hM_nn t), hM_max t (M s) (hM_nn s)]
  have hM_at_f : ∀ m : ℝ, 0 ≤ m → M (f m) = m := fun m hm =>
    halfLine_unique_max hstrict hm (hM_nn (f m))
      (fun n hn => by linarith [halfLine_support hstrict.convexOn hF_deriv hm hn])
      (hM_max (f m))
  have hM_surj : Function.Surjective (fun s : ℝ => (⟨M s, hM_nn s⟩ : Ici (0 : ℝ))) :=
    fun m => ⟨f m.1, Subtype.ext (hM_at_f m.1 m.2)⟩
  have hM_mono_sub : Monotone (fun s : ℝ => (⟨M s, hM_nn s⟩ : Ici (0 : ℝ))) := hM_mono
  have hM_cont : Continuous M :=
    continuous_subtype_val.comp (hM_mono_sub.continuous_of_surjective hM_surj)
  have hconj_eq : ∀ s : ℝ, conjugate (halfLineExtend F) (s • ContinuousLinearMap.id ℝ ℝ) =
      ((s * M s - F (M s) : ℝ) : EReal) := by
    intro s
    exact le_antisymm
      (halfLine_conjugate_le_of_bound F s (s * M s - F (M s)) (hM_max s))
      (halfLine_le_conjugate F s (hM_nn s))
  let G : ℝ → ℝ := fun s =>
    (conjugate (halfLineExtend F) (s • ContinuousLinearMap.id ℝ ℝ)).toReal
  have hG_eq : ∀ s : ℝ, G s = s * M s - F (M s) := fun s => by
    dsimp [G]
    rw [hconj_eq s, EReal.toReal_coe]
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (M s) s := fun s => by
    have hfderiv := hasFDerivAt_of_continuous_subgradient hM_cont (f := G) (g := M)
      (fun a b => by
        rw [hG_eq a, hG_eq b]
        simp only [RCLike.inner_apply, conj_trivial]
        nlinarith [hM_max b (M a) (hM_nn a)]) s
    simpa using hfderiv.hasDerivAt
  refine ⟨M, hM_nn, hconj_eq, hG_deriv, hM_comp, fun k s hs => ?_⟩
  calc M s ≤ M (f (M_seq k)) := hM_mono (hs.trans (hM_coercive k))
    _ = M_seq k := hM_at_f (M_seq k) (hM_nonneg k)

private theorem conjugate_halfLineExtend_eq_rat_iSup {f F : ℝ → ℝ}
    (hF_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt F (f s) (Ici 0) s) (β : ℝ) :
    conjugate (halfLineExtend F) (β • ContinuousLinearMap.id ℝ ℝ) =
      ⨆ q : {q : ℚ // 0 ≤ (q : ℝ)}, ((β * (q : ℝ) - F (q : ℝ) : ℝ) : EReal) := by
  apply le_antisymm
  · unfold conjugate halfLineExtend
    refine iSup_le fun x => ?_
    by_cases hx : 0 ≤ x
    · simp only [ite_eq_left hx, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        ← EReal.coe_sub]
      let qn : ℕ → {q : ℚ // 0 ≤ (q : ℝ)} := fun n =>
        ⟨(Nat.floor (x * ((n : ℝ) + 1)) : ℚ) / ((n : ℚ) + 1), by
          rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
          positivity⟩
      have hqn_cast : ∀ n : ℕ, ((qn n : ℚ) : ℝ) =
          (Nat.floor (x * ((n : ℝ) + 1)) : ℝ) / ((n : ℝ) + 1) := fun n => by simp [qn]
      have hqn_tendsto : Tendsto (fun n : ℕ => ((qn n : ℚ) : ℝ)) atTop (𝓝 x) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun n : ℕ => x - ((n : ℝ) + 1)⁻¹) (h := fun _ => x) ?_ tendsto_const_nhds ?_ ?_
        · have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub hinv
        · intro n
          dsimp only
          rw [hqn_cast n]
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hdiv := (div_lt_div_iff_of_pos_right hpos).mpr
            (Nat.sub_one_lt_floor (x * ((n : ℝ) + 1)))
          have hident : (x * ((n : ℝ) + 1) - 1) / ((n : ℝ) + 1) = x - ((n : ℝ) + 1)⁻¹ := by
            field_simp [hpos.ne']
          linarith
        · intro n
          dsimp only
          rw [hqn_cast n]
          exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))
      have hqn_mem : ∀ᶠ n : ℕ in atTop, ((qn n : ℚ) : ℝ) ∈ Ici 0 :=
        Eventually.of_forall fun n => mem_Ici.mpr (qn n).2
      have hF_tendsto : Tendsto (fun n : ℕ => F ((qn n : ℚ) : ℝ)) atTop (𝓝 (F x)) :=
        ((hF_deriv x hx).continuousWithinAt.tendsto).comp
          (tendsto_nhdsWithin_iff.mpr ⟨hqn_tendsto, hqn_mem⟩)
      have hval_tendsto : Tendsto
          (fun n : ℕ => ((β * ((qn n : ℚ) : ℝ) - F ((qn n : ℚ) : ℝ) : ℝ) : EReal))
          atTop (𝓝 ((β * x - F x : ℝ) : EReal)) :=
        (continuous_coe_real_ereal.tendsto _).comp
          ((tendsto_const_nhds.mul hqn_tendsto).sub hF_tendsto)
      refine le_of_tendsto hval_tendsto (Eventually.of_forall fun n => ?_)
      exact le_iSup (fun q : {q : ℚ // 0 ≤ (q : ℝ)} =>
        ((β * (q : ℝ) - F (q : ℝ) : ℝ) : EReal)) (qn n)
    · simp [hx]
  · refine iSup_le fun q => ?_
    exact halfLine_le_conjugate F β q.2

/-- Measurability of the real-valued half-line coupling conjugate under Carathéodory
measurability of the primitive `F`. -/
theorem measurable_conjugate_halfLineExtend {α : Type*} [MeasurableSpace α]
    {f F : α → ℝ → ℝ} (hF_deriv : ∀ z s, 0 ≤ s → HasDerivWithinAt (F z) (f z s) (Ici 0) s)
    (hF_meas : ∀ s, 0 ≤ s → Measurable (fun z => F z s))
    {β : α → ℝ} (hβ : Measurable β) :
    Measurable (fun z =>
      (conjugate (halfLineExtend (F z)) (β z • ContinuousLinearMap.id ℝ ℝ)).toReal) := by
  have heq : (fun z => conjugate (halfLineExtend (F z)) (β z • ContinuousLinearMap.id ℝ ℝ)) =
      fun z => ⨆ q : {q : ℚ // 0 ≤ (q : ℝ)}, ((β z * (q : ℝ) - F z (q : ℝ) : ℝ) : EReal) := by
    funext z
    exact conjugate_halfLineExtend_eq_rat_iSup (hF_deriv z) (β z)
  have hmeas_ereal : Measurable (fun z =>
      conjugate (halfLineExtend (F z)) (β z • ContinuousLinearMap.id ℝ ℝ)) := by
    rw [heq]
    exact Measurable.iSup fun q => continuous_coe_real_ereal.measurable.comp
      ((hβ.mul_const (q : ℝ)).sub (hF_meas (q : ℝ) q.2))
  exact hmeas_ereal.ereal_toReal

private theorem hamiltonian_le_lagrangian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : E → ℝ) (v q : E) :
    ((⟪v, q⟫ - H q : ℝ) : EReal) ≤ hamiltonianLagrangian H v := by
  unfold hamiltonianLagrangian conjugate
  refine le_iSup_of_le q ?_
  simp [EReal.coe_sub]

private theorem convex_inner_support {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H : E → ℝ} (hH_conv : ConvexOn ℝ univ H)
    {p g : E} (hH_diff : HasFDerivAt H (innerSL ℝ g) p) (q : E) :
    H p + ⟪g, q - p⟫ ≤ H q := by
  let φ : ℝ → ℝ := fun t => H (p + t • (q - p))
  have hφ_conv : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    have harg : a • (p + s • (q - p)) + b • (p + t • (q - p)) =
        p + (a * s + b * t) • (q - p) := by
      calc a • (p + s • (q - p)) + b • (p + t • (q - p))
          = (a + b) • p + (a * s + b * t) • (q - p) := by
              simp [smul_add, smul_smul, add_smul, add_assoc, add_left_comm]
        _ = p + (a * s + b * t) • (q - p) := by rw [hab, one_smul]
    simpa only [φ, smul_eq_mul, ← harg] using hH_conv.2 trivial trivial ha hb hab
  have hline : HasDerivAt (fun t : ℝ => p + t • (q - p)) (q - p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (q - p)).const_add p
  have hH_at : HasFDerivAt H (innerSL ℝ g) (p + (0 : ℝ) • (q - p)) := by
    simpa using hH_diff
  have hφ_deriv : HasDerivAt φ ⟪g, q - p⟫ 0 := by
    simpa [φ, Function.comp_def, innerSL_apply_apply] using hH_at.comp_hasDerivAt 0 hline
  have hslope := hφ_conv.le_slope_of_hasDerivWithinAt
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_lt_one hφ_deriv.hasDerivWithinAt
  have hslope_eq : slope φ 0 1 = H q - H p := by
    simp [slope_def_field, φ]
  linarith

private theorem hamiltonianLagrangian_at_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H : E → ℝ} (hH_conv : ConvexOn ℝ univ H)
    {p g : E} (hH_diff : HasFDerivAt H (innerSL ℝ g) p) :
    hamiltonianLagrangian H g = ((⟪g, p⟫ - H p : ℝ) : EReal) := by
  apply le_antisymm
  · unfold hamiltonianLagrangian conjugate
    refine iSup_le fun q => ?_
    simp only [innerSL_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsupp := convex_inner_support hH_conv hH_diff q
    rw [inner_sub_right] at hsupp
    linarith
  · exact hamiltonian_le_lagrangian H g p

/-! ### Group P1: Pointwise Fenchel Defect and Vacuum Complementarity -/

/-- For a strictly increasing coupling `f` on `[0, ∞)` with right-differentiable primitive `F`,
the half-line Fenchel defect `(F^*(α)).toReal + F(m) - α m` is nonnegative whenever `m ≥ 0` and
`F^*(α) < ⊤`, and vanishes if and only if the potential-MFG vacuum-complementarity relation
`(0 < m ∧ α = f m) ∨ (m = 0 ∧ α ≤ f 0)` holds.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §2.2, eqs. (2.8)–(2.11) and
Remark 2.3, pp. 6–7, and §6, proof of Theorem 2.6, pp. 26–28; Ekeland & Témam (`Ekeland`),
Ch. I, §4–5, Propositions 4.1 & 5.1, pp. 17–22.
Representation note: `F` need not be normalized by `F 0 = 0` because any additive constant in
`F` cancels identically in `(F^*(α)).toReal + F m`, and the one-sided supremum over `m ≥ 0` is
encoded by `conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ)` with explicit
finiteness hypothesis `hconj` so `.toReal` is never evaluated at `⊤` or `⊥`. -/
theorem coupling_fenchel_defect_nonneg_and_eq_zero_iff
    {f F : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0))
    (hF_deriv : ∀ m : ℝ, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
    {α m : ℝ} (hm : 0 ≤ m)
    (hconj : conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) < ⊤) :
    0 ≤ (conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ)).toReal +
        F m - α * m ∧
      ((conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ)).toReal +
          F m - α * m = 0 ↔
        (0 < m ∧ α = f m) ∨ (m = 0 ∧ α ≤ f 0)) := by
  have hc : ConvexOn ℝ (Ici 0) F := halfLine_convex hf_mono hF_deriv
  set c : EReal := conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) with hc_def
  have hle_m : ((α * m - F m : ℝ) : EReal) ≤ c := halfLine_le_conjugate F α hm
  cases hc_eq : c with
  | bot =>
    rw [hc_eq] at hle_m
    exact absurd (le_bot_iff.mp hle_m) (EReal.coe_ne_bot _)
  | top =>
    rw [hc_eq] at hconj
    exact absurd hconj (lt_irrefl ⊤)
  | coe r =>
    rw [EReal.toReal_coe]
    have hle_all : ∀ n : ℝ, 0 ≤ n → α * n - F n ≤ r := fun n hn => by
      have hn_le : ((α * n - F n : ℝ) : EReal) ≤ c := halfLine_le_conjugate F α hn
      rw [hc_eq, EReal.coe_le_coe_iff] at hn_le
      exact hn_le
    have hnonneg : 0 ≤ r + F m - α * m := by
      have := hle_all m hm
      linarith
    refine ⟨hnonneg, ⟨?_, ?_⟩⟩
    · intro hzero
      have hmax : IsMaxOn (fun n => α * n - F n) (Ici 0) m := fun n hn => by
        change α * n - F n ≤ α * m - F m
        have := hle_all n hn
        linarith
      rcases hm.eq_or_lt with rfl | hm_pos
      · right
        refine ⟨rfl, ?_⟩
        have hlim : Tendsto (slope F 0) (𝓝[>] 0) (𝓝 (f 0)) :=
          (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
            ((hF_deriv 0 le_rfl).mono Ioi_subset_Ici_self)
        refine ge_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with n hn
        rw [slope_def_field, (le_div_iff₀ (by simpa using hn))]
        have hmx : α * n - F n ≤ α * 0 - F 0 := hmax (mem_Ici.mpr hn.le)
        nlinarith
      · left
        refine ⟨hm_pos, ?_⟩
        have hloc := (hmax.isLocalMax (Ici_mem_nhds hm_pos)).hasDerivAt_eq_zero
          (((hasDerivAt_id m).const_mul α).sub
            ((hF_deriv m hm_pos.le).hasDerivAt (Ici_mem_nhds hm_pos)))
        linarith [show α * 1 - f m = 0 from hloc]
    · intro hcomp
      have hbound : ∀ n : ℝ, 0 ≤ n → α * n - F n ≤ α * m - F m := by
        intro n hn
        have hsupp := halfLine_support hc hF_deriv hm hn
        rcases hcomp with ⟨_, rfl⟩ | ⟨rfl, hα0⟩
        · linarith
        · nlinarith
      have hc_le : c ≤ ((α * m - F m : ℝ) : EReal) :=
        halfLine_conjugate_le_of_bound F α (α * m - F m) hbound
      rw [hc_eq, EReal.coe_le_coe_iff] at hc_le
      have := hle_all m hm
      linarith

/-- Clipping the Hamilton–Jacobi source `α` from below at the vacuum threshold `f 0` satisfies
`α ≤ max α (f 0)`, preserves the extended-real half-line conjugate `F^*` identically, and
collapses the zero-defect complementarity condition to the single equation `max α (f 0) = f m`
for every `m ≥ 0`.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §2.2, eq. (2.11) and
Remark 2.3, pp. 6–7, and §6, proof of Theorem 2.6, pp. 26–28.
Representation note: stated pointwise for an arbitrary scalar `α` before specializing to
`α = -∂_t u + H(x, ∇u)`; equality of conjugates holds in `EReal` without any finiteness
assumption on `F^*(α)`. -/
theorem clipped_source_preserves_conjugate_and_identifies_coupling
    {f F : ℝ → ℝ} (hf_mono : StrictMonoOn f (Ici 0))
    (hF_deriv : ∀ m : ℝ, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
    (α : ℝ) :
    α ≤ max α (f 0) ∧
      conjugate (halfLineExtend F) (max α (f 0) • ContinuousLinearMap.id ℝ ℝ) =
        conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) ∧
      ∀ m : ℝ, 0 ≤ m →
        conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) < ⊤ →
        (conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ)).toReal +
            F m - α * m = 0 →
          max α (f 0) = f m := by
  have hc : ConvexOn ℝ (Ici 0) F := halfLine_convex hf_mono hF_deriv
  have hconj_at_zero : ∀ β : ℝ, β ≤ f 0 →
      conjugate (halfLineExtend F) (β • ContinuousLinearMap.id ℝ ℝ) = ((-F 0 : ℝ) : EReal) := by
    intro β hβ
    apply le_antisymm
    · refine halfLine_conjugate_le_of_bound F β (-F 0) fun n hn => ?_
      have hsupp := halfLine_support hc hF_deriv le_rfl hn
      nlinarith
    · simpa using halfLine_le_conjugate F β le_rfl
  refine ⟨le_max_left α (f 0), ?_, ?_⟩
  · by_cases hα : f 0 ≤ α
    · rw [max_eq_left hα]
    · have hle : α ≤ f 0 := le_of_not_ge hα
      rw [max_eq_right hle, hconj_at_zero (f 0) le_rfl, hconj_at_zero α hle]
  · intro m hm hfin hzero
    have hcomp :=
      (coupling_fenchel_defect_nonneg_and_eq_zero_iff hf_mono hF_deriv hm hfin).2.mp hzero
    rcases hcomp with ⟨hm_pos, rfl⟩ | ⟨rfl, hle⟩
    · exact max_eq_left (hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hm) hm_pos).le
    · exact max_eq_right hle

/-- Pointwise Fenchel–Young inequality between a Hamiltonian `H : E → ℝ` on a real inner product
space and the density-flux perspective `perspective (hamiltonianLagrangian H) m w`: whenever
`m ≥ 0` and the perspective is `< ⊤`, one has `0 ≤ m H(p) + Φ(m, w).toReal + ⟪w, p⟫`.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §2.2, Definition 2.4, p. 7,
§3.1, Proposition 3.2, pp. 9–10, and §6, proof of Theorem 2.6, pp. 26–27; Ekeland & Témam
(`Ekeland`), Ch. I, §4, Proposition 4.1, p. 18.
Representation note: requires no convexity or differentiability of `H`, only the definition of
`hamiltonianLagrangian` as a Fenchel supremum and `hpersp : perspective ... < ⊤` so `.toReal` is
evaluated on a finite `EReal` value (handling both `m > 0` and the vacuum pair `(0, 0)`). -/
theorem hamiltonian_flux_defect_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E → ℝ) {m : ℝ} (hm : 0 ≤ m) {w p : E}
    (hpersp : perspective (hamiltonianLagrangian H) m w < ⊤) :
    0 ≤ m * H p + (perspective (hamiltonianLagrangian H) m w).toReal + ⟪w, p⟫ := by
  rcases hm.eq_or_lt with rfl | hm_pos
  · by_cases hw : w = 0
    · subst hw
      simp [perspective]
    · have htop : perspective (hamiltonianLagrangian H) 0 w = ⊤ := by
        simp [perspective, hw]
      rw [htop] at hpersp
      exact absurd hpersp (lt_irrefl ⊤)
  · have hp_eq : perspective (hamiltonianLagrangian H) m w =
        (m : EReal) * hamiltonianLagrangian H (-m⁻¹ • w) := ite_eq_left hm_pos
    set z : EReal := hamiltonianLagrangian H (-m⁻¹ • w) with hz_def
    have hle_z : ((⟪-m⁻¹ • w, p⟫ - H p : ℝ) : EReal) ≤ z :=
      hamiltonian_le_lagrangian H (-m⁻¹ • w) p
    have hmul_lt : (m : EReal) * z < ⊤ := hp_eq ▸ hpersp
    cases hz_eq : z with
    | bot =>
      rw [hz_eq] at hle_z
      exact absurd (le_bot_iff.mp hle_z) (EReal.coe_ne_bot _)
    | top =>
      rw [hz_eq, EReal.coe_mul_top_of_pos hm_pos] at hmul_lt
      exact absurd hmul_lt (lt_irrefl ⊤)
    | coe r =>
      rw [hp_eq, hz_eq, ← EReal.coe_mul, EReal.toReal_coe]
      rw [hz_eq, EReal.coe_le_coe_iff] at hle_z
      have hinner : m * ⟪-m⁻¹ • w, p⟫ = -⟪w, p⟫ := by
        rw [real_inner_smul_left]
        have hm_ne : m ≠ 0 := hm_pos.ne'
        field_simp [hm_ne]
      have hmul := mul_le_mul_of_nonneg_left hle_z hm_pos.le
      linarith

/-- For a convex Hamiltonian `H : E → ℝ` with Fréchet derivative `innerSL ℝ g` at `p`, and
`m ≥ 0`, finite perspective together with vanishing Hamiltonian-flux defect holds if and only if
the momentum flux equals `w = -m • g`, in which case `Φ(m, -m • g).toReal = m * (⟪g, p⟫ - H p)`.

Sources: Gomes & Ricciardi (`gomesTimeDependentFirstOrder2024`), §2.2, Definition 2.4, p. 7,
§3.1, Proposition 3.2, pp. 9–10, and §6, proof of Theorem 2.6, pp. 26–27; Ekeland & Témam
(`Ekeland`), Ch. I, §5, Proposition 5.1 & Corollary 5.2, pp. 21–22.
Representation note: bundling `perspective ... m w < ⊤` with the real defect equation avoids
spurious `.toReal = 0` zeroes at `⊤` (for instance when `m = 0` and `w ≠ 0`, where `m * H p = 0`
and `(⊤ : EReal).toReal = 0` would otherwise falsely satisfy the equation whenever `⟪w, p⟫ = 0`). -/
theorem hamiltonian_flux_defect_eq_zero_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : E → ℝ} (hH_conv : ConvexOn ℝ univ H)
    {p g : E} (hH_diff : HasFDerivAt H (innerSL ℝ g) p)
    {m : ℝ} (hm : 0 ≤ m) (w : E) :
    ((perspective (hamiltonianLagrangian H) m w < ⊤ ∧
        m * H p + (perspective (hamiltonianLagrangian H) m w).toReal + ⟪w, p⟫ = 0) ↔
      w = -m • g) ∧
      (perspective (hamiltonianLagrangian H) m (-m • g)).toReal =
        m * (⟪g, p⟫ - H p) := by
  have hLg : hamiltonianLagrangian H g = ((⟪g, p⟫ - H p : ℝ) : EReal) :=
    hamiltonianLagrangian_at_grad hH_conv hH_diff
  have hpersp_opt : perspective (hamiltonianLagrangian H) m (-m • g) =
      ((m * (⟪g, p⟫ - H p) : ℝ) : EReal) := by
    rcases hm.eq_or_lt with rfl | hm_pos
    · simp [perspective]
    · have hsmul : -m⁻¹ • (-m • g) = g := by
        simp [smul_smul, hm_pos.ne']
      rw [perspective, ite_eq_left hm_pos, hsmul, hLg, ← EReal.coe_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hfin, hzero⟩
    rcases hm.eq_or_lt with rfl | hm_pos
    · simp only [zero_smul, neg_zero]
      by_contra hw
      have htop : perspective (hamiltonianLagrangian H) 0 w = ⊤ := by
        simp [perspective, hw]
      rw [htop] at hfin
      exact lt_irrefl ⊤ hfin
    · have hp_eq : perspective (hamiltonianLagrangian H) m w =
          (m : EReal) * hamiltonianLagrangian H (-m⁻¹ • w) := ite_eq_left hm_pos
      set v : E := -m⁻¹ • w with hv_def
      set z : EReal := hamiltonianLagrangian H v with hz_def
      have hle_p : ((⟪v, p⟫ - H p : ℝ) : EReal) ≤ z := hamiltonian_le_lagrangian H v p
      have hmul_lt : (m : EReal) * z < ⊤ := hp_eq ▸ hfin
      cases hz_eq : z with
      | bot =>
        rw [hz_eq] at hle_p
        exact absurd (le_bot_iff.mp hle_p) (EReal.coe_ne_bot _)
      | top =>
        rw [hz_eq, EReal.coe_mul_top_of_pos hm_pos] at hmul_lt
        exact absurd hmul_lt (lt_irrefl ⊤)
      | coe r =>
        rw [hp_eq, hz_eq, ← EReal.coe_mul, EReal.toReal_coe] at hzero
        have hinner_w : ⟪w, p⟫ = -m * ⟪v, p⟫ := by
          have hw_eq : w = -m • v := by
            simp [hv_def, smul_smul, hm_pos.ne']
          rw [hw_eq, real_inner_smul_left]
        have hr_eq : r = ⟪v, p⟫ - H p := by
          have hmul_zero : m * (r - (⟪v, p⟫ - H p)) = 0 := by linarith
          rcases mul_eq_zero.mp hmul_zero with hm0 | hr0
          · exact absurd hm0 hm_pos.ne'
          · linarith
        have hmax : IsMaxOn (fun q : E => ⟪v, q⟫ - H q) univ p := by
          intro q _
          change ⟪v, q⟫ - H q ≤ ⟪v, p⟫ - H p
          have hq : ((⟪v, q⟫ - H q : ℝ) : EReal) ≤ z := hamiltonian_le_lagrangian H v q
          rw [hz_eq, EReal.coe_le_coe_iff] at hq
          linarith
        have hloc_zero : innerSL ℝ v - innerSL ℝ g = 0 :=
          (hmax.isLocalMax univ_mem).hasFDerivAt_eq_zero
            ((innerSL ℝ v).hasFDerivAt.sub hH_diff)
        have hvg : v = g := by
          have happ := ContinuousLinearMap.ext_iff.mp hloc_zero (v - g)
          simp only [sub_apply, innerSL_apply_apply, zero_apply] at happ
          have hself : ⟪v - g, v - g⟫ = 0 := by
            rw [inner_sub_left]
            exact happ
          exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
        calc w = -m • v := by simp [hv_def, smul_smul, hm_pos.ne']
          _ = -m • g := by rw [hvg]
  · rintro rfl
    rw [hpersp_opt, EReal.toReal_coe]
    refine ⟨EReal.coe_lt_top _, ?_⟩
    rw [real_inner_smul_left]
    ring
  · rw [hpersp_opt, EReal.toReal_coe]

end MFG.Potential
