/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.Ekeland
import AnalysisBase.Convex.Conjugate
import AnalysisBase.Convex.Optimality
import AnalysisBase.Convex.Biconjugation

/-!
# The Brøndsted–Rockafellar theorem

Ekeland and Temam, *Convex Analysis and Variational Problems* (1999), Chapter I, Section 6.3:
an `ε`-subgradient of a proper convex lower semicontinuous function on a Banach space is close to a
true subgradient at a nearby point, and the points of subdifferentiability are dense in the
effective domain.

An `ε`-subgradient of `F` at a point `u` with `F u` finite is a `u* ∈ E*` with
`F(u) + ⟨u*, v - u⟩ ≤ F(v) + ε` for every `v` (equivalently `0 ≤ F(u) + F*(u*) - ⟨u, u*⟩ ≤ ε`,
Definition 6.1); we state it inline.

## Main results

* `AnalysisBase.Convex.brondsted_rockafellar`: Theorem I.6.2.
* `AnalysisBase.Convex.subdifferentiable_dense`: Corollary I.6.2.
-/

open Set Filter Topology

namespace AnalysisBase.Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Adding a continuous affine function -/

private theorem add_coe_ne_top_iff (a : EReal) (r : ℝ) : a + (r : EReal) ≠ ⊤ ↔ a ≠ ⊤ := by
  by_cases ha : a = ⊤
  · simp [ha]
  · simp only [ne_eq, ha, not_false_eq_true, iff_true]
    exact EReal.add_ne_top ha (EReal.coe_ne_top r)

private theorem add_coe_lt_top_iff (a : EReal) (r : ℝ) : a + (r : EReal) < ⊤ ↔ a < ⊤ := by
  rw [lt_top_iff_ne_top, lt_top_iff_ne_top]
  exact add_coe_ne_top_iff a r

private theorem shift_isProper {F : E → EReal} (hF : IsProper F) (p : StrongDual ℝ E) (c : ℝ) :
    IsProper (fun v => F v + ((c - p v : ℝ) : EReal)) := by
  refine ⟨fun v => EReal.add_ne_bot_iff.mpr ⟨hF.1 v, EReal.coe_ne_bot _⟩, ?_⟩
  obtain ⟨x, hx⟩ := hF.2
  exact ⟨x, (add_coe_ne_top_iff _ _).mpr hx⟩

private theorem shift_convexOn {F : E → EReal} (hF : IsProper F)
    (hc : ConvexOn ℝ {x | F x < ⊤} (fun x => (F x).toReal)) (p : StrongDual ℝ E) (c : ℝ) :
    ConvexOn ℝ {x | F x + ((c - p x : ℝ) : EReal) < ⊤}
      (fun x => (F x + ((c - p x : ℝ) : EReal)).toReal) := by
  have hdom : {x | F x + ((c - p x : ℝ) : EReal) < ⊤} = {x | F x < ⊤} := by
    ext x
    exact add_coe_lt_top_iff _ _
  have hval : ∀ x ∈ {x | F x < ⊤},
      (F x + ((c - p x : ℝ) : EReal)).toReal = (F x).toReal + (c - p x) := by
    intro x hx
    rw [EReal.toReal_add hx.ne (hF.1 x) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe]
  rw [hdom]
  refine ⟨hc.1, fun x hx y hy a b ha hb hab => ?_⟩
  beta_reduce
  rw [hval x hx, hval y hy, hval _ (hc.1 hx hy ha hb hab)]
  have h := hc.2 hx hy ha hb hab
  simp only [smul_eq_mul, map_add, map_smul] at h ⊢
  have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  nlinarith

private theorem shift_lsc {F : E → EReal} (hl : LowerSemicontinuous F) (p : StrongDual ℝ E)
    (c : ℝ) : LowerSemicontinuous (fun v => F v + ((c - p v : ℝ) : EReal)) :=
  hl.add' (continuous_coe_real_ereal.comp (continuous_const.sub p.continuous)).lowerSemicontinuous
    (fun _ => EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))

/-! ### Ekeland's principle with a scaled radius -/

/-- Ekeland's principle in the form needed for the Brøndsted–Rockafellar theorem: radius `lam`
and slope `ε / lam`, by applying the unit-radius principle to `x ↦ G (lam • x)`. -/
private theorem ekeland_scaled [CompleteSpace E] (G : E → EReal) (hG : IsProper G)
    (hl : LowerSemicontinuous G) {m ε lam : ℝ} (hm : ∀ x, (m : EReal) ≤ G x) (hε : 0 < ε)
    (hlam : 0 < lam) {u : E} (hu : G u ≤ (⨅ x, G x) + (ε : EReal)) :
    ∃ v : E, G v ≤ G u ∧ ‖u - v‖ ≤ lam ∧
      ∀ z : E, G v ≤ G z + ((ε / lam * ‖z - v‖ : ℝ) : EReal) := by
  have hne : lam ≠ 0 := hlam.ne'
  set g : E → EReal := fun x => G (lam • x) with hg
  have hgp : IsProper g := by
    refine ⟨fun x => hG.1 _, ?_⟩
    obtain ⟨y, hy⟩ := hG.2
    exact ⟨lam⁻¹ • y, by simpa only [hg, smul_inv_smul₀ hne] using hy⟩
  have hgl : LowerSemicontinuous g := by
    intro x y hy
    exact Filter.Tendsto.eventually (f := fun x : E => lam • x)
      (continuous_const_smul lam).continuousAt (hl (lam • x) y hy)
  have hgu : g (lam⁻¹ • u) = G u := by simp only [hg, smul_inv_smul₀ hne]
  have hgu' : g (lam⁻¹ • u) ≤ (⨅ x, g x) + (ε : EReal) := by
    rw [hgu]
    refine hu.trans (add_le_add (le_iInf fun x => ?_) le_rfl)
    exact iInf_le G (lam • x)
  obtain ⟨v', hv1, hv2, -, hv4⟩ :=
    ekeland_variational_principle g hgp hgl ⟨m, fun x => hm _⟩ hε hgu'
  refine ⟨lam • v', ?_, ?_, fun z => ?_⟩
  · have := hv1
    rwa [hgu] at this
  · have h1 : u - lam • v' = lam • (lam⁻¹ • u - v') := by
      rw [smul_sub, smul_inv_smul₀ hne]
    rw [h1, norm_smul, Real.norm_of_nonneg hlam.le, ← dist_eq_norm]
    nlinarith
  · by_cases hz : lam⁻¹ • z = v'
    · have hz' : z = lam • v' := by rw [← hz, smul_inv_smul₀ hne]
      rw [hz']
      simp
    · have h := hv4 (lam⁻¹ • z) hz
      have hgz : g (lam⁻¹ • z) = G z := by simp only [hg, smul_inv_smul₀ hne]
      have hgv : g v' = G (lam • v') := rfl
      rw [hgz, hgv] at h
      have hdist : dist v' (lam⁻¹ • z) = lam⁻¹ * ‖z - lam • v'‖ := by
        rw [dist_eq_norm]
        have : v' - lam⁻¹ • z = -(lam⁻¹ • (z - lam • v')) := by
          rw [smul_sub, inv_smul_smul₀ hne]
          abel
        rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
      rw [hdist] at h
      have e : ε * (lam⁻¹ * ‖z - lam • v'‖) = ε / lam * ‖z - lam • v'‖ := by
        field_simp
      rw [e] at h
      exact h.le

/-! ### The Brøndsted–Rockafellar theorem -/

/-- **Brøndsted–Rockafellar theorem** (Ekeland and Temam 1999, Chapter I, Section 6.3,
Theorem 6.2, p. 31): let `F` be proper, convex and lower semicontinuous on a Banach space `E`,
`u` a point with `F u` finite and `ustar` an `ε`-subgradient of `F` at `u`, that is
`F u + ⟨ustar, v - u⟩ ≤ F v + ε` for all `v` (with `0 < ε`). Then for every `lam > 0` there are a
point `v` and a subgradient `vstar ∈ ∂F(v)` with `‖u - v‖ ≤ lam` and `‖ustar - vstar‖ ≤ ε / lam`.
Taking `lam = √ε` gives the book's second form (6.21). -/
theorem brondsted_rockafellar [CompleteSpace E] (F : E → EReal) (hF : IsProper F)
    (hc : ConvexOn ℝ {x | F x < ⊤} (fun x => (F x).toReal)) (hl : LowerSemicontinuous F)
    {u : E} (hu : F u ≠ ⊤) {ustar : StrongDual ℝ E} {ε : ℝ} (hε : 0 < ε)
    (hsub : ∀ v, F u + ((ustar (v - u) : ℝ) : EReal) ≤ F v + (ε : EReal))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ v : E, ∃ vstar ∈ subdifferential F v, ‖u - v‖ ≤ lam ∧ ‖ustar - vstar‖ ≤ ε / lam := by
  -- the shifted function `G(v) = F(v) - F(u) - ⟨ustar, v - u⟩`
  lift F u to ℝ using ⟨hu, hF.1 u⟩ with r₀ hFu
  set c : ℝ := ustar u - r₀ with hcdef
  set G : E → EReal := fun v => F v + ((c - ustar v : ℝ) : EReal) with hGdef
  have hGp : IsProper G := shift_isProper hF ustar c
  have hGc := shift_convexOn hF hc ustar c
  have hGl : LowerSemicontinuous G := shift_lsc hl ustar c
  have hGu : G u = ((0 : ℝ) : EReal) := by
    have h0 : r₀ + (c - ustar u) = 0 := by
      rw [hcdef]
      ring
    simp only [hGdef]
    rw [← hFu, ← EReal.coe_add, h0]
  have hGlb : ∀ v, ((-ε : ℝ) : EReal) ≤ G v := by
    intro v
    by_cases hv : F v = ⊤
    · change ((-ε : ℝ) : EReal) ≤ F v + _
      rw [hv, EReal.top_add_coe]
      exact le_top
    · have hvb := hF.1 v
      lift F v to ℝ using ⟨hv, hvb⟩ with d hd
      have h := hsub v
      rw [← hd, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, map_sub] at h
      simp only [hGdef, ← hd, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  have hGu' : G u ≤ (⨅ x, G x) + (ε : EReal) := by
    rw [hGu]
    calc ((0 : ℝ) : EReal) = ((-ε : ℝ) : EReal) + (ε : EReal) := by
          rw [← EReal.coe_add]
          simp
      _ ≤ _ := add_le_add (le_iInf hGlb) le_rfl
  obtain ⟨v, hvG, hvdist, hweak⟩ := ekeland_scaled G hGp hGl hGlb hε hlam hGu'
  have hv_fin : G v < ⊤ := lt_of_le_of_lt hvG (by rw [hGu]; exact EReal.coe_lt_top 0)
  -- the perturbation `K(z) = (ε / lam) ‖z - v‖`
  set k : ℝ := ε / lam with hk
  have hk0 : 0 < k := div_pos hε hlam
  set K : E → EReal := fun z => ((k * ‖z - v‖ : ℝ) : EReal) with hKdef
  have hKp : IsProper K := ⟨fun _ => EReal.coe_ne_bot _, ⟨v, EReal.coe_ne_top _⟩⟩
  have hKc : ConvexOn ℝ {y | K y < ⊤} (fun y => (K y).toReal) := by
    have hdom : {y | K y < ⊤} = univ := by
      ext y
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact EReal.coe_lt_top _
    rw [hdom]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [hKdef, EReal.toReal_coe, smul_eq_mul]
    have e : a • x + (1 - a) • y - v = a • (x - v) + (1 - a) • (y - v) := by module
    rw [e]
    have h1 : ‖a • (x - v) + (1 - a) • (y - v)‖ ≤ a * ‖x - v‖ + (1 - a) * ‖y - v‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith
  have hKl : LowerSemicontinuous K :=
    (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const)))
      ).lowerSemicontinuous
  have hKv : K ((ContinuousLinearMap.id ℝ E) v) < ⊤ := EReal.coe_lt_top _
  have hCQ : ∃ x, G x < ⊤ ∧ K ((ContinuousLinearMap.id ℝ E) x) < ⊤ ∧
      ContinuousAt K ((ContinuousLinearMap.id ℝ E) x) :=
    ⟨v, hv_fin, hKv, (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const)))
      ).continuousAt⟩
  -- `v` minimizes `G + K`
  have hHp : IsProper (fun z => G z + K ((ContinuousLinearMap.id ℝ E) z)) :=
    ⟨fun z => EReal.add_ne_bot_iff.mpr ⟨hGp.1 z, hKp.1 _⟩,
      ⟨v, EReal.add_ne_top hv_fin.ne (EReal.coe_ne_top _)⟩⟩
  have hKvv : K v = 0 := by simp [hKdef]
  have hHv : G v + K ((ContinuousLinearMap.id ℝ E) v) < ⊤ := by
    simp only [ContinuousLinearMap.id_apply, hKvv, add_zero]
    exact hv_fin
  have h0 : (0 : StrongDual ℝ E) ∈
      subdifferential (fun z => G z + K ((ContinuousLinearMap.id ℝ E) z)) v := by
    refine (zero_mem_subdifferential_iff _ hHp v hHv).mpr fun y => ?_
    simp only [ContinuousLinearMap.id_apply, hKvv, add_zero]
    exact hweak y
  rw [sum_comp_subdifferential G K hGp hKp hGc hKc hGl hKl (ContinuousLinearMap.id ℝ E) hCQ v
    hv_fin hKv] at h0
  obtain ⟨u₁, hu₁, q, hq, hsum⟩ := h0
  rw [ContinuousLinearMap.comp_id] at hsum
  have hq' : u₁ = -q := eq_neg_of_add_eq_zero_left hsum.symm
  -- `‖q‖ ≤ ε / lam`
  have hqb : ∀ w, q w ≤ k * ‖w‖ := by
    intro w
    have h := hq.2.2 (v + w)
    simp only [ContinuousLinearMap.id_apply, hKdef, sub_self, norm_zero, mul_zero, EReal.coe_zero,
      zero_add, add_sub_cancel_left, EReal.coe_le_coe_iff] at h
    exact h
  have hqn : ‖q‖ ≤ k := by
    refine ContinuousLinearMap.opNorm_le_bound q hk0.le fun w => ?_
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, hqb w⟩
    have := hqb (-w)
    simp only [norm_neg, map_neg] at this
    linarith
  -- `ustar + u₁` is a subgradient of `F` at `v`
  have hFv : F v < ⊤ := (add_coe_lt_top_iff _ _).mp hv_fin
  refine ⟨v, u₁ + ustar, ⟨hF.1 v, hFv.ne, fun y => ?_⟩, hvdist, ?_⟩
  · have hyu := hu₁.2.2 y
    lift F v to ℝ using ⟨hFv.ne, hF.1 v⟩ with d₀ hd₀
    by_cases hy : F y = ⊤
    · rw [hy]
      exact le_top
    · have hyb := hF.1 y
      lift F y to ℝ using ⟨hy, hyb⟩ with d hd
      simp only [hGdef, ← hd₀, ← hd, ← EReal.coe_add, EReal.coe_le_coe_iff] at hyu
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff, add_apply, map_sub] at hyu ⊢
      linarith
  · have e : ustar - (u₁ + ustar) = q := by rw [hq']; abel
    rw [e]
    exact hqn

/-- **Corollary I.6.2** (Ekeland and Temam 1999, Chapter I, Section 6.3, p. 32): the set of
points where a proper convex lower semicontinuous function `F` on a Banach space is
subdifferentiable is dense in its effective domain. -/
theorem subdifferentiable_dense [CompleteSpace E] (F : E → EReal) (hF : IsProper F)
    (hc : ConvexOn ℝ {x | F x < ⊤} (fun x => (F x).toReal)) (hl : LowerSemicontinuous F) :
    {x | F x < ⊤} ⊆ closure {x | (subdifferential F x).Nonempty} := by
  intro u₀ hu₀
  rw [Metric.mem_closure_iff]
  intro δ hδ
  -- an `ε`-subgradient at `u₀`, with `ε = (δ / 2) ^ 2`, from the representation by minorants
  have hε : 0 < (δ / 2) ^ 2 := by positivity
  have hu_ne : F u₀ ≠ ⊤ := (show F u₀ < ⊤ from hu₀).ne
  have hrep := affine_minorant_representation F hF hc hl u₀
  obtain ⟨r, hr⟩ : ∃ r : ℝ, F u₀ = (r : EReal) :=
    ⟨(F u₀).toReal, (EReal.coe_toReal hu_ne (hF.1 u₀)).symm⟩
  have hlt : ((r - (δ / 2) ^ 2 : ℝ) : EReal) < F u₀ :=
    hr ▸ EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [hrep, lt_iSup_iff] at hlt
  obtain ⟨p, hp⟩ := hlt
  rw [lt_iSup_iff] at hp
  obtain ⟨c, hcp⟩ := hp
  rw [lt_iSup_iff] at hcp
  obtain ⟨hmin, hval⟩ := hcp
  rw [EReal.coe_lt_coe_iff] at hval
  have hsub : ∀ v, F u₀ + ((p (v - u₀) : ℝ) : EReal) ≤ F v + (((δ / 2) ^ 2 : ℝ) : EReal) := by
    intro v
    by_cases hv : F v = ⊤
    · rw [hv, EReal.top_add_coe]
      exact le_top
    · lift F v to ℝ using ⟨hv, hF.1 v⟩ with d hd
      have h1 := hmin v
      rw [← hd, EReal.coe_le_coe_iff] at h1
      rw [hr, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, map_sub]
      linarith
  obtain ⟨v, vstar, hvs, hdist, -⟩ :=
    brondsted_rockafellar F hF hc hl hu_ne hε hsub (half_pos hδ)
  refine ⟨v, ⟨vstar, hvs⟩, ?_⟩
  rw [dist_eq_norm]
  linarith

end AnalysisBase.Convex
