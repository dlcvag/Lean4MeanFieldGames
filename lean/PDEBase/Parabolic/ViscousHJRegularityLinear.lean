/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJRegularityMap

/-!
# Local weighted regularity for the linearized equation: the fixed point

Third file of the packet `TRAN-VISCOUS-HJ-REGULARITY` (plan in `ViscousHJRegularity.lean`).

For `τ` small (`τ (|λ| + B₀ + B₁) ≤ 1/2` and `4 c₁ √(τ/ε) (|λ| + B₀ + B₁) ≤ 1/2`) the map
`linMap` of `ViscousHJRegularityMap.lean` is a contraction of the closed set of consistent jets,
so it has a fixed point.  This file extracts from it a function `W` on `ℝⁿ × (0, τ]` that is
`σ + v` with `(v, Dv, D²v)` the fixed point, and proves that it is a mild solution of the
linearized equation, `C²` in `x`, with `‖D²W - D²σ‖` bounded.

## Main declarations

* `lin_local_exists`: existence of such a `W`, with explicit bounds on `W - σ`, `D(W - σ)`,
  `D²(W - σ)`.
* `IsMildLinear`: the mild (Duhamel) form of the linearized equation.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators BoundedContinuousFunction

noncomputable section

namespace PDEBase.Parabolic

section Fixed

variable {n : ℕ} {ε : ℝ} (lam : ℝ) {b : Eucl n × ℝ → Eucl n} {c : Eucl n × ℝ → ℝ}
  {σ : Eucl n × ℝ → ℝ} {A0 A1 A2 B0 B1 C0 C1 : ℝ} {τ : ℝ}

theorem linMap_contracting (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (hs1 : τ * (|lam| + B0 + B1) ≤ 1 / 2)
    (hs2 : 4 * 2 ^ ((n : ℝ) / 2) * √(τ / ε) * (|lam| + B0 + B1) ≤ 1 / 2) :
    ContractingWith (2⁻¹ : NNReal) (linMap ε lam b c σ hH hτ) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
  · rw [← NNReal.coe_lt_coe]; norm_num
  · have h := linMap_dist_le lam hH hτ hs1 hs2 X Y
    have e : (((2⁻¹ : NNReal)) : ℝ) = 1 / 2 := by norm_num
    rw [e]
    exact h

theorem exists_fixed_triple (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (hs1 : τ * (|lam| + B0 + B1) ≤ 1 / 2)
    (hs2 : 4 * 2 ^ ((n : ℝ) / 2) * √(τ / ε) * (|lam| + B0 + B1) ≤ 1 / 2) :
    ∃ X : LinTriple n τ, ∃ hX : Consistent X, linImg ε lam b c σ hH hτ ⟨X, hX⟩ = X := by
  have hcl : IsClosed {X : LinTriple n τ | Consistent X} := isClosed_consistent
  haveI : CompleteSpace ↥{X : LinTriple n τ | Consistent X} := hcl.completeSpace_coe
  haveI : Nonempty ↥{X : LinTriple n τ | Consistent X} := ⟨⟨0, consistent_zero⟩⟩
  have hfix := ContractingWith.fixedPoint_isFixedPt (linMap_contracting lam hH hτ hs1 hs2)
  exact ⟨_, (ContractingWith.fixedPoint (linMap ε lam b c σ hH hτ)
    (linMap_contracting lam hH hτ hs1 hs2)).2, congrArg Subtype.val hfix⟩

/-- The common bound for the jets of the correction: twice the norm of the image of `0`. -/
def linBound (n : ℕ) (ε lam A0 A1 A2 B0 B1 C0 C1 τ : ℝ) : ℝ :=
  2 * max (imgC0 lam A0 A1 B0 C0 0 * τ)
    (max (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC0 lam A0 A1 B0 C0 0))
      (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC1 lam A1 B0 B1 C1 0 +
        2 * (B0 * A2) * ε ^ (-(1 / 2 : ℝ)))))

theorem linBound_nonneg (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ) :
    0 ≤ linBound n ε lam A0 A1 A2 B0 B1 C0 C1 τ := by
  have h0 := imgC0_nonneg lam hH (le_refl (0 : ℝ))
  unfold linBound
  have : 0 ≤ imgC0 lam A0 A1 B0 C0 0 * τ := mul_nonneg h0 hτ.le
  have := le_max_left (imgC0 lam A0 A1 B0 C0 0 * τ)
    (max (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC0 lam A0 A1 B0 C0 0))
      (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC1 lam A1 B0 B1 C1 0 +
        2 * (B0 * A2) * ε ^ (-(1 / 2 : ℝ)))))
  linarith

/-- The fixed point is bounded by `linBound`. -/
theorem norm_fixed_le (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (hs1 : τ * (|lam| + B0 + B1) ≤ 1 / 2)
    (hs2 : 4 * 2 ^ ((n : ℝ) / 2) * √(τ / ε) * (|lam| + B0 + B1) ≤ 1 / 2)
    {X : LinTriple n τ} (hX : Consistent X) (hfix : linImg ε lam b c σ hH hτ ⟨X, hX⟩ = X) :
    ‖X‖ ≤ linBound n ε lam A0 A1 A2 B0 B1 C0 C1 τ := by
  have hε := hH.eps_pos
  set T0 : LinTriple n τ := linImg ε lam b c σ hH hτ ⟨0, consistent_zero⟩ with hT0
  have hB : ‖T0‖ ≤ linBound n ε lam A0 A1 A2 B0 B1 C0 C1 τ / 2 := by
    have hnn := linBound_nonneg lam hH hτ
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · refine (BoundedContinuousFunction.norm_le (by linarith)).mpr fun q => ?_
      have := norm_rawV_le lam hH hτ (X := (0 : LinTriple n τ)) consistent_zero q
      rw [norm_zero] at this
      refine this.trans ?_
      unfold linBound
      have := le_max_left (imgC0 lam A0 A1 B0 C0 0 * τ)
        (max (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC0 lam A0 A1 B0 C0 0))
          (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC1 lam A1 B0 B1 C1 0 +
            2 * (B0 * A2) * ε ^ (-(1 / 2 : ℝ)))))
      linarith
    · refine (BoundedContinuousFunction.norm_le (by linarith)).mpr fun q => ?_
      have := norm_rawP_le lam hH hτ (X := (0 : LinTriple n τ)) consistent_zero q
      rw [norm_zero] at this
      refine this.trans ?_
      unfold linBound
      have h1 := le_max_left (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC0 lam A0 A1 B0 C0 0))
        (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC1 lam A1 B0 B1 C1 0 +
          2 * (B0 * A2) * ε ^ (-(1 / 2 : ℝ))))
      have h2 := le_max_right (imgC0 lam A0 A1 B0 C0 0 * τ)
        (max (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC0 lam A0 A1 B0 C0 0))
          (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC1 lam A1 B0 B1 C1 0 +
            2 * (B0 * A2) * ε ^ (-(1 / 2 : ℝ)))))
      linarith
    · refine (BoundedContinuousFunction.norm_le (by linarith)).mpr fun q => ?_
      have := norm_rawQ_le lam hH hτ (X := (0 : LinTriple n τ)) consistent_zero q
      rw [norm_zero] at this
      refine this.trans ?_
      unfold linBound
      have h1 := le_max_right (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC0 lam A0 A1 B0 C0 0))
        (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC1 lam A1 B0 B1 C1 0 +
          2 * (B0 * A2) * ε ^ (-(1 / 2 : ℝ))))
      have h2 := le_max_right (imgC0 lam A0 A1 B0 C0 0 * τ)
        (max (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC0 lam A0 A1 B0 C0 0))
          (4 * 2 ^ ((n : ℝ) / 2) * (√(τ / ε) * imgC1 lam A1 B0 B1 C1 0 +
            2 * (B0 * A2) * ε ^ (-(1 / 2 : ℝ)))))
      linarith
  have hd := linMap_dist_le lam hH hτ hs1 hs2 ⟨X, hX⟩ ⟨0, consistent_zero⟩
  have e1 : linMap ε lam b c σ hH hτ ⟨X, hX⟩ = ⟨X, hX⟩ := Subtype.ext hfix
  rw [e1] at hd
  have hd1 : dist X T0 ≤ (1 / 2) * ‖X‖ := by
    have : dist (⟨X, hX⟩ : ↥{X : LinTriple n τ | Consistent X})
        (linMap ε lam b c σ hH hτ ⟨0, consistent_zero⟩)
        = dist X T0 := rfl
    have h2 : dist (⟨X, hX⟩ : ↥{X : LinTriple n τ | Consistent X})
        (⟨0, consistent_zero⟩ : ↥{X : LinTriple n τ | Consistent X}) = ‖X‖ := by
      rw [Subtype.dist_eq, dist_zero_right]
    rw [this, h2] at hd
    exact hd
  have h3 : ‖X‖ ≤ dist X T0 + ‖T0‖ := by
    calc ‖X‖ = ‖(X - T0) + T0‖ := by rw [sub_add_cancel]
      _ ≤ ‖X - T0‖ + ‖T0‖ := norm_add_le _ _
      _ = dist X T0 + ‖T0‖ := by rw [dist_eq_norm]
  linarith

theorem heatDuhamelBounded_congr' {f g : Eucl n × ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ y s, 0 < s → s ≤ t → f (y, s) = g (y, s)) (x : Eucl n) :
    heatDuhamelBounded ε f x t = heatDuhamelBounded ε g x t := by
  unfold heatDuhamelBounded
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
  rw [Set.uIoc_of_le ht] at hs
  show heatCauchy (fun y => f (y, s)) x (ε * (t - s)) =
    heatCauchy (fun y => g (y, s)) x (ε * (t - s))
  have : (fun y => f (y, s)) = fun y => g (y, s) := funext fun y => h y s hs.1 hs.2
  rw [this]

/-- The mild (Duhamel) form of the linearized equation
`w_t - ε Δw = -(λ w + b · Dw + c)` on `ℝⁿ × (0, T]`, with free solution `σ`. -/
def IsMildLinear (ε lam : ℝ) (b : Eucl n × ℝ → Eucl n) (c : Eucl n × ℝ → ℝ)
    (σ w : Eucl n × ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) T,
    w (x, t) = σ (x, t) +
      heatDuhamelBounded ε (linForce lam b c w (fun p => dx1 w p.1 p.2)) x t

/-- **Local weighted regularity of the linearized equation (existence).** For `τ` small there is a
function `W = σ + v` that is a mild solution of the linearized equation on `(0, τ]`, `C²` in `x`
with continuous jets, and such that `v`, `Dv`, `D²v` are bounded by `linBound`.  Since
`‖D²σ(t)‖ ≤ A₂ t^{-1/2}`, `‖D²W(t)‖ ≤ A₂ t^{-1/2} + linBound`. -/
theorem lin_local_exists (hH : LinHyp ε b c σ A0 A1 A2 B0 B1 C0 C1) (hτ : 0 < τ)
    (hs1 : τ * (|lam| + B0 + B1) ≤ 1 / 2)
    (hs2 : 4 * 2 ^ ((n : ℝ) / 2) * √(τ / ε) * (|lam| + B0 + B1) ≤ 1 / 2) :
    ∃ W : Eucl n × ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) τ, ContDiff ℝ 2 (fun y => W (y, t))) ∧
      IsMildLinear ε lam b c σ W τ ∧
      ContinuousOn W (univ ×ˢ Ioc 0 τ) ∧
      ContinuousOn (fun p : Eucl n × ℝ => dx1 W p.1 p.2) (univ ×ˢ Ioc 0 τ) ∧
      ContinuousOn (fun p : Eucl n × ℝ => dx2 W p.1 p.2) (univ ×ˢ Ioc 0 τ) ∧
      ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) τ,
        ‖W (x, t) - σ (x, t)‖ ≤ linBound n ε lam A0 A1 A2 B0 B1 C0 C1 τ ∧
        ‖dx1 W x t - dx1 σ x t‖ ≤ linBound n ε lam A0 A1 A2 B0 B1 C0 C1 τ ∧
        ‖dx2 W x t - dx2 σ x t‖ ≤ linBound n ε lam A0 A1 A2 B0 B1 C0 C1 τ := by
  obtain ⟨X, hX, hfix⟩ := exists_fixed_triple lam hH hτ hs1 hs2
  have hNX := norm_fixed_le lam hH hτ hs1 hs2 hX hfix
  have hc1 : ∀ q : TDom n τ, imgV ε lam b c σ hτ X (coeT q) = X.1 q := fun q => by
    have := congrArg (fun Y : LinTriple n τ => Y.1 q) hfix
    exact this
  have hc2 : ∀ q : TDom n τ, dx1 (imgV ε lam b c σ hτ X) q.1 q.2 = X.2.1 q := fun q => by
    have := congrArg (fun Y : LinTriple n τ => Y.2.1 q) hfix
    exact this
  have hc3 : ∀ q : TDom n τ, dx2 (imgV ε lam b c σ hτ X) q.1 q.2 = X.2.2 q := fun q => by
    have := congrArg (fun Y : LinTriple n τ => Y.2.2 q) hfix
    exact this
  have hW1 : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) τ,
      jetW σ hτ X (x, t) = σ (x, t) + imgV ε lam b c σ hτ X (x, t) := by
    intro x t ht
    simp only [jetW]
    rw [extT_of_mem hτ _ x ht]
    exact congrArg _ (hc1 (x, ⟨t, ht⟩)).symm
  have hdx1 : ∀ x : Eucl n, ∀ s : ℝ, 0 < s →
      dx1 (jetW σ hτ X) x s = jetP σ hτ X (x, s) := fun x s hs =>
    (hasFDerivAt_jet hH hτ hX x hs).1.fderiv
  have hdx2 : ∀ x : Eucl n, ∀ s : ℝ, 0 < s →
      dx2 (jetW σ hτ X) x s = jetQ σ hτ X (x, s) := by
    intro x s hs
    have hfun : fderiv ℝ (fun y => jetW σ hτ X (y, s)) = fun y => jetP σ hτ X (y, s) :=
      funext fun y => (hasFDerivAt_jet hH hτ hX y hs).1.fderiv
    show fderiv ℝ (fderiv ℝ (fun y => jetW σ hτ X (y, s))) x = _
    rw [hfun]
    exact (hasFDerivAt_jet hH hτ hX x hs).2.fderiv
  refine ⟨jetW σ hτ X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have : (fun y => jetW σ hτ X (y, t)) = fun y => σ (y, t) + imgV ε lam b c σ hτ X (y, t) :=
      funext fun y => hW1 y t ht
    rw [this]
    exact (hH.σ_smooth t ht.1).add (imgV_contDiff lam hH hτ hX ht.1)
  · intro x t ht
    rw [hW1 x t ht]
    congr 1
    show heatDuhamelBounded ε (gOf lam b c σ hτ X) x t = _
    refine heatDuhamelBounded_congr' ht.1.le (fun y s hs hst => ?_) x
    show -(lam * jetW σ hτ X (y, s) + jetP σ hτ X (y, s) (b (y, s)) + c (y, s)) =
      -(lam * jetW σ hτ X (y, s) + dx1 (jetW σ hτ X) y s (b (y, s)) + c (y, s))
    rw [hdx1 y s hs]
  · exact (continuousOn_jetW hH hτ X).mono (prod_mono subset_rfl Ioc_subset_Ioi_self)
  · refine ((continuousOn_jetP hH hτ X).mono (prod_mono subset_rfl Ioc_subset_Ioi_self)).congr
      (fun p hp => ?_)
    exact hdx1 p.1 p.2 hp.2.1
  · refine ((continuousOn_jetQ hH hτ X).mono (prod_mono subset_rfl Ioc_subset_Ioi_self)).congr
      (fun p hp => ?_)
    exact hdx2 p.1 p.2 hp.2.1
  · intro x t ht
    have e0 : jetW σ hτ X (x, t) - σ (x, t) = extT hτ ⇑X.1 (x, t) := by simp [jetW]
    have e1 : dx1 (jetW σ hτ X) x t - dx1 σ x t = extT hτ ⇑X.2.1 (x, t) := by
      rw [hdx1 x t ht.1]; simp [jetP]
    have e2 : dx2 (jetW σ hτ X) x t - dx2 σ x t = extT hτ ⇑X.2.2 (x, t) := by
      rw [hdx2 x t ht.1]; simp [jetQ]
    refine ⟨?_, ?_, ?_⟩
    · rw [e0]; exact ((norm_extT_le hτ X.1 _).trans (norm_fst_le X)).trans hNX
    · rw [e1]
      exact ((norm_extT_le hτ X.2.1 _).trans
        ((norm_fst_le X.2).trans (norm_snd_le X))).trans hNX
    · rw [e2]
      exact ((norm_extT_le hτ X.2.2 _).trans
        ((norm_snd_le X.2).trans (norm_snd_le X))).trans hNX

end Fixed

end PDEBase.Parabolic

end
