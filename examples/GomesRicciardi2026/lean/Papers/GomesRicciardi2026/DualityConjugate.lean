/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualitySetup
import AnalysisBase.Convex.Perspective

/-!
# The pointwise conjugate of the integrand of `𝒢` (paper 1255–1261)

Record: `docs/proposals/GR-DUALITY.md`. The library's `conjugate_hamiltonian_composition`
computes the conjugate of `(a, b) ↦ F^*(-a + H(b))` on `ℝ × E`; the integral functional lives on
`C(K, ℝ^{N+1})`. This file transports the computation along the linear equivalence
`ℝ^{N+1} ≃ ℝ × ℝ^N` (`Φ`, first coordinate against the rest) and verifies the hypotheses of the
library lemma for the paper's `F` (`Fext`) and `H`:

* `conjugate_comp_equiv`: `(f ∘ e)^*(p) = f^*(p ∘ e⁻¹)` for a continuous linear equivalence;
* `lsc_Fext`, `isProper_Fext`, `convexOn_Fext`: the properties of `F` extended by `+∞`
  (`GR-CONJ-DOMAIN`: lower semicontinuity of the extension holds here because `F` is continuous on
  the closed half-line `[0,∞)`, which the paper does not say);
* `conjugate_jG_pointwise`: for every `x` in the open cylinder and every `ρ ∈ ℝ^{N+1}`,
  `(jG x)^*(ρ) = F(-ρ₀) + m L(w/m)` with `m = -ρ₀`, `w = -(ρ₁,…,ρ_N)`, `L(v) = H^*(-v)`, the
  right side being the perspective of `L` at `(m, w)` (`+∞` for `m < 0`, and for `m = 0`, `w ≠ 0`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- The conjugate of a composition with a continuous linear equivalence. -/
theorem conjugate_comp_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (g : F → EReal)
    (p : StrongDual ℝ E) :
    conjugate (fun z => g (e z)) p = conjugate g (p.comp (e.symm : F →L[ℝ] E)) := by
  unfold conjugate
  have h := e.toEquiv.iSup_comp
    (g := fun y => ((p.comp (e.symm : F →L[ℝ] E)) y : EReal) - g y)
  rw [← h]
  congr 1
  funext z
  simp

/-- The linear equivalence `ℝ^{N+1} ≃ ℝ × ℝ^N`: the time slot against the space slot. -/
def splitEquiv (N : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin N) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (z 0, toE (tailE z))
      invFun := fun p => WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun z => by
        ext i
        refine Fin.cases ?_ (fun k => ?_) i <;> simp [tailE, toE]
      right_inv := fun p => by
        ext
        · simp
        · simp [tailE, toE] }

theorem splitEquiv_apply (z : EuclideanSpace ℝ (Fin (N + 1))) :
    splitEquiv N z = (z 0, toE (tailE z)) := rfl

section FExt

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
  {x : Point N} (hx : x ∈ boxOpen a b)

include hp ht hx

theorem isProper_Fext : IsProper (Fext f t x) := by
  refine ⟨fun m => ?_, 0, ?_⟩
  · unfold Fext; split_ifs <;> simp
  · simp [Fext]

theorem convexOn_Fext :
    ConvexOn ℝ {m | Fext f t x m < ⊤} (fun m => (Fext f t x m).toReal) := by
  obtain ⟨K, hK, hKb⟩ := Fprim_growth hp
  have hset : {m | Fext f t x m < ⊤} = Ici 0 := by
    ext m
    simp only [mem_ofPred_eq, mem_Ici, Fext]
    split_ifs with h <;> simp [h]
  rw [hset]
  refine (((hKb t ht x hx).1).convexOn).congr fun m hm => ?_
  simp [Fext, mem_Ici.mp hm]

theorem continuousWithinAt_Fprim {m : ℝ} (hm : 0 ≤ m) :
    ContinuousWithinAt (Fprim f t x) (Ici 0) m :=
  (Fprim_hasDerivWithinAt hp ht hx hm).continuousWithinAt

/-- `F` extended by `+∞` is lower semicontinuous: it is continuous on the closed half-line
(this is the qualification `GR-CONJ-DOMAIN` that the paper does not state). -/
theorem lsc_Fext : LowerSemicontinuous (Fext f t x) := by
  intro m y hy
  by_cases hm : 0 ≤ m
  · have hFm : Fext f t x m = ((Fprim f t x m : ℝ) : EReal) := by simp [Fext, hm]
    rw [hFm] at hy
    obtain ⟨c, hyc, hcF⟩ := EReal.lt_iff_exists_real_btwn.mp hy
    have hc : c < Fprim f t x m := EReal.coe_lt_coe_iff.mp hcF
    have h1 : ∀ᶠ m' in 𝓝[Ici 0] m, c < Fprim f t x m' :=
      (continuousWithinAt_Fprim hp ht hx hm).eventually (lt_mem_nhds hc)
    have h2 : ∀ᶠ m' in 𝓝[Iio 0] m, y < Fext f t x m' := by
      refine eventually_nhdsWithin_of_forall fun m' hm' => ?_
      have : ¬ (0 ≤ m') := not_le.mpr hm'
      simp only [Fext, this, ite_false]
      exact hy.trans (EReal.coe_lt_top _)
    have h3 : ∀ᶠ m' in 𝓝[Ici 0] m, y < Fext f t x m' := by
      filter_upwards [h1, self_mem_nhdsWithin] with m' h1' hm'
      have hm'' : 0 ≤ m' := hm'
      simp only [Fext, hm'', ite_true]
      exact lt_trans hyc (EReal.coe_lt_coe_iff.mpr h1')
    have hunion : 𝓝 m = 𝓝[Iio 0] m ⊔ 𝓝[Ici 0] m := by
      rw [← nhdsWithin_union, Iio_union_Ici, nhdsWithin_univ]
    rw [hunion]
    exact Filter.eventually_sup.mpr ⟨h2, h3⟩
  · have hy' : y < ⊤ := by simpa [Fext, hm] using hy
    have : ∀ᶠ m' in 𝓝 m, m' < 0 := Iio_mem_nhds (not_le.mp hm)
    filter_upwards [this] with m' hm'
    have : ¬ (0 ≤ m') := not_le.mpr hm'
    simp only [Fext, this, ite_false]
    exact hy'

theorem Fext_neg {m : ℝ} (hm : m < 0) : Fext f t x m = ⊤ := by
  simp [Fext, not_le.mpr hm]

theorem Fext_conjugate_lt_top (s : ℝ) :
    conjugate (Fext f t x) (s • ContinuousLinearMap.id ℝ ℝ) < ⊤ := by
  rw [Fstar_eq_conjugate hp ht hx s]; exact EReal.coe_lt_top _

end FExt

section HExt

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) {x : Point N} (hx : x ∈ boxOpen a b)

include hp hx

/-- `H^*` is finite on all of the dual (`rem21`). -/
theorem HE_conjugate_lt_top (p : StrongDual ℝ (EuclideanSpace ℝ (Fin N))) :
    conjugate (fun z => ((HE H x z : ℝ) : EReal)) p < ⊤ := by
  set v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm p with hv
  have : p = innerSL ℝ (toE (WithLp.ofLp v)) := by
    ext w
    rw [innerSL_apply_apply]
    exact ((InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm)
  rw [this, conjugate_eq_Hstar' hp hx]
  exact EReal.coe_lt_top _

end HExt

section Pointwise

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)

include hp

/-- **The conjugate of the integrand of `𝒢` (paper 1255–1261).** For `x` in the open cylinder and
`ρ ∈ ℝ^{N+1}`, with `m = -ρ₀` and `w = -(ρ₁,…,ρ_N)`:
`(jG x)^*(ρ) = F(t,x,m) + m L(x, w/m)`, where `L(x,v) = H^*(x,-v)`, `m L(x,w/m)` is the
perspective of `L`, equal to `+∞` for `m < 0` and for `m = 0`, `w ≠ 0`, and to `0` at the vacuum
`(m,w) = (0,0)`. -/
theorem conjugate_jG_pointwise {x : CylK a b T} (hx : x.1.2 ∈ boxOpen a b)
    (ρ : EuclideanSpace ℝ (Fin (N + 1))) :
    conjugate (fun z => ((jG (a := a) (b := b) (T := T) f H x z : ℝ) : EReal))
        (InnerProductSpace.toDual ℝ _ ρ) =
      Fext f x.1.1 x.1.2 (-(ρ 0)) +
        perspective (fun v => (conjugate (fun y => ((HE H x.1.2 y : ℝ) : EReal))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (-v))).toReal)
          (-(ρ 0), -(toE (tailE ρ))) := by
  have ht : x.1.1 ∈ Icc (0 : ℝ) T := CylK.time_mem x
  set g : ℝ × EuclideanSpace ℝ (Fin N) → EReal := fun z =>
    conjugate (Fext f x.1.1 x.1.2) ((-z.1 + HE H x.1.2 z.2) • ContinuousLinearMap.id ℝ ℝ) with hg
  have hj : (fun z => ((jG (a := a) (b := b) (T := T) f H x z : ℝ) : EReal)) =
      fun z => g (splitEquiv N z) := by
    funext z
    rw [jG_eq_of_mem hp hx, hg]
    simp only [splitEquiv_apply]
    rw [Fstar_eq_conjugate hp ht hx]
    rfl
  rw [hj, conjugate_comp_equiv]
  have hlin : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) ρ).comp
      ((splitEquiv N).symm : ℝ × EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N + 1))) =
      ((-(-(ρ 0))) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin N))) +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (-(-(toE (tailE ρ))))).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin N))) := by
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨u, v⟩ := p
    simp [splitEquiv, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_succ,
      tailE, mul_comm]
  rw [hlin]
  exact conjugate_hamiltonian_composition (Fext f x.1.1 x.1.2) (isProper_Fext hp ht hx)
    (convexOn_Fext hp ht hx) (lsc_Fext hp ht hx) (fun m hm => Fext_neg hp ht hx hm)
    (Fext_conjugate_lt_top hp ht hx) (HE H x.1.2) (HE_conjugate_lt_top hp hx) (-(ρ 0))
    (-(toE (tailE ρ)))

end Pointwise

end GomesRicciardiChallenge
