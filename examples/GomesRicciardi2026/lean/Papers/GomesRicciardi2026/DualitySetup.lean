/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ConjugateFacts
import Papers.GomesRicciardi2026.CouplingFacts
import AnalysisBase.Convex.IntegralFunctionalContinuousMap
import AnalysisBase.Convex.ActionConjugateFinite

/-!
# The setting of the duality (paper `dualityA`, 1132–1160): the integral functional `𝒢`

Record: `docs/proposals/GR-DUALITY.md`. The paper applies the Fenchel–Rockafellar
theorem on `E = C(Q̄_T) × C(Q̄_T; ℝᴺ)`. Here `E` is `C(K, ℝ^{N+1})` with `K = Q̄_T` the closed
cylinder, a compact metric space, and the first coordinate is the time slot `a`, the remaining
`N` the space slot `b` (`gap:data-spaces`: the paper never says what `Q̄_T` and its measure are).

* `CylK a b T`: the closed cylinder `[0,T] × Ω̄` as a compact subtype of `ℝ × ℝᴺ`;
* `muK a b T`: the Lebesgue measure of the *open* cylinder, transported to `CylK`
  (the boundary is a null set, so nothing changes in the integrals of the paper);
* `jG`: the integrand `(t,x), (a,b) ↦ F^*(t,x, -a + H(x,b))` (1152), set to `0` off the open
  cylinder, where the paper's `H` and `f` are not given (hypothesis `item4`/`item2` live on `Ω`);
* `GG`: `𝒢(u) = ∫ jG (z) (u z) dz` on `C(K, ℝ^{N+1})`.

Proved: `jG` is jointly measurable, continuous in `(a,b)` on the open cylinder, locally bounded
with bounds that are constants (`jG_dominated`); so, by the library, `GG` is real-valued and
continuous on `C(K, ℝ^{N+1})` (`continuous_GG`) and convex (`convexOn_GG`): the continuity at
`D u_T` required by the qualification (1183–1184), and the convexity of 1177–1181.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- The closed cylinder `[0,T] × Ω̄` as a type (a compact metric space). -/
abbrev CylK (a b : Point N) (T : ℝ) : Type := ↥(closedCylinder a b T)

theorem CylK.time_mem (x : CylK a b T) : x.1.1 ∈ Icc (0 : ℝ) T :=
  (show x.1 ∈ Icc 0 T ×ˢ boxClosed a b from x.2).1

theorem isCompact_closedCylinder (a b : Point N) (T : ℝ) : IsCompact (closedCylinder a b T) := by
  unfold closedCylinder boxClosed
  exact isCompact_Icc.prod (isCompact_univ_pi fun i => isCompact_Icc)

theorem measurableSet_closedCylinder (a b : Point N) (T : ℝ) :
    MeasurableSet (closedCylinder a b T) :=
  (isCompact_closedCylinder a b T).isClosed.measurableSet

instance (a b : Point N) (T : ℝ) : CompactSpace (CylK a b T) :=
  isCompact_iff_compactSpace.mp (isCompact_closedCylinder a b T)

theorem cylinder_subset_closedCylinder (a b : Point N) (T : ℝ) :
    cylinder a b T ⊆ closedCylinder a b T := by
  unfold cylinder closedCylinder boxOpen boxClosed
  exact Set.prod_mono Ioo_subset_Icc_self (Set.pi_mono fun i _ => Ioo_subset_Icc_self)

/-- The Lebesgue measure of the open cylinder, as a measure on the closed cylinder. -/
def muK (a b : Point N) (T : ℝ) : Measure (CylK a b T) :=
  Measure.comap Subtype.val (cylMeasure a b T)

instance (a b : Point N) (T : ℝ) : IsFiniteMeasure (muK a b T) := by
  refine ⟨?_⟩
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_closedCylinder a b T)
  unfold muK
  rw [hemb.comap_apply, image_univ, Subtype.range_coe]
  refine lt_of_le_of_lt (Measure.le_iff'.mp Measure.restrict_le_self _) ?_
  exact (isCompact_closedCylinder a b T).measure_lt_top

theorem measurableSet_cylinder (a b : Point N) (T : ℝ) : MeasurableSet (cylinder a b T) :=
  measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)

/-- Almost every point of the closed cylinder lies in the open cylinder. -/
theorem ae_muK_mem (a b : Point N) (T : ℝ) : ∀ᵐ x ∂(muK a b T), x.1 ∈ cylinder a b T := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_closedCylinder a b T)
  rw [ae_iff]
  have hm : MeasurableSet {x : CylK a b T | ¬ x.1 ∈ cylinder a b T} :=
    (measurableSet_cylinder a b T).compl.preimage measurable_subtype_coe
  unfold muK
  rw [hemb.comap_apply]
  have : Subtype.val '' {x : CylK a b T | ¬ x.1 ∈ cylinder a b T} ⊆ (cylinder a b T)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩; exact hx
  refine le_antisymm ((measure_mono this).trans ?_) bot_le
  rw [Measure.restrict_apply' (measurableSet_cylinder a b T)]
  simp

/-- The first coordinate (the time slot `a`) is `z 0`, the space slot `b` is the tail. -/
def tailE (z : EuclideanSpace ℝ (Fin (N + 1))) : Point N := fun i => z i.succ

theorem continuous_tailE : Continuous (fun z : EuclideanSpace ℝ (Fin (N + 1)) => tailE z) := by
  unfold tailE
  fun_prop

theorem vnorm_tailE_le (z : EuclideanSpace ℝ (Fin (N + 1))) : vnorm (tailE z) ≤ ‖z‖ := by
  unfold vnorm
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_succ]
  have : ∑ i : Fin N, tailE z i * tailE z i = ∑ i : Fin N, ‖z i.succ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]; rfl
  simp only [dotProduct]
  rw [this]
  have := sq_nonneg ‖z 0‖
  linarith

theorem abs_apply_zero_le (z : EuclideanSpace ℝ (Fin (N + 1))) : |z 0| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le z 0

open scoped Classical in
/-- The integrand `F^*(t,x,-a + H(x,b))` of `𝒢` (1152), on `(a,b) = (z 0, tail z)`; set to `0`
at points of the boundary of the cylinder, where the data are not assumed to be defined. -/
def jG (f : ℝ → Point N → ℝ → ℝ) (H : Point N → Point N → ℝ) (x : CylK a b T)
    (z : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  if x.1.2 ∈ boxOpen a b then Fstar f x.1.1 x.1.2 (-(z 0) + H x.1.2 (tailE z)) else 0

section Integrand

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C)

include hp

theorem H_continuousAt_p {x : Point N} (hx : x ∈ boxOpen a b) : Continuous (H x) :=
  continuous_iff_continuousAt.mpr fun p => (hp.H_deriv x hx p).continuousAt

/-- `jG` is jointly measurable. -/
theorem jG_measurable : Measurable (Function.uncurry
    (jG (a := a) (b := b) (T := T) f H : CylK a b T → EuclideanSpace ℝ (Fin (N + 1)) → ℝ)) := by
  classical
  set S : Set (CylK a b T × EuclideanSpace ℝ (Fin (N + 1))) :=
    {w | w.1.1.2 ∈ boxOpen a b} with hS
  have hSo : IsOpen S := by
    have : S = (fun w : CylK a b T × EuclideanSpace ℝ (Fin (N + 1)) => w.1.1.2) ⁻¹' boxOpen a b :=
      rfl
    rw [this]
    refine IsOpen.preimage (by fun_prop) ?_
    exact isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo
  have hφ : ContinuousOn (fun w : CylK a b T × EuclideanSpace ℝ (Fin (N + 1)) =>
      (w.1.1.1, w.1.1.2, -(w.2 0) + H w.1.1.2 (tailE w.2))) S := by
    refine ContinuousOn.prodMk (by fun_prop) (ContinuousOn.prodMk (by fun_prop) ?_)
    refine ContinuousOn.add (by fun_prop) ?_
    have htl := continuous_tailE (N := N)
    have hmap : ContinuousOn (fun w : CylK a b T × EuclideanSpace ℝ (Fin (N + 1)) =>
        (w.1.1.2, tailE w.2)) S := (by fun_prop : Continuous _).continuousOn
    exact hp.H_continuous.comp hmap (fun w hw => ⟨hw, mem_univ _⟩)
  have hg : ContinuousOn (fun w : CylK a b T × EuclideanSpace ℝ (Fin (N + 1)) =>
      Fstar f w.1.1.1 w.1.1.2 (-(w.2 0) + H w.1.1.2 (tailE w.2))) S := by
    refine (Fstar_continuousOn hp).comp hφ ?_
    intro w hw
    exact ⟨CylK.time_mem w.1, hw, mem_univ _⟩
  have := hg.measurable_piecewise (s := S)
    (f := fun w : CylK a b T × EuclideanSpace ℝ (Fin (N + 1)) =>
      Fstar f w.1.1.1 w.1.1.2 (-(w.2 0) + H w.1.1.2 (tailE w.2))) (g := fun _ => 0)
    continuousOn_const hSo.measurableSet
  convert this using 1
  funext w
  simp only [Function.uncurry, jG, Set.piecewise, hS, mem_ofPred_eq]

theorem jG_eq_of_mem {x : CylK a b T} (hx : x.1.2 ∈ boxOpen a b)
    (z : EuclideanSpace ℝ (Fin (N + 1))) :
    jG (a := a) (b := b) (T := T) f H x z =
      Fstar f x.1.1 x.1.2 (-(z 0) + H x.1.2 (tailE z)) := by
  classical
  simp [jG, hx]

theorem jG_continuous (x : CylK a b T) : Continuous (jG (a := a) (b := b) (T := T) f H x) := by
  classical
  by_cases hx : x.1.2 ∈ boxOpen a b
  · have hxt : x.1.1 ∈ Icc (0 : ℝ) T := CylK.time_mem x
    have : jG (a := a) (b := b) (T := T) f H x = fun z => Fstar f x.1.1 x.1.2
        (-(z 0) + H x.1.2 (tailE z)) := funext (jG_eq_of_mem hp hx)
    rw [this]
    refine (Fstar_continuous hp hxt hx).comp ?_
    have := H_continuousAt_p hp hx
    have := continuous_tailE (N := N)
    fun_prop
  · have : jG (a := a) (b := b) (T := T) f H x = fun _ => 0 := by
      funext z; simp [jG, hx]
    rw [this]; exact continuous_const

/-- The fibre `(a,b) ↦ F^*(t,x,-a + H(x,b))` is convex (1177–1181): `F^*` is convex and
non-decreasing, and `(a,b) ↦ -a + H(x,b)` is convex. -/
theorem jG_convexOn (x : CylK a b T) : ConvexOn ℝ univ (jG (a := a) (b := b) (T := T) f H x) := by
  classical
  by_cases hx : x.1.2 ∈ boxOpen a b
  · have hxt : x.1.1 ∈ Icc (0 : ℝ) T := CylK.time_mem x
    have : jG (a := a) (b := b) (T := T) f H x = Fstar f x.1.1 x.1.2 ∘ fun z =>
        (-(z 0) + H x.1.2 (tailE z)) := funext (jG_eq_of_mem hp hx)
    rw [this]
    have hlin : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin (N + 1)) => -(z 0)) := by
      have := LinearMap.convexOn (-(EuclideanSpace.proj (0 : Fin (N + 1))).toLinearMap)
        (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (N + 1))))
      exact this
    have hH : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin (N + 1)) => H x.1.2 (tailE z)) := by
      let tl : EuclideanSpace ℝ (Fin (N + 1)) →ₗ[ℝ] Point N :=
        { toFun := tailE
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have := ((hp.H_strictConvex x.1.2 hx).convexOn).comp_linearMap tl
      rw [preimage_univ] at this
      exact this
    have hinner : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin (N + 1)) =>
        -(z 0) + H x.1.2 (tailE z)) := hlin.add hH
    refine ⟨convex_univ, fun z _ w _ u v hu hv huv => ?_⟩
    have h1 := hinner.2 (mem_univ z) (mem_univ w) hu hv huv
    have hmono := Fstar_monotone hp hxt hx h1
    have hconv := (Fstar_convexOn hp hxt hx).2 (mem_univ (-(z 0) + H x.1.2 (tailE z)))
      (mem_univ (-(w 0) + H x.1.2 (tailE w))) hu hv huv
    simpa only [Function.comp_apply, smul_eq_mul] using hmono.trans hconv
  · have : jG (a := a) (b := b) (T := T) f H x = fun _ => 0 := by
      funext z; simp [jG, hx]
    rw [this]; exact convexOn_const 0 convex_univ

/-- **Domination** (the hypothesis `hjdom` of the library's finite-conjugate criterion, for the
paper's integrand). On every ball `‖(a,b)‖ ≤ R` the integrand is bounded by a constant, uniform in
the point of the cylinder; this uses the growth of `H` (item 2, so that `-a + H(x,b)` is bounded
by `R + C(R^r+1)`) and the growth of `F^*` (`hp:FFstar`, 640). -/
theorem jG_bound {R : ℝ} (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : CylK a b T) (z : EuclideanSpace ℝ (Fin (N + 1))), ‖z‖ ≤ R →
      |jG (a := a) (b := b) (T := T) f H x z| ≤ B := by
  classical
  obtain ⟨K, hK, hKb⟩ := Fstar_bounds hp
  set S : ℝ := R + C * (R ^ r + 1) + C with hS
  have hCpos := hp.C_pos
  have hSpos : 0 ≤ S := by
    have : 0 ≤ C * (R ^ r + 1) := mul_nonneg hCpos.le (by positivity)
    rw [hS]; linarith
  refine ⟨K * (S ^ conjExp q + 1), by positivity, fun x z hz => ?_⟩
  by_cases hx : x.1.2 ∈ boxOpen a b
  · have hxt : x.1.1 ∈ Icc (0 : ℝ) T := CylK.time_mem x
    rw [jG_eq_of_mem hp hx, abs_of_nonneg (Fstar_nonneg hp hxt hx _)]
    refine (hKb x.1.1 hxt x.1.2 hx _).2.2.2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    have hv : vnorm (tailE z) ≤ R := (vnorm_tailE_le z).trans hz
    have hvr : vnorm (tailE z) ^ r ≤ R ^ r :=
      Real.rpow_le_rpow (Real.sqrt_nonneg _) hv (by linarith [hp.r_gt])
    have hH := (hp.H_growth x.1.2 hx (tailE z)).2
    have hz0 : |z 0| ≤ R := (abs_apply_zero_le z).trans hz
    have hmax : max (-(z 0) + H x.1.2 (tailE z)) 0 ≤ S := by
      refine max_le ?_ hSpos
      have := neg_abs_le (z 0)
      have := le_abs_self (-(z 0))
      rw [abs_neg] at this
      nlinarith
    have := Real.rpow_le_rpow (le_max_right _ _) hmax (conjExp_pos hp.q_gt).le
    linarith
  · simp only [jG, hx, ite_false, abs_zero]
    positivity

/-- The functional `𝒢(a,b) = ∫∫ F^*(t,x,-a + H(x,b)) dx dt` on `C(Q̄_T; ℝ^{N+1})` (1152). -/
def GG (f : ℝ → Point N → ℝ → ℝ) (H : Point N → Point N → ℝ)
    (u : C(CylK a b T, EuclideanSpace ℝ (Fin (N + 1)))) : ℝ :=
  ∫ x, jG (a := a) (b := b) (T := T) f H x (u x) ∂(muK a b T)

theorem jG_dominated : ∀ R : ℝ, 0 < R → ∃ B : CylK a b T → ℝ, Integrable B (muK a b T) ∧
    ∀ᵐ x ∂(muK a b T), ∀ z : EuclideanSpace ℝ (Fin (N + 1)), ‖z‖ ≤ R →
      |jG (a := a) (b := b) (T := T) f H x z| ≤ B x := by
  intro R hR
  obtain ⟨B, -, hB⟩ := jG_bound hp (T := T) (a := a) (b := b) hR
  exact ⟨fun _ => B, integrable_const B, Eventually.of_forall fun x z hz => hB x z hz⟩

/-- **`𝒢` is finite and continuous on `C(Q̄_T; ℝ^{N+1})`**: the continuity at `D u_T` needed for the
qualification (1183–1184), and the lower semicontinuity of 1175 (it is even continuous). -/
theorem GG_integrable_continuous :
    (∀ u : C(CylK a b T, EuclideanSpace ℝ (Fin (N + 1))),
      Integrable (fun x => jG (a := a) (b := b) (T := T) f H x (u x)) (muK a b T)) ∧
    Continuous (GG (a := a) (b := b) (T := T) f H) := by
  have hbound : ∀ R : ℝ, 0 < R → ∃ B : CylK a b T → ℝ, Integrable B (muK a b T) ∧
      ∀ᵐ x ∂(muK a b T), ∀ z : EuclideanSpace ℝ (Fin (N + 1)), ‖z‖ ≤ R →
        ‖jG (a := a) (b := b) (T := T) f H x z‖ ≤ B x := by
    intro R hR
    obtain ⟨B, hBi, hB⟩ := jG_dominated hp (T := T) R hR
    exact ⟨B, hBi, hB.mono fun x hx z hz => by simpa using hx z hz⟩
  exact continuous_integral_continuousMap (muK a b T) _ (jG_measurable hp)
    (Eventually.of_forall (jG_continuous hp)) hbound

/-- **`𝒢` is convex** (1177–1181). -/
theorem GG_convexOn : ConvexOn ℝ univ (GG (a := a) (b := b) (T := T) f H) :=
  convex_integral_continuousMap (muK a b T) _ (Eventually.of_forall (jG_convexOn hp))
    (GG_integrable_continuous hp).1

end Integrand

end GomesRicciardiChallenge
