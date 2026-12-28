/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Parabolic.EnergyUniqueness

/-!
# Energy uniqueness on an interval

Energy arguments for the heat equation on a bounded interval.
-/

open Set Filter MeasureTheory
open scoped Topology Interval

namespace PDEBase.Parabolic.EnergyUniqueness

/-- Joint continuity on a closed rectangle gives continuity of each spatial slice. -/
theorem continuousOn_slice {F : ℝ → ℝ → ℝ} {a b T t : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc a b))
    (ht : t ∈ Icc 0 T) : ContinuousOn (F t) (Icc a b) :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨ht, hx⟩)

/-- Integrating a jointly continuous function over the fixed spatial interval gives a
continuous function of time, including the endpoints. -/
theorem continuousOn_intervalIntegral {F : ℝ → ℝ → ℝ} {a b T : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc a b)) :
    ContinuousOn (fun t => ∫ x in a..b, F t x) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF.norm
  intro t ht
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [uIoc_of_le hab]
    exact ((continuousOn_slice hF hs).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Eventually.of_forall fun x hx =>
      hC (mem_image_of_mem (fun p : ℝ × ℝ => ‖F p.1 p.2‖)
        (show (s, x) ∈ Icc 0 T ×ˢ Icc a b from
          ⟨hs, Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using hx)⟩))
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun x hx =>
      (hF.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using hx)⟩)) t ht

/-- Differentiation under the spatial integral from continuous partial derivatives.
Compactness supplies the dominating bound; integrability is not left implicit. -/
theorem hasDerivAt_intervalIntegral {F G : ℝ → ℝ → ℝ} {a b T t : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc a b))
    (hG : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ Icc a b))
    (hderiv : ∀ s ∈ Ioo 0 T, ∀ x ∈ Icc a b, HasDerivAt (fun r => F r x) (G s x) s)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ∫ x in a..b, F s x) (∫ x in a..b, G t x) t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hG.norm
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := G) (bound := fun _ => C) (s := Ioo 0 T) (Ioo_mem_nhds ht.1 ht.2) ?_
    ((continuousOn_slice hF (Ioo_subset_Icc_self ht)).intervalIntegrable_of_Icc hab)
    ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [uIoc_of_le hab]
    exact ((continuousOn_slice hF (Ioo_subset_Icc_self hs)).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le hab]
    exact ((continuousOn_slice hG (Ioo_subset_Icc_self ht)).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact Eventually.of_forall fun x hx s hs =>
      hC (mem_image_of_mem (fun p : ℝ × ℝ => ‖G p.1 p.2‖)
        (show (s, x) ∈ Icc 0 T ×ˢ Icc a b from ⟨Ioo_subset_Icc_self hs,
          Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using hx)⟩))
  · exact Eventually.of_forall fun x hx s hs =>
      hderiv s hs x (Ioc_subset_Icc_self (by simpa [uIoc_of_le hab] using hx))

/-- A continuous function whose squared integral vanishes is zero throughout a nondegenerate
closed interval, including its boundary. -/
theorem eq_zero_of_integral_sq_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hzero : (∫ x in a..b, f x ^ 2) = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  by_contra hne
  have hpos := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc a b))
    (hf.pow 2) (fun y _ => sq_nonneg (f y)) ⟨x, hx, sq_pos_of_ne_zero hne⟩
  simp [hzero] at hpos

/-- Zero data have a classical solution, witnessing non-vacuity of the solution class. -/
def zeroSolution (a b T : ℝ) : ClassicalSolution a b T (fun _ _ => 0) where
  value := fun _ _ => 0
  dx := fun _ _ => 0
  dxx := fun _ _ => 0
  dt := fun _ _ => 0
  cont := continuousOn_const
  dx_cont := continuousOn_const
  dxx_cont := continuousOn_const
  dt_cont := continuousOn_const
  has_dx := fun _ _ _ _ => hasDerivAt_const _ _
  has_dxx := fun _ _ _ _ => hasDerivAt_const _ _
  has_dt := fun _ _ _ _ => hasDerivAt_const _ _
  equation := fun _ _ _ _ => sub_self _

/-- Every `C²` function on a nondegenerate closed rectangle has the derivative witnesses
used by `ClassicalSolution`, with forcing given by its time derivative minus its second
spatial derivative. So the class contains every jointly `C²` function; it is larger, since
it asks only for Evans's `C²₁` regularity. -/
theorem exists_classicalSolution {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    (u : ℝ → ℝ → ℝ)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Icc 0 T ×ˢ Icc a b)) :
    ∃ f : ℝ → ℝ → ℝ, ∃ v : ClassicalSolution a b T f, v.value = u := by
  let S : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc a b
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_Icc hab)
  let D := fderivWithin ℝ (Function.uncurry u) S
  let X : ℝ × ℝ → ℝ := fun p => D p (0, 1)
  let XX : ℝ × ℝ → ℝ := fun p => fderivWithin ℝ X S p (0, 1)
  have hD : ContDiffOn ℝ 1 D S := hu.fderivWithin hS (by norm_num)
  have hX : ContDiffOn ℝ 1 X S := hD.clm_apply contDiffOn_const
  have hXX : ContinuousOn XX S :=
    (hX.continuousOn_fderivWithin hS (by norm_num)).clm_apply continuousOn_const
  have hxderiv (F : ℝ × ℝ → ℝ) (hF : DifferentiableOn ℝ F S)
      (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun y => F (t, y))
        (fderivWithin ℝ F S (t, x) (0, 1)) x := by
    have hd := (hF (t, x) ⟨ht, Ioo_subset_Icc_self hx⟩).hasFDerivWithinAt
    apply hd.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact ⟨ht, hy⟩
  have htderiv (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (fun s => u s x) (D (t, x) (1, 0)) t := by
    have hd := (hu.differentiableOn (by norm_num) (t, x)
      ⟨Ioo_subset_Icc_self ht, hx⟩).hasFDerivWithinAt
    apply hd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact ⟨hs, hx⟩
  let v : ClassicalSolution a b T (fun t x => D (t, x) (1, 0) - XX (t, x)) :=
    { value := u
      dx := fun t x => X (t, x)
      dxx := fun t x => XX (t, x)
      dt := fun t x => D (t, x) (1, 0)
      cont := hu.continuousOn
      dx_cont := hX.continuousOn
      dxx_cont := hXX
      dt_cont := hD.continuousOn.clm_apply continuousOn_const
      has_dx := hxderiv (Function.uncurry u) (hu.differentiableOn (by norm_num))
      has_dxx := hxderiv X hX.differentiableOn_one
      has_dt := htderiv
      equation := fun _ _ _ _ => rfl }
  exact ⟨_, v, rfl⟩

/-- Subtracting solutions with the same forcing produces a homogeneous solution. -/
def ClassicalSolution.sub {a b T : ℝ} {f : ℝ → ℝ → ℝ}
    (u v : ClassicalSolution a b T f) : ClassicalSolution a b T (fun _ _ => 0) where
  value := fun t x => u.value t x - v.value t x
  dx := fun t x => u.dx t x - v.dx t x
  dxx := fun t x => u.dxx t x - v.dxx t x
  dt := fun t x => u.dt t x - v.dt t x
  cont := u.cont.sub v.cont
  dx_cont := u.dx_cont.sub v.dx_cont
  dxx_cont := u.dxx_cont.sub v.dxx_cont
  dt_cont := u.dt_cont.sub v.dt_cont
  has_dx := fun t ht x hx => (u.has_dx t ht x hx).sub (v.has_dx t ht x hx)
  has_dxx := fun t ht x hx => (u.has_dxx t ht x hx).sub (v.has_dxx t ht x hx)
  has_dt := fun t ht x hx => (u.has_dt t ht x hx).sub (v.has_dt t ht x hx)
  equation := fun t ht x hx => by
    have hu := u.equation t ht x hx
    have hv := v.equation t ht x hx
    linarith

/-- Continuity extends the homogeneous equation to the spatial endpoints. -/
theorem ClassicalSolution.heat_eq {a b T : ℝ} (hab : a < b)
    (u : ClassicalSolution a b T (fun _ _ => 0)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    EqOn (u.dt t) (u.dxx t) (Icc a b) := by
  have he : EqOn (u.dt t) (u.dxx t) (Ioo a b) :=
    fun x hx => sub_eq_zero.mp (u.equation t ht x hx)
  exact he.of_subset_closure
    (continuousOn_slice u.dt_cont (Ioo_subset_Icc_self ht))
    (continuousOn_slice u.dxx_cont (Ioo_subset_Icc_self ht)) Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne])

/-- Spatial integration by parts, with an explicit vanishing boundary contribution.
This form also applies to periodic endpoint data. -/
theorem ClassicalSolution.integral_mul_dxx {a b T : ℝ} (hab : a < b)
    {f : ℝ → ℝ → ℝ} (u : ClassicalSolution a b T f) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hboundary : u.value s b * u.dx t b = u.value s a * u.dx t a) :
    (∫ x in a..b, u.value s x * u.dxx t x) =
      -(∫ x in a..b, u.dx s x * u.dx t x) := by
  have hc := continuousOn_slice u.cont hs
  have hdxs := continuousOn_slice u.dx_cont hs
  have hdxt := continuousOn_slice u.dx_cont ht
  have hdxxt := continuousOn_slice u.dxx_cont ht
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by simpa [uIcc_of_le hab.le] using hc)
    (by simpa [uIcc_of_le hab.le] using hdxt)
    (by simpa [min_eq_left hab.le, max_eq_right hab.le] using u.has_dx s hs)
    (by simpa [min_eq_left hab.le, max_eq_right hab.le] using u.has_dxx t ht)
    (hdxs.intervalIntegrable_of_Icc hab.le) (hdxxt.intervalIntegrable_of_Icc hab.le)
  simpa [hboundary] using h

/-- The energy derivative is minus twice the squared spatial-gradient norm. -/
theorem ClassicalSolution.energy_hasDerivAt {a b T t : ℝ} (hab : a < b)
    (u : ClassicalSolution a b T (fun _ _ => 0)) (ht : t ∈ Ioo 0 T)
    (hboundary : u.value t b * u.dx t b = u.value t a * u.dx t a) :
    HasDerivAt (fun s => ∫ x in a..b, u.value s x ^ 2)
      (-2 * ∫ x in a..b, u.dx t x ^ 2) t := by
  have hc : ContinuousOn (Function.uncurry u.value) (Icc 0 T ×ˢ Icc a b) :=
    u.cont
  have hd := hasDerivAt_intervalIntegral
    (T := T) (F := fun s x => u.value s x ^ 2) (G := fun s x => 2 * (u.value s x * u.dt s x))
    hab.le (by convert hc.mul hc using 1; ext p; simp [pow_two, Function.uncurry_def])
    (by convert (hc.mul u.dt_cont).const_mul 2 using 1; simp [Function.uncurry_def])
    (fun s hs x hx => by
      convert (u.has_dt s hs x hx).pow 2 using 1
      simp
      ring) ht
  have he : (∫ x in a..b, 2 * (u.value t x * u.dt t x)) =
      -2 * ∫ x in a..b, u.dx t x ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    have hr : (∫ x in a..b, u.value t x * u.dt t x) =
        ∫ x in a..b, u.value t x * u.dxx t x := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp
      rw [u.heat_eq hab ht (by simpa [uIcc_of_le hab.le] using hx)]
    rw [hr, u.integral_mul_dxx hab (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht)
      hboundary]
    simp only [pow_two]
    ring
  exact hd.congr_deriv he

/-- The homogeneous heat energy decreases when the boundary term vanishes. -/
theorem ClassicalSolution.energy_antitone {a b T : ℝ} (hab : a < b)
    (u : ClassicalSolution a b T (fun _ _ => 0))
    (hboundary : ∀ t ∈ Icc 0 T,
      u.value t b * u.dx t b = u.value t a * u.dx t a) :
    AntitoneOn (fun t => ∫ x in a..b, u.value t x ^ 2) (Icc 0 T) := by
  have hc : ContinuousOn (Function.uncurry u.value) (Icc 0 T ×ˢ Icc a b) :=
    u.cont
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (continuousOn_intervalIntegral (T := T) (F := fun s x => u.value s x ^ 2)
      hab.le (by convert hc.mul hc using 1; ext p; simp [pow_two, Function.uncurry_def]))
  · intro t ht
    rw [interior_Icc] at ht
    exact (u.energy_hasDerivAt hab ht
      (hboundary t (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(u.energy_hasDerivAt hab ht (hboundary t (Ioo_subset_Icc_self ht))).deriv]
    have hn : 0 ≤ ∫ x in a..b, u.dx t x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
    linarith

/-- Zero initial data and vanishing boundary energy flux force a homogeneous solution to vanish. -/
theorem ClassicalSolution.zero_of_initial {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    (u : ClassicalSolution a b T (fun _ _ => 0))
    (hboundary : ∀ t ∈ Icc 0 T,
      u.value t b * u.dx t b = u.value t a * u.dx t a)
    (hinitial : ∀ x ∈ Icc a b, u.value 0 x = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, u.value t x = 0 := by
  intro t ht
  apply eq_zero_of_integral_sq_eq_zero hab (continuousOn_slice u.cont ht)
  apply le_antisymm
  · have hz : (∫ x in a..b, u.value 0 x ^ 2) = 0 := by
      calc
        _ = ∫ _ in a..b, (0 : ℝ) := intervalIntegral.integral_congr fun x hx => by
          rw [hinitial x (by simpa [uIcc_of_le hab.le] using hx)]
          simp
        _ = 0 := by simp
    simpa [hz] using u.energy_antitone hab hboundary ⟨le_rfl, hT.le⟩ ht ht.1
  · exact intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)

/-- Evans, §2.3.4, Theorem 10 (printed p. 63), in the narrower setting of a bounded
one-dimensional interval, for solutions in Evans's class `C²₁` up to the boundary. Two
solutions with the same forcing and initial and lateral Dirichlet data agree on the closed
cylinder. This is an at-most-one assertion, as established by the source's energy proof; it
asserts no existence for arbitrary data. Equality of the two traces replaces naming a common
boundary function. -/
theorem uniqueness {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {f : ℝ → ℝ → ℝ} (u v : ClassicalSolution a b T f)
    (hinitial : ∀ x ∈ Icc a b, u.value 0 x = v.value 0 x)
    (hboundary : ∀ t ∈ Icc 0 T,
      u.value t a = v.value t a ∧ u.value t b = v.value t b) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, u.value t x = v.value t x := by
  have hz := (u.sub v).zero_of_initial hab hT (fun t ht => by
    simp [ClassicalSolution.sub, (hboundary t ht).1, (hboundary t ht).2])
    (fun x hx => sub_eq_zero.mpr (hinitial x hx))
  exact fun t ht x hx => sub_eq_zero.mp (hz t ht x hx)

/-- Restricting the terminal time preserves the classical solution and its derivatives. -/
def ClassicalSolution.restrictTime {a b T S : ℝ} {f : ℝ → ℝ → ℝ}
    (u : ClassicalSolution a b T f) (hST : S ≤ T) : ClassicalSolution a b S f where
  value := u.value
  dx := u.dx
  dxx := u.dxx
  dt := u.dt
  cont := u.cont.mono (prod_mono (Icc_subset_Icc_right hST) Subset.rfl)
  dx_cont := u.dx_cont.mono (prod_mono (Icc_subset_Icc_right hST) Subset.rfl)
  dxx_cont := u.dxx_cont.mono (prod_mono (Icc_subset_Icc_right hST) Subset.rfl)
  dt_cont := u.dt_cont.mono (prod_mono (Icc_subset_Icc_right hST) Subset.rfl)
  has_dx := fun t ht => u.has_dx t ⟨ht.1, ht.2.trans hST⟩
  has_dxx := fun t ht => u.has_dxx t ⟨ht.1, ht.2.trans hST⟩
  has_dt := fun t ht => u.has_dt t ⟨ht.1, ht.2.trans_le hST⟩
  equation := fun t ht => u.equation t ⟨ht.1, ht.2.trans_le hST⟩

/-- Reflection in the time midpoint preserves joint continuity on the cylinder. -/
theorem continuousOn_time_reflection {F : ℝ → ℝ → ℝ} {a b T : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ => F (T - p.1) p.2) (Icc 0 T ×ˢ Icc a b) := by
  apply hF.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
  intro p hp
  exact ⟨⟨sub_nonneg.mpr hp.1.2, sub_le_self _ hp.1.1⟩, hp.2⟩

/-- The pairing of a homogeneous heat solution at reflected times has zero derivative.
The two integration-by-parts identities cancel, for both Dirichlet and periodic data. -/
theorem ClassicalSolution.pairing_hasDerivAt {a b T t : ℝ} (hab : a < b)
    (u : ClassicalSolution a b T (fun _ _ => 0)) (ht : t ∈ Ioo 0 T)
    (hboundary : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      u.value s b * u.dx r b = u.value s a * u.dx r a) :
    HasDerivAt (fun s => ∫ x in a..b, u.value s x * u.value (T - s) x) 0 t := by
  have hc : ContinuousOn (Function.uncurry u.value) (Icc 0 T ×ˢ Icc a b) :=
    u.cont
  have hrc := continuousOn_time_reflection hc
  have hrt := continuousOn_time_reflection u.dt_cont
  have hF : ContinuousOn
      (Function.uncurry fun s x => u.value s x * u.value (T - s) x)
      (Icc 0 T ×ˢ Icc a b) := by
    convert hc.mul hrc using 1
    ext p
    simp [Function.uncurry_def]
  have hG : ContinuousOn
      (Function.uncurry fun s x =>
        u.dt s x * u.value (T - s) x - u.value s x * u.dt (T - s) x)
      (Icc 0 T ×ˢ Icc a b) := by
    convert (u.dt_cont.mul hrc).sub (hc.mul hrt) using 1
    ext p
    simp [Function.uncurry_def]
  have hd := hasDerivAt_intervalIntegral hab.le hF hG (fun s hs x hx => by
    have hrs : T - s ∈ Ioo 0 T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hr := (u.has_dt (T - s) hrs x hx).comp s ((hasDerivAt_id s).const_sub T)
    convert (u.has_dt s hs x hx).mul hr using 1
    · ext r
      rfl
    · simp only [Function.comp_apply]
      ring) ht
  have ht' : T - t ∈ Ioo 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have htcc := Ioo_subset_Icc_self ht
  have htrcc := Ioo_subset_Icc_self ht'
  have hct := continuousOn_slice hc htcc
  have hctr := continuousOn_slice hc htrcc
  have hdtt := continuousOn_slice u.dt_cont htcc
  have hdttr := continuousOn_slice u.dt_cont htrcc
  have he : (∫ x in a..b,
      u.dt t x * u.value (T - t) x - u.value t x * u.dt (T - t) x) = 0 := by
    rw [intervalIntegral.integral_sub
      (f := fun x => u.dt t x * u.value (T - t) x)
      (g := fun x => u.value t x * u.dt (T - t) x)
      (by convert (hdtt.mul hctr).intervalIntegrable_of_Icc (μ := volume) hab.le using 1)
      (by convert (hct.mul hdttr).intervalIntegrable_of_Icc (μ := volume) hab.le using 1)]
    have hleft : (∫ x in a..b, u.dt t x * u.value (T - t) x) =
        ∫ x in a..b, u.value (T - t) x * u.dxx t x := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp
      rw [u.heat_eq hab ht (by simpa [uIcc_of_le hab.le] using hx), mul_comm]
    have hright : (∫ x in a..b, u.value t x * u.dt (T - t) x) =
        ∫ x in a..b, u.value t x * u.dxx (T - t) x := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp
      rw [u.heat_eq hab ht' (by simpa [uIcc_of_le hab.le] using hx)]
    rw [hleft, hright,
      u.integral_mul_dxx hab htrcc htcc (hboundary _ htrcc _ htcc),
      u.integral_mul_dxx hab htcc htrcc (hboundary _ htcc _ htrcc)]
    simp only [mul_comm (u.dx (T - t) _), sub_self]
  exact hd.congr_deriv he

/-- Terminal vanishing implies vanishing at the midpoint by conservation of the reflected
pairing. This is the backwards energy step and does not assume logarithmic convexity. -/
theorem ClassicalSolution.zero_at_half {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    (u : ClassicalSolution a b T (fun _ _ => 0))
    (hboundary : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      u.value s b * u.dx r b = u.value s a * u.dx r a)
    (hterminal : ∀ x ∈ Icc a b, u.value T x = 0) :
    ∀ x ∈ Icc a b, u.value (T / 2) x = 0 := by
  have hc : ContinuousOn (Function.uncurry u.value) (Icc 0 T ×ˢ Icc a b) :=
    u.cont
  have hF : ContinuousOn
      (Function.uncurry fun s x => u.value s x * u.value (T - s) x)
      (Icc 0 T ×ˢ Icc a b) := by
    convert hc.mul (continuousOn_time_reflection hc) using 1
    ext p
    simp [Function.uncurry_def]
  have hhalf : T / 2 ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hhalf.1
    ((continuousOn_intervalIntegral hab.le hF).mono (Icc_subset_Icc_right hhalf.2))
    (fun t ht => u.pairing_hasDerivAt hab ⟨ht.1, ht.2.trans_le hhalf.2⟩ hboundary)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 (T / 2))
  have hz : (∫ x in a..b, u.value 0 x * u.value (T - 0) x) = 0 := by
    calc
      _ = ∫ _ in a..b, (0 : ℝ) := intervalIntegral.integral_congr fun x hx => by
        rw [sub_zero, hterminal x (by simpa [uIcc_of_le hab.le] using hx), mul_zero]
      _ = 0 := by simp
  have hmid : T - T / 2 = T / 2 := by ring
  apply eq_zero_of_integral_sq_eq_zero hab (continuousOn_slice hc hhalf)
  simp only [sub_zero] at hz
  simp only [sub_zero, hmid] at hFTC
  rw [hz, sub_zero] at hFTC
  simpa [pow_two] using hFTC.symm

/-- Backwards vanishing under a cancelling bilinear boundary term, suitable for both
homogeneous Dirichlet and periodic solutions. -/
theorem ClassicalSolution.zero_of_terminal {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    (u : ClassicalSolution a b T (fun _ _ => 0))
    (hboundary : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T,
      u.value s b * u.dx r b = u.value s a * u.dx r a)
    (hterminal : ∀ x ∈ Icc a b, u.value T x = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, u.value t x = 0 := by
  have hhalves : ∀ n : ℕ, ∀ x ∈ Icc a b, u.value (T * (1 / 2 : ℝ) ^ n) x = 0 := by
    intro n
    induction n with
    | zero => simpa using hterminal
    | succ n ih =>
      have hS : T * (1 / 2 : ℝ) ^ n ≤ T :=
        mul_le_of_le_one_right hT.le (pow_le_one₀ (by norm_num) (by norm_num))
      have hp : 0 < T * (1 / 2 : ℝ) ^ n := mul_pos hT (pow_pos (by norm_num) n)
      have hz := (u.restrictTime hS).zero_at_half hab hp
        (fun s hs r hr => hboundary s ⟨hs.1, hs.2.trans hS⟩ r ⟨hr.1, hr.2.trans hS⟩) ih
      have heq : T * (1 / 2 : ℝ) ^ (n + 1) = (T * (1 / 2 : ℝ) ^ n) / 2 := by
        rw [pow_succ]
        ring
      rw [heq]
      exact hz
  apply u.zero_of_initial hab hT (fun t ht => hboundary t ht t ht)
  intro x hx
  have hc : ContinuousOn (fun t => u.value t x) (Icc 0 T) :=
    u.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, hx⟩)
  have hr : Tendsto (fun n : ℕ => T * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T
  have hm (n : ℕ) : T * (1 / 2 : ℝ) ^ n ∈ Icc 0 T :=
    ⟨mul_nonneg hT.le (pow_nonneg (by norm_num) n),
      mul_le_of_le_one_right hT.le (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hl := (hc 0 ⟨le_rfl, hT.le⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hm⟩)
  have hzlim : Tendsto (fun n : ℕ => u.value (T * (1 / 2 : ℝ) ^ n) x) atTop (𝓝 0) := by
    simp only [hhalves _ x hx]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hl hzlim

/-- Evans, §2.3.4, Theorem 11 (printed p. 64; proof continues on p. 65), in the narrower
setting of a bounded one-dimensional interval, for solutions in the class `C²₁` up to its
boundary, which is larger than the source's `C²`.
Equal terminal and lateral Dirichlet values determine all earlier values. The proof uses
conservation of a reflected-time pairing and halving in place of the source's logarithmic
convexity argument. The solution class, data and conclusion express the same interval
uniqueness assertion; continuity includes the initial and terminal faces. -/
theorem backwards_uniqueness {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    (u v : ClassicalSolution a b T (fun _ _ => 0))
    (hterminal : ∀ x ∈ Icc a b, u.value T x = v.value T x)
    (hboundary : ∀ t ∈ Icc 0 T,
      u.value t a = v.value t a ∧ u.value t b = v.value t b) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, u.value t x = v.value t x := by
  have hz := (u.sub v).zero_of_terminal hab hT (fun s hs r _ => by
    simp [ClassicalSolution.sub, (hboundary s hs).1, (hboundary s hs).2])
    (fun x hx => sub_eq_zero.mpr (hterminal x hx))
  exact fun t ht x hx => sub_eq_zero.mp (hz t ht x hx)

end PDEBase.Parabolic.EnergyUniqueness
