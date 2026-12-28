/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJGlobalBasic

/-!
# Gluing two classical solutions of the viscous Hamilton–Jacobi equation in time

Fourth file of the packet `TRAN-VISCOUS-HJ-GLOBAL-EXISTENCE` (plan in `ViscousHJGlobalSecond.lean`).

If `u` is a classical solution on `ℝⁿ × [0, a]` and `w` one on `ℝⁿ × [0, b]` with
`w(·, 0) = u(·, a)`, the function equal to `u` for `t ≤ a` and to `w(·, t - a)` for `t > a` is a
classical solution on `ℝⁿ × [0, a + b]` (`IsClosedHJSolution.glue`).  The only point is `t = a`:
the left derivative of `u(x, ·)` at `a` is `ε Δu - λ u - H(x, Du)` there, because `u` is
classical on `[0, a]` and its jets are continuous up to `t = a`; the right derivative of `w(x, ·)`
at `0` is the same expression, by the derivative-limit theorem (`w(x, ·)` is `C¹` on `(0, b]`
only, but `w_t = ε Δw - λ w - H(x, Dw)` has a limit at `0`), and the two values agree because
`w(·, 0) = u(·, a)`.

## Main declarations

* `eqRhs`: the right-hand side `ε Δv - λ v - H(x, Dv)` of the equation, `v_t = eqRhs v`.
* `IsClosedHJSolution.hasDerivWithinAt`: `v_t = eqRhs v` on `ℝⁿ × (0, T]` (one-sided at `T`).
* `timeGlue`, `IsClosedHJSolution.glue`.
* `IsClosedHJSolution.toSolutionL`: a closed solution is a solution in the sense of stage 2.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

section Rhs

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- The right-hand side `ε Δv - λ v - H(x, Dv)` of `v_t + λ v + H(x, Dv) = ε Δv`. -/
def eqRhs (ε lam : ℝ) (H : Eucl n → Eucl n → ℝ) (v : Eucl n × ℝ → ℝ) (p : Eucl n × ℝ) : ℝ :=
  ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => v (y, p.2))) p.1
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) -
    lam * v p - H p.1 (gradient (fun y => v (y, p.2)) p.1)

theorem eqRhs_continuousOn (hHc : Continuous (hamF H)) {T A0 A1 A2 : ℝ} {u : Eucl n × ℝ → ℝ}
    (hu : IsClosedHJSolution ε lam H T u A0 A1 A2) :
    ContinuousOn (eqRhs ε lam H u) (univ ×ˢ Icc 0 T) := by
  have h2 : ∀ i j : Fin n, ContinuousOn (fun p : Eucl n × ℝ =>
      dx2 u p.1 p.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (univ ×ˢ Icc 0 T) :=
    fun i j => (hu.dx2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hH : ContinuousOn (fun p : Eucl n × ℝ => H p.1 (gradient (fun y => u (y, p.2)) p.1))
      (univ ×ˢ Icc 0 T) :=
    hHc.comp_continuousOn (continuousOn_fst.prodMk
      ((rieszSymm n).continuous.comp_continuousOn hu.dx1_cont))
  have hΔ : ContinuousOn (fun p : Eucl n × ℝ => ∑ i : Fin n,
      dx2 u p.1 p.2 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) (univ ×ˢ Icc 0 T) :=
    continuousOn_finset_sum _ fun i _ => h2 i i
  have hu' : ContinuousOn (fun p : Eucl n × ℝ => u p) (univ ×ˢ Icc 0 T) := hu.heat.cont
  exact (((continuousOn_const (c := ε)).mul hΔ).sub ((continuousOn_const (c := lam)).mul hu')).sub
    hH

/-- `v_t = ε Δv - λ v - H(x, Dv)` on `ℝⁿ × (0, T]`, with the one-sided derivative at `T`. -/
theorem IsClosedHJSolution.hasDerivWithinAt (hHc : Continuous (hamF H)) {T A0 A1 A2 : ℝ}
    (hT : 0 < T) {u : Eucl n × ℝ → ℝ} (hu : IsClosedHJSolution ε lam H T u A0 A1 A2)
    (x : Eucl n) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => u (x, s)) (eqRhs ε lam H u (x, t)) (Ioc 0 T) t := by
  have hIoc : (univ : Set (Eucl n)) ×ˢ Ioc 0 T ⊆ univ ×ˢ Icc 0 T :=
    prod_mono subset_rfl Ioc_subset_Icc_self
  have heq := viscous_eqL_on_Ioc hT hu.heat hHc (hu.dx1_cont.mono hIoc)
    (hu.heat.cont.mono hIoc) hu.eq (x, t) ⟨trivial, ht⟩
  have hd : DifferentiableWithinAt ℝ (fun s => u (x, s)) (Ioc 0 T) t :=
    ((hu.heat.t_smooth x).differentiableOn (by norm_num)) t ht
  have h1 := hd.hasDerivWithinAt
  have e1 : derivWithin (fun s => u (x, s)) (Ioc 0 T) t = eqRhs ε lam H u (x, t) := by
    simp only [eqRhs] at *
    linarith
  rwa [e1] at h1

end Rhs

section Glue

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

/-- `u` for `t ≤ a`, and `w(·, t - a)` for `t > a`. -/
def timeGlue (a : ℝ) (u w : Eucl n × ℝ → ℝ) : Eucl n × ℝ → ℝ :=
  fun p => if p.2 ≤ a then u p else w (p.1, p.2 - a)

theorem glue_slice_le {a t : ℝ} (u w : Eucl n × ℝ → ℝ) (ht : t ≤ a) :
    (fun y => timeGlue a u w (y, t)) = fun y => u (y, t) := by
  funext y; simp [timeGlue, ht]

theorem glue_slice_gt {a t : ℝ} (u w : Eucl n × ℝ → ℝ) (ht : a < t) :
    (fun y => timeGlue a u w (y, t)) = fun y => w (y, t - a) := by
  funext y; simp [timeGlue, not_le.mpr ht]

theorem dx1_glue (a : ℝ) (u w : Eucl n × ℝ → ℝ) (x : Eucl n) (t : ℝ) :
    dx1 (timeGlue a u w) x t = if t ≤ a then dx1 u x t else dx1 w x (t - a) := by
  by_cases h : t ≤ a
  · rw [if_pos h]; unfold dx1; rw [glue_slice_le u w h]
  · rw [if_neg h]; unfold dx1; rw [glue_slice_gt u w (not_le.mp h)]

theorem dx2_glue (a : ℝ) (u w : Eucl n × ℝ → ℝ) (x : Eucl n) (t : ℝ) :
    dx2 (timeGlue a u w) x t = if t ≤ a then dx2 u x t else dx2 w x (t - a) := by
  by_cases h : t ≤ a
  · rw [if_pos h]; unfold dx2; rw [glue_slice_le u w h]
  · rw [if_neg h]; unfold dx2; rw [glue_slice_gt u w (not_le.mp h)]

theorem eqRhs_glue (a : ℝ) (u w : Eucl n × ℝ → ℝ) (p : Eucl n × ℝ) :
    eqRhs ε lam H (timeGlue a u w) p =
      if p.2 ≤ a then eqRhs ε lam H u p else eqRhs ε lam H w (p.1, p.2 - a) := by
  by_cases h : p.2 ≤ a
  · rw [if_pos h]; unfold eqRhs
    rw [glue_slice_le u w h]
    simp [timeGlue, h]
  · rw [if_neg h]; unfold eqRhs
    rw [glue_slice_gt u w (not_le.mp h)]
    simp [timeGlue, h]

theorem continuousOn_glue {α : Type*} [TopologicalSpace α] {Fu Fw : Eucl n × ℝ → α} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hFu : ContinuousOn Fu (univ ×ˢ Icc 0 a))
    (hFw : ContinuousOn Fw (univ ×ˢ Icc 0 b)) (hj : ∀ x, Fu (x, a) = Fw (x, 0)) :
    ContinuousOn (fun p : Eucl n × ℝ => if p.2 ≤ a then Fu p else Fw (p.1, p.2 - a))
      (univ ×ˢ Icc 0 (a + b)) := by
  have hunion : (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) (a + b) =
      (univ ×ˢ Icc 0 a) ∪ (univ ×ˢ Icc a (a + b)) := by
    ext ⟨x, t⟩
    simp only [mem_prod, mem_univ, true_and, mem_union, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : t ≤ a
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨(not_le.mp h).le, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, h2⟩
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod isClosed_Icc)
    (isClosed_univ.prod isClosed_Icc)
  · exact hFu.congr (fun p hp => if_pos hp.2.2)
  · have hmaps : MapsTo (fun p : Eucl n × ℝ => (p.1, p.2 - a)) (univ ×ˢ Icc a (a + b))
        (univ ×ˢ Icc 0 b) := fun p hp => ⟨trivial, by
      constructor <;> linarith [hp.2.1, hp.2.2]⟩
    have hc : ContinuousOn (fun p : Eucl n × ℝ => Fw (p.1, p.2 - a)) (univ ×ˢ Icc a (a + b)) :=
      hFw.comp (continuousOn_fst.prodMk (continuousOn_snd.sub continuousOn_const)) hmaps
    refine hc.congr (fun p hp => ?_)
    obtain ⟨x, t⟩ := p
    have ht1 : a ≤ t := hp.2.1
    by_cases h : t ≤ a
    · have hta : t = a := le_antisymm h ht1
      show (if t ≤ a then Fu (x, t) else Fw (x, t - a)) = Fw (x, t - a)
      rw [if_pos h, hta, sub_self]
      exact hj x
    · show (if t ≤ a then Fu (x, t) else Fw (x, t - a)) = Fw (x, t - a)
      rw [if_neg h]

/-- A closed solution is `C¹` in time at the right endpoint `t = 0`: the derivative of `v(x, ·)`
from the right at `0` is `eqRhs v (x, 0)`, by the derivative-limit theorem. -/
theorem IsClosedHJSolution.hasDerivWithinAt_zero (hHc : Continuous (hamF H)) {T A0 A1 A2 : ℝ}
    (hT : 0 < T) {w : Eucl n × ℝ → ℝ} (hw : IsClosedHJSolution ε lam H T w A0 A1 A2)
    (x : Eucl n) : HasDerivWithinAt (fun s => w (x, s)) (eqRhs ε lam H w (x, 0)) (Ici 0) 0 := by
  have hIoo : Ioo (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hT
  have hIoc : Ioc (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hT
  have hcont : ContinuousWithinAt (fun s => w (x, s)) (Ioc 0 T) 0 := by
    have h1 : ContinuousOn (fun s => w (x, s)) (Icc 0 T) :=
      hw.heat.cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs => ⟨trivial, hs⟩)
    exact (h1 0 ⟨le_rfl, hT.le⟩).mono Ioc_subset_Icc_self
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioc 0 T)
    ((hw.heat.t_smooth x).differentiableOn (by norm_num)) hcont hIoc ?_
  have hE : ContinuousWithinAt (fun s => eqRhs ε lam H w (x, s)) (Icc 0 T) 0 :=
    ((eqRhs_continuousOn hHc hw).comp (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨trivial, hs⟩)) 0 ⟨le_rfl, hT.le⟩
  have hlim : Tendsto (fun s => eqRhs ε lam H w (x, s)) (𝓝[>] 0) (𝓝 (eqRhs ε lam H w (x, 0))) :=
    hE.tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset hIoo Ioo_subset_Icc_self))
  refine hlim.congr' ?_
  filter_upwards [hIoo] with s hs
  have h := (hw.hasDerivWithinAt hHc hT x ⟨hs.1, hs.2.le⟩).hasDerivAt (Ioc_mem_nhds hs.1 hs.2)
  exact h.deriv.symm

/-- **Gluing.**  If `u` is a classical solution on `ℝⁿ × [0, a]` and `w` one on `ℝⁿ × [0, b]`
with `w(·, 0) = u(·, a)`, then `u` for `t ≤ a` followed by `w(·, t - a)` is a classical solution
on `ℝⁿ × [0, a + b]`.  Role in the chain: the restarts of the continuation (item 3) are glued
with it. -/
theorem IsClosedHJSolution.glue (hHc : Continuous (hamF H)) {a b A0 A1 A2 B0 B1 B2 : ℝ}
    (ha : 0 < a) (hb : 0 < b) {u w : Eucl n × ℝ → ℝ}
    (hu : IsClosedHJSolution ε lam H a u A0 A1 A2) (hw : IsClosedHJSolution ε lam H b w B0 B1 B2)
    (hj : ∀ x, w (x, 0) = u (x, a)) :
    IsClosedHJSolution ε lam H (a + b) (timeGlue a u w) (max A0 B0) (max A1 B1) (max A2 B2) := by
  have hab : 0 < a + b := by linarith
  have hs : ∀ x : Eucl n, (fun y => w (y, 0)) = fun y => u (y, a) := fun x => funext hj
  have hj1 : ∀ x, dx1 u x a = dx1 w x 0 := fun x => by
    unfold dx1; rw [hs x]
  have hj2 : ∀ x, dx2 u x a = dx2 w x 0 := fun x => by
    unfold dx2; rw [hs x]
  have hjE : ∀ x, eqRhs ε lam H u (x, a) = eqRhs ε lam H w (x, 0) := by
    intro x
    show ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, a))) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) - lam * u (x, a) - H x (gradient (fun y => u (y, a)) x) =
      ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => w (y, 0))) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) - lam * w (x, 0) - H x (gradient (fun y => w (y, 0)) x)
    rw [hs x, hj x]
  have hIoc : (univ : Set (Eucl n)) ×ˢ Ioc 0 (a + b) ⊆ univ ×ˢ Icc 0 (a + b) :=
    prod_mono subset_rfl Ioc_subset_Icc_self
  have hE : ContinuousOn (eqRhs ε lam H (timeGlue a u w)) (univ ×ˢ Icc 0 (a + b)) :=
    (continuousOn_glue ha.le hb.le (eqRhs_continuousOn hHc hu) (eqRhs_continuousOn hHc hw)
      hjE).congr (fun p _ => eqRhs_glue (ε := ε) (lam := lam) (H := H) a u w p)
  have hd1 : ContinuousOn (fun p : Eucl n × ℝ => dx1 (timeGlue a u w) p.1 p.2)
      (univ ×ˢ Icc 0 (a + b)) :=
    (continuousOn_glue (Fu := fun p : Eucl n × ℝ => dx1 u p.1 p.2)
      (Fw := fun p : Eucl n × ℝ => dx1 w p.1 p.2) ha.le hb.le hu.dx1_cont hw.dx1_cont
      hj1).congr (fun p _ => dx1_glue a u w p.1 p.2)
  have hd2 : ContinuousOn (fun p : Eucl n × ℝ => dx2 (timeGlue a u w) p.1 p.2)
      (univ ×ˢ Icc 0 (a + b)) :=
    (continuousOn_glue (Fu := fun p : Eucl n × ℝ => dx2 u p.1 p.2)
      (Fw := fun p : Eucl n × ℝ => dx2 w p.1 p.2) ha.le hb.le hu.dx2_cont hw.dx2_cont
      hj2).congr (fun p _ => dx2_glue a u w p.1 p.2)
  have hcont : ContinuousOn (timeGlue a u w) (univ ×ˢ Icc 0 (a + b)) :=
    continuousOn_glue ha.le hb.le hu.heat.cont hw.heat.cont (fun x => (hj x).symm)
  -- the time derivative
  have hderiv : ∀ x : Eucl n, ∀ t ∈ Ioc (0 : ℝ) (a + b),
      HasDerivWithinAt (fun s => timeGlue a u w (x, s)) (eqRhs ε lam H (timeGlue a u w) (x, t))
        (Ioc 0 (a + b)) t := by
    intro x t ht
    rcases lt_trichotomy t a with hlt | heq | hgt
    · have h1 := hu.hasDerivWithinAt hHc ha x (t := t) ⟨ht.1, hlt.le⟩
      have h2 : HasDerivAt (fun s => u (x, s)) (eqRhs ε lam H u (x, t)) t :=
        h1.hasDerivAt (Ioc_mem_nhds ht.1 hlt)
      have h3 : HasDerivAt (fun s => timeGlue a u w (x, s)) (eqRhs ε lam H u (x, t)) t := by
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp [timeGlue, (Set.mem_Iio.mp hs).le]
      have e : eqRhs ε lam H (timeGlue a u w) (x, t) = eqRhs ε lam H u (x, t) := by
        rw [eqRhs_glue]; simp [hlt.le]
      rw [e]; exact h3.hasDerivWithinAt
    · rw [heq]
      have hL := hu.hasDerivWithinAt hHc ha x (t := a) ⟨ha, le_rfl⟩
      have hL' : HasDerivWithinAt (fun s => timeGlue a u w (x, s)) (eqRhs ε lam H u (x, a))
          (Iic a) a := by
        refine HasDerivWithinAt.mono_of_mem_nhdsWithin ?_ (Ioc_mem_nhdsLE ha)
        refine hL.congr (fun s hs => ?_) ?_
        · simp [timeGlue, hs.2]
        · simp [timeGlue]
      have hR0 := hw.hasDerivWithinAt_zero hHc hb x
      have hR1 : HasDerivWithinAt (fun s => w (x, s - a)) (eqRhs ε lam H w (x, 0)) (Ici a) a := by
        have hk : HasDerivWithinAt (fun s : ℝ => s - a) 1 (Ici a) a :=
          ((hasDerivAt_id a).sub_const a).hasDerivWithinAt
        have h0' : HasDerivWithinAt (fun s => w (x, s)) (eqRhs ε lam H w (x, 0)) (Ici 0)
            (a - a) := by
          rw [sub_self]; exact hR0
        have := (HasDerivWithinAt.comp a h0' hk (fun s (hs : a ≤ s) => show 0 ≤ s - a from
          sub_nonneg.2 hs) :
          HasDerivWithinAt ((fun s => w (x, s)) ∘ (fun s : ℝ => s - a))
            (eqRhs ε lam H w (x, 0) * 1) (Ici a) a)
        rw [mul_one] at this
        exact this
      have hR2 : HasDerivWithinAt (fun s => timeGlue a u w (x, s)) (eqRhs ε lam H u (x, a))
          (Ici a) a := by
        rw [hjE x]
        refine hR1.congr (fun s hs => ?_) ?_
        · by_cases h : s ≤ a
          · have hsa : s = a := le_antisymm h hs
            subst hsa
            simp [timeGlue, hj x]
          · simp [timeGlue, h]
        · simp [timeGlue, hj x]
      have hAt : HasDerivAt (fun s => timeGlue a u w (x, s)) (eqRhs ε lam H u (x, a)) a := by
        have := hL'.union hR2
        rw [Iic_union_Ici] at this
        exact hasDerivWithinAt_univ.mp this
      have e : eqRhs ε lam H (timeGlue a u w) (x, a) = eqRhs ε lam H u (x, a) := by
        rw [eqRhs_glue]; simp
      rw [e]; exact hAt.hasDerivWithinAt
    · have h1 := hw.hasDerivWithinAt hHc hb x (t := t - a)
        ⟨sub_pos.2 hgt, by linarith [ht.2]⟩
      have hk : HasDerivWithinAt (fun s : ℝ => s - a) 1 (Ioc a (a + b)) t :=
        ((hasDerivAt_id t).sub_const a).hasDerivWithinAt
      have hmaps : MapsTo (fun s : ℝ => s - a) (Ioc a (a + b)) (Ioc 0 b) := fun s hs =>
        ⟨sub_pos.2 hs.1, by linarith [hs.2]⟩
      have h2 := HasDerivWithinAt.comp t h1 hk hmaps
      rw [mul_one] at h2
      have h3 : HasDerivWithinAt (fun s => timeGlue a u w (x, s)) (eqRhs ε lam H w (x, t - a))
          (Ioc a (a + b)) t := by
        refine h2.congr (fun s hs => ?_) ?_
        · simp [timeGlue, not_le.mpr hs.1]
        · simp [timeGlue, not_le.mpr hgt]
      have hnhds : Ioc a (a + b) ∈ 𝓝[Ioc 0 (a + b)] t :=
        mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, hgt, fun s hs => ⟨hs.1, hs.2.2⟩⟩
      have e : eqRhs ε lam H (timeGlue a u w) (x, t) = eqRhs ε lam H w (x, t - a) := by
        rw [eqRhs_glue, if_neg (not_le.2 hgt)]
      rw [e]; exact h3.mono_of_mem_nhdsWithin hnhds
  refine
    { heat :=
        { x_smooth := fun t ht => ?_
          t_smooth := fun x => ?_
          dx_cont := fun i => (hd1.mono hIoc).clm_apply continuousOn_const
          dxx_cont := fun i j =>
            ((hd2.mono hIoc).clm_apply continuousOn_const).clm_apply continuousOn_const
          dt_cont := ?_
          cont := hcont }
      smooth := fun t ht => ?_
      eq := fun p hp => ?_
      dx1_cont := hd1
      dx2_cont := hd2
      bound0 := fun x t ht => ?_
      bound1 := fun x t ht => ?_
      bound2 := fun x t ht => ?_ }
  · by_cases h : t ≤ a
    · show ContDiff ℝ 2 (fun y => timeGlue a u w (y, t))
      rw [glue_slice_le u w h]; exact hu.heat.x_smooth t ⟨ht.1, h⟩
    · show ContDiff ℝ 2 (fun y => timeGlue a u w (y, t))
      rw [glue_slice_gt u w (not_le.mp h)]
      exact hw.heat.x_smooth (t - a) ⟨sub_pos.2 (not_le.mp h), by linarith [ht.2]⟩
  · rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 (a + b))]
    refine ⟨fun t ht => (hderiv x t ht).differentiableWithinAt, ?_⟩
    have hE' : ContinuousOn (fun t => eqRhs ε lam H (timeGlue a u w) (x, t)) (Ioc 0 (a + b)) :=
      hE.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨trivial, Ioc_subset_Icc_self ht⟩)
    exact hE'.congr (fun t ht => (hderiv x t ht).derivWithin (uniqueDiffOn_Ioc 0 (a + b) t ht))
  · refine (hE.mono hIoc).congr (fun p hp => ?_)
    exact (hderiv p.1 p.2 hp.2).derivWithin (uniqueDiffOn_Ioc 0 (a + b) p.2 hp.2)
  · by_cases h : t ≤ a
    · show ContDiff ℝ 2 (fun y => timeGlue a u w (y, t))
      rw [glue_slice_le u w h]; exact hu.smooth t ⟨ht.1, h⟩
    · show ContDiff ℝ 2 (fun y => timeGlue a u w (y, t))
      rw [glue_slice_gt u w (not_le.mp h)]
      exact hw.smooth (t - a) ⟨(sub_pos.2 (not_le.mp h)).le, by linarith [ht.2]⟩
  · have h1 := hderiv p.1 p.2 ⟨hp.2.1, hp.2.2.le⟩
    have h2 := h1.hasDerivAt (Ioc_mem_nhds hp.2.1 hp.2.2)
    have h3 : deriv (fun s => timeGlue a u w (p.1, s)) p.2 =
        eqRhs ε lam H (timeGlue a u w) p := h2.deriv
    rw [h3]
    unfold eqRhs
    ring
  · by_cases h : t ≤ a
    · show ‖timeGlue a u w (x, t)‖ ≤ max A0 B0
      simp only [timeGlue, if_pos h]
      exact (hu.bound0 x t ⟨ht.1, h⟩).trans (le_max_left _ _)
    · show ‖timeGlue a u w (x, t)‖ ≤ max A0 B0
      simp only [timeGlue, if_neg h]
      exact (hw.bound0 x (t - a) ⟨(sub_pos.2 (not_le.mp h)).le, by linarith [ht.2]⟩).trans
        (le_max_right _ _)
  · rw [dx1_glue]
    by_cases h : t ≤ a
    · rw [if_pos h]; exact (hu.bound1 x t ⟨ht.1, h⟩).trans (le_max_left _ _)
    · rw [if_neg h]
      exact (hw.bound1 x (t - a) ⟨(sub_pos.2 (not_le.mp h)).le, by linarith [ht.2]⟩).trans
        (le_max_right _ _)
  · rw [dx2_glue]
    by_cases h : t ≤ a
    · rw [if_pos h]; exact (hu.bound2 x t ⟨ht.1, h⟩).trans (le_max_left _ _)
    · rw [if_neg h]
      exact (hw.bound2 x (t - a) ⟨(sub_pos.2 (not_le.mp h)).le, by linarith [ht.2]⟩).trans
        (le_max_right _ _)

/-- A closed solution is a solution in the sense of stage 2 (`IsViscousHJSolutionL`). -/
theorem IsClosedHJSolution.toSolutionL (hHc : Continuous (hamF H)) {T A0 A1 A2 : ℝ} (hT : 0 < T)
    {u : Eucl n × ℝ → ℝ} (hu : IsClosedHJSolution ε lam H T u A0 A1 A2) :
    IsViscousHJSolutionL ε lam H T u where
  x_smooth t ht := hu.smooth t ⟨ht.1.le, ht.2⟩
  t_smooth := hu.heat.t_smooth
  cont := hu.heat.cont
  bdd := ⟨A0, fun p hp => by
    have := hu.bound0 p.1 p.2 hp.2
    rwa [Real.norm_eq_abs] at this⟩
  grad_bdd := ⟨A1, fun p hp => by
    have := hu.bound1 p.1 p.2 ⟨hp.2.1.le, hp.2.2⟩
    have e : ‖gradient (fun y => u (y, p.2)) p.1‖ = ‖dx1 u p.1 p.2‖ := norm_rieszSymm _
    rwa [e]⟩
  eq := by
    have hIoc : (univ : Set (Eucl n)) ×ˢ Ioc 0 T ⊆ univ ×ˢ Icc 0 T :=
      prod_mono subset_rfl Ioc_subset_Icc_self
    exact viscous_eqL_on_Ioc hT hu.heat hHc (hu.dx1_cont.mono hIoc) (hu.heat.cont.mono hIoc)
      hu.eq

end Glue

end PDEBase.Parabolic

end
