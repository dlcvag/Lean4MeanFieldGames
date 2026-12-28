/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.OptimalRateScalar

/-!
# The two roots of `h(y, q) = c` for a one-dimensional Tonelli Hamiltonian

Helper file for `PDEBase.HamiltonJacobi.OptimalRate` (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter-convextorus.tex`, lines 1239–1306). For `h` with `Tonelli1 h θ`, the
function `q ↦ h y q` is strictly convex with a unique minimum point `minPt h y` and minimum value
`minVal h y`. For `c ≥ minVal h y` the equation `h y q = c` has the two roots
`rootMinus h y c ≤ minPt h y ≤ rootPlus h y c`.

## Main declarations

* `PDEBase.HamiltonJacobi.minPt`, `minVal`, `c0`: the minimum point, value, and `sup_y minVal`.
* `PDEBase.HamiltonJacobi.rootPlus`, `rootMinus`: the roots, with `rootPlus_spec`, `eq_rootPlus`,
  `Tonelli1.continuousOn_rootPlus`, `Tonelli1.hasDerivAt_rootPlus`.
* `Tonelli1.deriv_rootPlus_sq_le`, `Tonelli1.le_deriv_rootPlus_sq`: bounds of `∂_q h` at the root.
  -/

set_option autoImplicit false

open Set Filter Topology

namespace PDEBase.HamiltonJacobi

noncomputable section

open scoped Classical in
/-- The minimum point of `q ↦ h y q`: a zero of `deriv (h y)`, unique for `Tonelli1 h θ`. -/
def minPt (h : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  if hx : ∃ a, deriv (h y) a = 0 then Classical.choose hx else 0

/-- The minimum value of `q ↦ h y q`. -/
def minVal (h : ℝ → ℝ → ℝ) (y : ℝ) : ℝ := h y (minPt h y)

/-- The largest minimum value `sup_y minVal h y`. -/
def c0 (h : ℝ → ℝ → ℝ) : ℝ := ⨆ y, minVal h y

open scoped Classical in
/-- The right root of `h y q = c`: the unique `q ≥ minPt h y` with `h y q = c`, else `0`. -/
def rootPlus (h : ℝ → ℝ → ℝ) (y c : ℝ) : ℝ :=
  if hx : ∃ q, minPt h y ≤ q ∧ h y q = c then Classical.choose hx else 0

/-- The left root of `h y q = c`: the unique `q ≤ minPt h y` with `h y q = c`. -/
def rootMinus (h : ℝ → ℝ → ℝ) (y c : ℝ) : ℝ := -rootPlus (fun y q => h y (-q)) y c

namespace Tonelli1

variable {h : ℝ → ℝ → ℝ} {θ : ℝ} (hh : Tonelli1 h θ)
include hh

lemma contDiff_right (y : ℝ) : ContDiff ℝ 2 (h y) := by
  have : h y = Function.uncurry h ∘ fun q => (y, q) := rfl
  rw [this]; exact hh.contDiff.comp (contDiff_const.prodMk contDiff_id)

lemma contDiff_D : ContDiff ℝ 1 (fun z : ℝ × ℝ => fderiv ℝ (Function.uncurry h) z (0, 1)) :=
  (hh.contDiff.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma deriv_eq (y q : ℝ) :
    deriv (h y) q = fderiv ℝ (Function.uncurry h) (y, q) (0, 1) := by
  have hf : HasFDerivAt (Function.uncurry h) (fderiv ℝ (Function.uncurry h) (y, q)) (y, q) :=
    ((hh.contDiff.differentiable (by norm_num)) (y, q)).hasFDerivAt
  have hc : HasDerivAt (fun q : ℝ => (y, q)) ((0 : ℝ), (1 : ℝ)) q :=
    (hasDerivAt_const q y).prodMk (hasDerivAt_id q)
  exact (hf.comp_hasDerivAt q hc).deriv

lemma continuous_D : Continuous (fun z : ℝ × ℝ => deriv (h z.1) z.2) := by
  have : (fun z : ℝ × ℝ => deriv (h z.1) z.2) =
      fun z => fderiv ℝ (Function.uncurry h) z (0, 1) := by
    funext z; exact hh.deriv_eq z.1 z.2
  rw [this]; exact hh.contDiff_D.continuous

lemma hasDerivAt_right (y q : ℝ) : HasDerivAt (h y) (deriv (h y) q) q :=
  (((hh.contDiff_right y).differentiable (by norm_num)) q).hasDerivAt

lemma differentiable_deriv (y : ℝ) : Differentiable ℝ (deriv (h y)) := by
  have : deriv (h y) = fun q => fderiv ℝ (Function.uncurry h) (y, q) (0, 1) := by
    funext q; exact hh.deriv_eq y q
  rw [this]
  have h1 : Differentiable ℝ (fun z : ℝ × ℝ => fderiv ℝ (Function.uncurry h) z (0, 1)) :=
    hh.contDiff_D.differentiable one_ne_zero
  exact h1.comp ((differentiable_const y).prodMk differentiable_id)

lemma deriv_sub_ge (y : ℝ) {r q : ℝ} (hrq : r ≤ q) :
    θ * (q - r) ≤ deriv (h y) q - deriv (h y) r := by
  have := Convex.mul_sub_le_image_sub_of_le_deriv (convex_univ) (f := deriv (h y))
    (hh.differentiable_deriv y).continuous.continuousOn
    (hh.differentiable_deriv y).differentiableOn (C := θ)
    (fun x _ => by rw [interior_univ] at *; exact hh.hess_lower y x) r (mem_univ _) q
    (mem_univ _) hrq
  exact this

lemma deriv_sub_le (y : ℝ) {r q : ℝ} (hrq : r ≤ q) :
    deriv (h y) q - deriv (h y) r ≤ θ⁻¹ * (q - r) := by
  have := Convex.image_sub_le_mul_sub_of_deriv_le (convex_univ) (f := deriv (h y))
    (hh.differentiable_deriv y).continuous.continuousOn
    (hh.differentiable_deriv y).differentiableOn (C := θ⁻¹)
    (fun x _ => by rw [interior_univ] at *; exact hh.hess_upper y x) r (mem_univ _) q
    (mem_univ _) hrq
  exact this

omit hh in
lemma le_of_deriv_sign {Φ Φ' : ℝ → ℝ} {q : ℝ} (hΦ : ∀ x, HasDerivAt Φ (Φ' x) x)
    (hpos : ∀ x, q ≤ x → 0 ≤ Φ' x) (hneg : ∀ x, x ≤ q → Φ' x ≤ 0) (s : ℝ) : Φ q ≤ Φ s := by
  have hc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt
  rcases le_total q s with hs | hs
  · refine monotoneOn_of_deriv_nonneg (convex_Ici q) hc.continuousOn
      (fun x _ => (hΦ x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
      (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
    rw [(hΦ x).deriv]; exact hpos x (le_of_lt (by simpa using hx))
  · refine antitoneOn_of_deriv_nonpos (convex_Iic q) hc.continuousOn
      (fun x _ => (hΦ x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
      (mem_Iic.2 hs) (mem_Iic.2 le_rfl) hs
    rw [(hΦ x).deriv]; exact hneg x (le_of_lt (by simpa using hx))

/-- The lower Taylor inequality, from `h_qq ≥ θ`. -/
lemma taylor_lower (y q s : ℝ) :
    h y q + deriv (h y) q * (s - q) + θ * (s - q) ^ 2 / 2 ≤ h y s := by
  have key := le_of_deriv_sign (q := q)
    (Φ := fun s => h y s - h y q - deriv (h y) q * (s - q) - θ * (s - q) ^ 2 / 2)
    (Φ' := fun x => deriv (h y) x - deriv (h y) q - θ * (x - q))
    (fun x => by
      have h1 := ((hh.hasDerivAt_right y x).sub_const (h y q)).sub
        (((hasDerivAt_id x).sub_const q).const_mul (deriv (h y) q))
      have h2 := (((hasDerivAt_id x).sub_const q).pow 2).const_mul θ |>.div_const 2
      have := h1.sub h2
      refine this.congr_deriv ?_
      simp; ring)
    (fun x hx => by linarith [hh.deriv_sub_ge y hx])
    (fun x hx => by linarith [hh.deriv_sub_ge y hx]) s
  simp at key
  linarith

/-- The upper Taylor inequality, from `h_qq ≤ θ⁻¹`. -/
lemma taylor_upper (y q s : ℝ) :
    h y s ≤ h y q + deriv (h y) q * (s - q) + θ⁻¹ * (s - q) ^ 2 / 2 := by
  have key := le_of_deriv_sign (q := q)
    (Φ := fun s => h y q + deriv (h y) q * (s - q) + θ⁻¹ * (s - q) ^ 2 / 2 - h y s)
    (Φ' := fun x => deriv (h y) q + θ⁻¹ * (x - q) - deriv (h y) x)
    (fun x => by
      have h1 := (((hasDerivAt_id x).sub_const q).const_mul (deriv (h y) q)).const_add (h y q)
      have h2 := (((hasDerivAt_id x).sub_const q).pow 2).const_mul θ⁻¹ |>.div_const 2
      have := (h1.add h2).sub (hh.hasDerivAt_right y x)
      refine this.congr_deriv ?_
      simp; ring)
    (fun x hx => by linarith [hh.deriv_sub_le y hx])
    (fun x hx => by linarith [hh.deriv_sub_le y hx]) s
  simp at key
  linarith

lemma exists_zero_deriv (y : ℝ) : ∃ a, deriv (h y) a = 0 := by
  have hθ := hh.theta_pos
  set b := deriv (h y) 0 with hb
  set M := |b| / θ + 1 with hM
  have hM0 : 0 < M := by positivity
  have h1 := hh.deriv_sub_ge y (r := 0) (q := M) hM0.le
  have h2 := hh.deriv_sub_ge y (r := -M) (q := 0) (by linarith)
  have hθM : |b| < θ * M := by
    rw [hM, mul_add, mul_div_cancel₀ _ hθ.ne']; linarith
  have hab := abs_le.1 (le_refl |b|)
  have hlo : deriv (h y) (-M) ≤ 0 := by nlinarith [abs_nonneg b]
  have hhi : 0 ≤ deriv (h y) M := by nlinarith [abs_nonneg b]
  have := intermediate_value_Icc (by linarith : -M ≤ M)
    (hh.differentiable_deriv y).continuous.continuousOn ⟨hlo, hhi⟩
  obtain ⟨a, -, ha⟩ := this
  exact ⟨a, ha⟩

lemma deriv_zero_unique (y : ℝ) {a a' : ℝ} (ha : deriv (h y) a = 0) (ha' : deriv (h y) a' = 0) :
    a = a' := by
  have hθ := hh.theta_pos
  rcases le_total a a' with hle | hle
  · have := hh.deriv_sub_ge y hle
    rw [ha, ha'] at this
    nlinarith
  · have := hh.deriv_sub_ge y hle
    rw [ha, ha'] at this
    nlinarith

lemma deriv_minPt (y : ℝ) : deriv (h y) (minPt h y) = 0 := by
  unfold minPt
  rw [dite_eq_left_of_eq_true (eq_true (hh.exists_zero_deriv y))]
  exact Classical.choose_spec (hh.exists_zero_deriv y)

lemma eq_minPt {y a : ℝ} (ha : deriv (h y) a = 0) : a = minPt h y :=
  hh.deriv_zero_unique y ha (hh.deriv_minPt y)

lemma minVal_le (y q : ℝ) : minVal h y ≤ h y q := by
  have := hh.taylor_lower y (minPt h y) q
  rw [hh.deriv_minPt] at this
  have hθ := hh.theta_pos
  unfold minVal
  nlinarith [sq_nonneg (q - minPt h y)]

lemma sq_le_sub (y q : ℝ) : θ * (q - minPt h y) ^ 2 / 2 ≤ h y q - minVal h y := by
  have := hh.taylor_lower y (minPt h y) q
  rw [hh.deriv_minPt] at this
  unfold minVal
  linarith

lemma sub_le_sq (y q : ℝ) : h y q - minVal h y ≤ θ⁻¹ * (q - minPt h y) ^ 2 / 2 := by
  have := hh.taylor_upper y (minPt h y) q
  rw [hh.deriv_minPt] at this
  unfold minVal
  linarith

lemma le_deriv_of_ge (y : ℝ) {q : ℝ} (hq : minPt h y ≤ q) :
    θ * (q - minPt h y) ≤ deriv (h y) q := by
  have := hh.deriv_sub_ge y hq
  rwa [hh.deriv_minPt, sub_zero] at this

lemma deriv_le_of_ge (y : ℝ) {q : ℝ} (hq : minPt h y ≤ q) :
    deriv (h y) q ≤ θ⁻¹ * (q - minPt h y) := by
  have := hh.deriv_sub_le y hq
  rwa [hh.deriv_minPt, sub_zero] at this

/-- `h y` is strictly increasing to the right of the minimum point. -/
lemma strictMonoOn_Ici (y : ℝ) : StrictMonoOn (h y) (Ici (minPt h y)) := by
  intro q1 hq1 q2 _ hlt
  have hq1' : minPt h y ≤ q1 := hq1
  have h1 := hh.le_deriv_of_ge y hq1'
  have h2 := hh.taylor_lower y q1 q2
  have hθ := hh.theta_pos
  have : 0 ≤ deriv (h y) q1 := le_trans (by nlinarith) h1
  nlinarith [mul_nonneg this (sub_pos.2 hlt).le, sq_pos_of_pos (sub_pos.2 hlt)]

lemma continuous_minPt : Continuous (minPt h) := by
  have hθ := hh.theta_pos
  rw [continuous_iff_continuousAt]
  intro y0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set a0 := minPt h y0
  have hlo : deriv (h y0) (a0 - ε / 2) < 0 := by
    have := hh.deriv_sub_ge y0 (r := a0 - ε / 2) (q := a0) (by linarith)
    rw [hh.deriv_minPt] at this; nlinarith
  have hhi : 0 < deriv (h y0) (a0 + ε / 2) := by
    have := hh.deriv_sub_ge y0 (r := a0) (q := a0 + ε / 2) (by linarith)
    rw [hh.deriv_minPt] at this; nlinarith
  have c1 : ∀ s : ℝ, ContinuousAt (fun y => deriv (h y) s) y0 := fun s =>
    (hh.continuous_D.comp (continuous_id.prodMk continuous_const)).continuousAt
  have e1 := (c1 (a0 - ε / 2)).eventually_lt continuousAt_const hlo
  have e2 := continuousAt_const.eventually_lt (c1 (a0 + ε / 2)) hhi
  filter_upwards [e1, e2] with y hy1 hy2
  obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc (by linarith : a0 - ε / 2 ≤ a0 + ε / 2)
    (hh.differentiable_deriv y).continuous.continuousOn ⟨hy1.le, hy2.le⟩
  have := hh.eq_minPt hq0
  rw [Real.dist_eq, ← this]
  rw [abs_lt]; constructor <;> linarith [hq.1, hq.2]

lemma continuous_minVal : Continuous (minVal h) :=
  hh.contDiff.continuous.comp (continuous_id.prodMk hh.continuous_minPt)

lemma funext_periodic (y : ℝ) : h (y + 1) = h y := funext (hh.periodic y)

lemma minPt_periodic (y : ℝ) : minPt h (y + 1) = minPt h y := by
  have := hh.deriv_minPt (y + 1)
  rw [hh.funext_periodic] at this
  exact hh.eq_minPt this

lemma minVal_periodic (y : ℝ) : minVal h (y + 1) = minVal h y := by
  unfold minVal
  rw [hh.minPt_periodic, hh.periodic]

lemma minVal_fract (y : ℝ) : minVal h y = minVal h (Int.fract y) := by
  have hp : Function.Periodic (minVal h) 1 := hh.minVal_periodic
  have := hp.sub_int_mul_eq (x := y) ⌊y⌋
  rw [Int.fract]; simpa using this.symm

lemma exists_max_minVal : ∃ y0, ∀ y, minVal h y ≤ minVal h y0 := by
  obtain ⟨y0, -, hy0⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    hh.continuous_minVal.continuousOn (f := minVal h) (s := Icc (0 : ℝ) 1)
  exact ⟨y0, fun y => by
    rw [hh.minVal_fract y]
    exact hy0 ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩⟩

lemma exists_minVal_eq_c0 : ∃ y0, minVal h y0 = c0 h := by
  obtain ⟨y0, hle⟩ := hh.exists_max_minVal
  have hb : BddAbove (range (minVal h)) := ⟨_, by rintro _ ⟨y, rfl⟩; exact hle y⟩
  exact ⟨y0, le_antisymm (le_ciSup hb y0) (ciSup_le hle)⟩

lemma minVal_le_c0 (y : ℝ) : minVal h y ≤ c0 h := by
  obtain ⟨y0, hy0⟩ := hh.exists_minVal_eq_c0
  obtain ⟨z0, hz0⟩ := hh.exists_max_minVal
  exact le_ciSup (f := minVal h) ⟨_, by rintro _ ⟨x, rfl⟩; exact hz0 x⟩ y

lemma exists_root {y c : ℝ} (hc : minVal h y ≤ c) : ∃ q, minPt h y ≤ q ∧ h y q = c := by
  have hθ := hh.theta_pos
  set a := minPt h y
  set M := Real.sqrt (2 * (c - minVal h y) / θ) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 = 2 * (c - minVal h y) / θ :=
    Real.sq_sqrt (div_nonneg (by linarith) hθ.le)
  have hlow : h y a ≤ c := hc
  have hup : c ≤ h y (a + M) := by
    have := hh.sq_le_sub y (a + M)
    have h3 : θ * M ^ 2 / 2 = c - minVal h y := by rw [hM2]; field_simp
    rw [show a + M - a = M by ring] at this
    linarith
  obtain ⟨q, hq, hqc⟩ := intermediate_value_Icc (by linarith : a ≤ a + M)
    ((hh.contDiff_right y).continuous.continuousOn) ⟨hlow, hup⟩
  exact ⟨q, hq.1, hqc⟩

lemma rootPlus_spec {y c : ℝ} (hc : minVal h y ≤ c) :
    h y (rootPlus h y c) = c ∧ minPt h y ≤ rootPlus h y c := by
  have hx := hh.exists_root hc
  unfold rootPlus
  rw [dite_eq_left_of_eq_true (eq_true hx)]
  exact ⟨(Classical.choose_spec hx).2, (Classical.choose_spec hx).1⟩

lemma eq_rootPlus {y c q : ℝ} (hq : minPt h y ≤ q) (hqc : h y q = c) : q = rootPlus h y c := by
  have hs := hh.rootPlus_spec (y := y) (c := c) (by rw [← hqc]; exact hh.minVal_le y q)
  exact (hh.strictMonoOn_Ici y).injOn hq hs.2 (by rw [hqc, hs.1])

lemma minPt_le_rootPlus {y c : ℝ} (hc : minVal h y ≤ c) : minPt h y ≤ rootPlus h y c :=
  (hh.rootPlus_spec hc).2

lemma minPt_lt_rootPlus {y c : ℝ} (hc : minVal h y < c) : minPt h y < rootPlus h y c := by
  refine lt_of_le_of_ne (hh.minPt_le_rootPlus hc.le) fun heq => ?_
  have := (hh.rootPlus_spec hc.le).1
  rw [← heq] at this
  exact hc.ne this

lemma rootPlus_strictMono {y c₁ c₂ : ℝ} (h1 : minVal h y ≤ c₁) (h12 : c₁ < c₂) :
    rootPlus h y c₁ < rootPlus h y c₂ := by
  have s1 := hh.rootPlus_spec h1
  have s2 := hh.rootPlus_spec (h1.trans h12.le)
  by_contra hcon
  have := (hh.strictMonoOn_Ici y).monotoneOn s2.2 s1.2 (not_lt.1 hcon)
  rw [s1.1, s2.1] at this
  linarith

lemma rootPlus_periodic (y c : ℝ) : rootPlus h (y + 1) c = rootPlus h y c := by
  unfold rootPlus
  rw [hh.minPt_periodic, hh.funext_periodic]

lemma deriv_rootPlus_pos {y c : ℝ} (hc : minVal h y < c) : 0 < deriv (h y) (rootPlus h y c) := by
  have := hh.le_deriv_of_ge y (hh.minPt_le_rootPlus hc.le)
  have := hh.minPt_lt_rootPlus hc
  have hθ := hh.theta_pos
  nlinarith

/-- Pointwise bound `(∂_q h)² ≤ 2 θ⁻¹ (h - minVal)`. -/
lemma deriv_sq_le (y q : ℝ) :
    (deriv (h y) q) ^ 2 ≤ 2 * θ⁻¹ * (h y q - minVal h y) := by
  have hθ := hh.theta_pos
  set D := deriv (h y) q
  have := hh.taylor_upper y q (q - θ * D)
  have hm := hh.minVal_le y (q - θ * D)
  have e : θ⁻¹ * (q - θ * D - q) ^ 2 / 2 = θ * D ^ 2 / 2 := by field_simp; ring
  have e2 : D * (q - θ * D - q) = -(θ * D ^ 2) := by ring
  rw [e, e2] at this
  have h3 : θ * D ^ 2 ≤ 2 * (h y q - minVal h y) := by linarith
  have h4 : D ^ 2 ≤ 2 * θ⁻¹ * (h y q - minVal h y) := by
    calc D ^ 2 = θ⁻¹ * (θ * D ^ 2) := by field_simp
      _ ≤ θ⁻¹ * (2 * (h y q - minVal h y)) := by gcongr
      _ = _ := by ring
  exact h4

/-- Pointwise bound `2 θ (h - minVal) ≤ (∂_q h)²` (Polyak–Łojasiewicz). -/
lemma le_deriv_sq (y q : ℝ) :
    2 * θ * (h y q - minVal h y) ≤ (deriv (h y) q) ^ 2 := by
  have hθ := hh.theta_pos
  have := hh.taylor_lower y q (minPt h y)
  have e : minVal h y = h y (minPt h y) := rfl
  nlinarith [sq_nonneg (deriv (h y) q - θ * (q - minPt h y))]

lemma deriv_rootPlus_sq_le {y c : ℝ} (hc : minVal h y ≤ c) :
    (deriv (h y) (rootPlus h y c)) ^ 2 ≤ 2 * θ⁻¹ * (c - minVal h y) := by
  have := hh.deriv_sq_le y (rootPlus h y c)
  rwa [(hh.rootPlus_spec hc).1] at this

lemma le_deriv_rootPlus_sq {y c : ℝ} (hc : minVal h y ≤ c) :
    2 * θ * (c - minVal h y) ≤ (deriv (h y) (rootPlus h y c)) ^ 2 := by
  have := hh.le_deriv_sq y (rootPlus h y c)
  rwa [(hh.rootPlus_spec hc).1] at this

lemma continuousAt_rootPlus {y0 c0' : ℝ} (hc : minVal h y0 < c0') :
    ContinuousAt (fun z : ℝ × ℝ => rootPlus h z.1 z.2) (y0, c0') := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set r0 := rootPlus h y0 c0' with hr0
  set a0 := minPt h y0
  have hr0a : a0 < r0 := hh.minPt_lt_rootPlus hc
  have hr0c : h y0 r0 = c0' := (hh.rootPlus_spec hc.le).1
  set δ := min (ε / 2) ((r0 - a0) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ (r0 - a0) / 2 := min_le_right _ _
  have hmono := hh.strictMonoOn_Ici y0
  have hlo : h y0 (r0 - δ) < c0' := by
    rw [← hr0c]
    exact hmono (mem_Ici.2 (by linarith)) (mem_Ici.2 hr0a.le) (by linarith)
  have hhi : c0' < h y0 (r0 + δ) := by
    rw [← hr0c]
    exact hmono (mem_Ici.2 hr0a.le) (mem_Ici.2 (by linarith)) (by linarith)
  have cm : ContinuousAt (fun z : ℝ × ℝ => minPt h z.1) (y0, c0') :=
    (hh.continuous_minPt.comp continuous_fst).continuousAt
  have cl : ContinuousAt (fun z : ℝ × ℝ => h z.1 (r0 - δ)) (y0, c0') :=
    (hh.contDiff.continuous.comp (continuous_fst.prodMk continuous_const)).continuousAt
  have ch : ContinuousAt (fun z : ℝ × ℝ => h z.1 (r0 + δ)) (y0, c0') :=
    (hh.contDiff.continuous.comp (continuous_fst.prodMk continuous_const)).continuousAt
  have e1 := cm.eventually_lt continuousAt_const (show minPt h y0 < r0 - δ by linarith)
  have e2 := cl.eventually_lt continuousAt_snd hlo
  have e3 := continuousAt_snd.eventually_lt ch hhi
  filter_upwards [e1, e2, e3] with z hz1 hz2 hz3
  obtain ⟨q, hq, hqc⟩ := intermediate_value_Icc (by linarith : r0 - δ ≤ r0 + δ)
    ((hh.contDiff_right z.1).continuous.continuousOn) ⟨hz2.le, hz3.le⟩
  have := hh.eq_rootPlus (y := z.1) (c := z.2) (by linarith [hq.1]) hqc
  rw [Real.dist_eq, ← this]
  rw [abs_lt]; constructor <;> linarith [hq.1, hq.2]

lemma continuousOn_rootPlus :
    ContinuousOn (fun z : ℝ × ℝ => rootPlus h z.1 z.2) {z | minVal h z.1 < z.2} :=
  fun _ hz => (hh.continuousAt_rootPlus hz).continuousWithinAt

lemma hasDerivAt_rootPlus {y c : ℝ} (hc : minVal h y < c) :
    HasDerivAt (rootPlus h y) (deriv (h y) (rootPlus h y c))⁻¹ c := by
  have hcont : ContinuousAt (rootPlus h y) c :=
    (hh.continuousAt_rootPlus hc).comp (f := fun c : ℝ => (y, c)) (x := c)
      (continuousAt_const.prodMk continuousAt_id)
  refine HasDerivAt.of_local_left_inverse hcont (hh.hasDerivAt_right y _)
    (hh.deriv_rootPlus_pos hc).ne' ?_
  filter_upwards [Ioi_mem_nhds hc] with c' hc'
  exact (hh.rootPlus_spec (le_of_lt hc')).1

lemma continuousOn_deriv_rootPlus :
    ContinuousOn (fun z : ℝ × ℝ => deriv (h z.1) (rootPlus h z.1 z.2))
      {z | minVal h z.1 < z.2} :=
  hh.continuous_D.comp_continuousOn (continuousOn_fst.prodMk hh.continuousOn_rootPlus)

end Tonelli1

namespace Tonelli1

variable {h : ℝ → ℝ → ℝ} {θ : ℝ} (hh : Tonelli1 h θ)
include hh

omit hh in
lemma deriv_reflect (y r : ℝ) :
    deriv (fun q => h y (-q)) r = -deriv (h y) (-r) := by
  simpa using deriv_comp_neg (h y) r

lemma minPt_reflect (y : ℝ) : minPt (fun y q => h y (-q)) y = -minPt h y := by
  have hh' := hh.reflect
  symm
  refine hh'.eq_minPt ?_
  change deriv (fun q => h y (-q)) (-minPt h y) = 0
  rw [deriv_reflect (h := h), neg_neg, hh.deriv_minPt]; simp

lemma minVal_reflect (y : ℝ) : minVal (fun y q => h y (-q)) y = minVal h y := by
  unfold minVal
  rw [hh.minPt_reflect]
  change h y (-(-minPt h y)) = _
  rw [neg_neg]

lemma c0_reflect : c0 (fun y q => h y (-q)) = c0 h := by
  unfold c0
  simp only [hh.minVal_reflect]

lemma rootMinus_spec {y c : ℝ} (hc : minVal h y ≤ c) :
    h y (rootMinus h y c) = c ∧ rootMinus h y c ≤ minPt h y := by
  have hh' := hh.reflect
  have hc' : minVal (fun y q => h y (-q)) y ≤ c := by rwa [hh.minVal_reflect]
  have := hh'.rootPlus_spec hc'
  rw [hh.minPt_reflect] at this
  unfold rootMinus
  refine ⟨by simpa using this.1, by linarith [this.2]⟩

lemma eq_rootMinus {y c q : ℝ} (hq : q ≤ minPt h y) (hqc : h y q = c) : q = rootMinus h y c := by
  have hh' := hh.reflect
  have := hh'.eq_rootPlus (y := y) (c := c) (q := -q)
    (by rw [hh.minPt_reflect]; linarith) (by simpa using hqc)
  unfold rootMinus; linarith

lemma rootMinus_le_rootPlus {y c : ℝ} (hc : minVal h y ≤ c) :
    rootMinus h y c ≤ rootPlus h y c :=
  (hh.rootMinus_spec hc).2.trans (hh.minPt_le_rootPlus hc)

lemma rootMinus_lt_minPt {y c : ℝ} (hc : minVal h y < c) : rootMinus h y c < minPt h y := by
  have hh' := hh.reflect
  have hc' : minVal (fun y q => h y (-q)) y < c := by rwa [hh.minVal_reflect]
  have := hh'.minPt_lt_rootPlus hc'
  rw [hh.minPt_reflect] at this
  unfold rootMinus; linarith

lemma rootMinus_periodic (y c : ℝ) : rootMinus h (y + 1) c = rootMinus h y c := by
  unfold rootMinus
  rw [hh.reflect.rootPlus_periodic]

lemma deriv_rootMinus_neg {y c : ℝ} (hc : minVal h y < c) : deriv (h y) (rootMinus h y c) < 0 := by
  have hh' := hh.reflect
  have hc' : minVal (fun y q => h y (-q)) y < c := by rwa [hh.minVal_reflect]
  have := hh'.deriv_rootPlus_pos hc'
  rw [deriv_reflect (h := h)] at this
  unfold rootMinus
  linarith

lemma continuousOn_rootMinus :
    ContinuousOn (fun z : ℝ × ℝ => rootMinus h z.1 z.2) {z | minVal h z.1 < z.2} := by
  have hh' := hh.reflect
  have := hh'.continuousOn_rootPlus.neg
  simp only [hh.minVal_reflect] at this
  exact this

lemma hasDerivAt_rootMinus {y c : ℝ} (hc : minVal h y < c) :
    HasDerivAt (rootMinus h y) (deriv (h y) (rootMinus h y c))⁻¹ c := by
  have hh' := hh.reflect
  have hc' : minVal (fun y q => h y (-q)) y < c := by rwa [hh.minVal_reflect]
  have := (hh'.hasDerivAt_rootPlus hc').neg
  rw [deriv_reflect (h := h) y] at this
  unfold rootMinus
  convert this using 1
  rw [inv_neg, neg_neg]

end Tonelli1

end

end PDEBase.HamiltonJacobi
