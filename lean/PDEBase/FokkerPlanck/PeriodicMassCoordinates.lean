/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Interface.ParametricIntegral

/-!
# Mass (Lagrangian) coordinates for a smooth one-dimensional continuity equation on the circle

Let `m > 0` and `v` be `C^∞` on `I × ℝ` (`I` an open interval), `1`-periodic in `x`, with
`∫₀¹ m(t, ·) = 1` and `∂ₜ m + ∂ₓ (m v) = 0`. Then the cumulative mass
`M(t, x) = ∫₀ˣ m(t, y) dy` satisfies `∂ₜ M = -(m v) + (m v)(t, 0)`, and the map `X(t, a)` defined
by
`M(t, X(t, a)) = a + ∫_{t₀}^t (m v)(τ, 0) dτ`
is a smooth, increasing, `ℤ`-equivariant lift with `m(t, X) ∂ₐ X = 1` and `∂ₜ X = v(t, X)`.
Smoothness of `X` comes from the `C^n` inverse function theorem.

## Main declarations

* `PDEBase.FokkerPlanck.exists_periodic_mass_coordinates`: existence of `X` with these properties.
* `PDEBase.FokkerPlanck.periodic_mass_coordinates_dictionary`: with `s = ∂ₐ X` and
  `w = v(t, X)`, both are periodic, `∂ₜ s = ∂ₐ w`, `m(t, X) = s⁻¹` and
  `∫₀¹ φ m(t, ·) = ∫₀¹ φ(X(t, a)) da` for continuous periodic `φ`.
* `PDEBase.FokkerPlanck.mass_mul_jacobian_time_deriv_eq_zero`: conversely,
  `∂ₜ [m(t, X) ∂ₐ X] = 0` along any flow `∂ₜ X = v(t, X)` of the continuity equation.

The time and space partial derivatives of a function of two real variables are written with
`deriv`; the helpers below (`MassCoord.dt`, `MassCoord.dx`) give them names inside the proofs.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff Real Interval

noncomputable section

namespace PDEBase.FokkerPlanck

namespace MassCoord

/-! ### Partial derivatives on `I ×ˢ univ`, mixed symmetry and chain rules -/

/-- Time partial derivative `∂ₜ F(t, x)`. -/
def dt (F : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun τ ↦ F τ x) t

/-- Space partial derivative `∂ₓ F(t, x)`. -/
def dx (F : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun y ↦ F t y) x

lemma cd1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (h : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ 1 f s := h.of_le (by norm_num)

lemma cd2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (h : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ 2 f s := h.of_le (by norm_num)

lemma deriv_congr_open {I : Set ℝ} (hI : IsOpen I) {f g : ℝ → ℝ}
    (h : ∀ x ∈ I, f x = g x) {t : ℝ} (ht : t ∈ I) : deriv f t = deriv g t :=
  (Filter.eventuallyEq_iff_exists_mem.mpr ⟨I, hI.mem_nhds ht, h⟩).deriv_eq

lemma dt_eq_fderiv {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    dt F t x = fderiv ℝ (Function.uncurry F) (t, x) (1, 0) := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry F) (t, x) :=
    (hF.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt
      one_ne_zero
  have hline : HasDerivAt (fun τ : ℝ ↦ (τ, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t hline).deriv

lemma dx_eq_fderiv {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    dx F t x = fderiv ℝ (Function.uncurry F) (t, x) (0, 1) := by
  have hdiff : DifferentiableAt ℝ (Function.uncurry F) (t, x) :=
    (hF.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt
      one_ne_zero
  have hline : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt x hline).deriv

lemma hasDerivAt_dt {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun τ ↦ F τ x) (dt F t x) t :=
  (((hF.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt
    one_ne_zero).comp t (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt

lemma hasDerivAt_dx {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (F t) (dx F t x) x :=
  (((hF.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt
    one_ne_zero).comp x ((differentiableAt_const t).prodMk differentiableAt_id)).hasDerivAt

lemma slice_contDiff_1 {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ 1 (F t) := contDiff_iff_contDiffAt.mpr fun x ↦
  (hF.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

lemma slice_continuous {F : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hF : ContinuousOn (Function.uncurry F) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) :
    Continuous (F t) :=
  hF.comp_continuous (continuous_const.prodMk continuous_id) (fun x ↦ ⟨ht, mem_univ x⟩)

/-- Smoothness of `dt F` on `I ×ˢ univ` when `F` is `C^n` with `m + 1 ≤ n`. -/
theorem dt_contDiffOn {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {m n : ℕ∞ω}
    (hmn : m + 1 ≤ n) (hF : ContDiffOn ℝ n (Function.uncurry F) (I ×ˢ univ)) :
    ContDiffOn ℝ m (Function.uncurry (dt F)) (I ×ˢ univ) := by
  have hU : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hfd : ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) p (1, 0))
      (I ×ˢ univ) := by
    have h1 := (hF.fderivWithin hU.uniqueDiffOn hmn).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))
    refine h1.congr (fun p hp ↦ ?_)
    rw [fderivWithin_of_isOpen hU hp]
  refine hfd.congr (fun p hp ↦ ?_)
  exact dt_eq_fderiv hI (hF.of_le (le_trans (by simp) hmn)) hp.1 p.2

/-- Smoothness of `dx F` on `I ×ˢ univ` when `F` is `C^n` with `m + 1 ≤ n`. -/
theorem dx_contDiffOn {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) {m n : ℕ∞ω}
    (hmn : m + 1 ≤ n) (hF : ContDiffOn ℝ n (Function.uncurry F) (I ×ˢ univ)) :
    ContDiffOn ℝ m (Function.uncurry (dx F)) (I ×ˢ univ) := by
  have hU : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hfd : ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) p (0, 1))
      (I ×ˢ univ) := by
    have h1 := (hF.fderivWithin hU.uniqueDiffOn hmn).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))
    refine h1.congr (fun p hp ↦ ?_)
    rw [fderivWithin_of_isOpen hU hp]
  refine hfd.congr (fun p hp ↦ ?_)
  exact dx_eq_fderiv hI (hF.of_le (le_trans (by simp) hmn)) hp.1 p.2

lemma dt_contDiffOn_infty {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (I ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (dt F)) (I ×ˢ univ) :=
  dt_contDiffOn hI (by simp) hF

lemma dx_contDiffOn_infty {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (I ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry (dx F)) (I ×ˢ univ) :=
  dx_contDiffOn hI (by simp) hF

/-- Symmetry of mixed partial derivatives `∂ₜ ∂ₓ F = ∂ₓ ∂ₜ F` for `C²` functions. -/
theorem dt_dx_eq_dx_dt {F : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ 2 (Function.uncurry F) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    dt (dx F) t x = dx (dt F) t x := by
  have hU : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have h_at : ContDiffAt ℝ 2 (Function.uncurry F) (t, x) :=
    hF.contDiffAt (hU.mem_nhds ⟨ht, mem_univ x⟩)
  have h_symm := h_at.isSymmSndFDerivAt (by simp)
  have h_eval : ∀ v w : ℝ × ℝ,
      fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry F) p v) (t, x) w =
        fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, x) w v := by
    intro v w
    have hdf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry F)) (t, x) :=
      ((h_at.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (t, x) hdf.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry F) p v) (t, x) w =
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t, x))) w := by
      congr 1
    rw [h2]
    rfl
  have hdt_eq : dt (dx F) t x =
      fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry F) p (0, 1)) (t, x) (1, 0) := by
    have hdx_cd : ContDiffOn ℝ 1 (Function.uncurry (dx F)) (I ×ˢ univ) :=
      dx_contDiffOn hI (by norm_num) hF
    rw [dt_eq_fderiv hI hdx_cd ht x]
    have hev : (fun p : ℝ × ℝ ↦ Function.uncurry (dx F) p) =ᶠ[𝓝 (t, x)]
        fun p ↦ fderiv ℝ (Function.uncurry F) p (0, 1) := by
      filter_upwards [hU.mem_nhds ⟨ht, mem_univ x⟩] with p hp
      exact dx_eq_fderiv hI (hF.of_le (by norm_num)) hp.1 p.2
    rw [hev.fderiv_eq]
  have hdx_eq : dx (dt F) t x =
      fderiv ℝ (fun p ↦ fderiv ℝ (Function.uncurry F) p (1, 0)) (t, x) (0, 1) := by
    have hdt_cd : ContDiffOn ℝ 1 (Function.uncurry (dt F)) (I ×ˢ univ) :=
      dt_contDiffOn hI (by norm_num) hF
    rw [dx_eq_fderiv hI hdt_cd ht x]
    have hev : (fun p : ℝ × ℝ ↦ Function.uncurry (dt F) p) =ᶠ[𝓝 (t, x)]
        fun p ↦ fderiv ℝ (Function.uncurry F) p (1, 0) := by
      filter_upwards [hU.mem_nhds ⟨ht, mem_univ x⟩] with p hp
      exact dt_eq_fderiv hI (hF.of_le (by norm_num)) hp.1 p.2
    rw [hev.fderiv_eq]
  rw [hdt_eq, hdx_eq, h_eval (0, 1) (1, 0), h_eval (1, 0) (0, 1)]
  exact h_symm.eq (1, 0) (0, 1)

lemma dx_comp {F X : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ univ))
    (hX : ContDiffOn ℝ 1 (Function.uncurry X) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) (a : ℝ) :
    dx (fun τ b ↦ F τ (X τ b)) t a = dx F t (X t a) * dx X t a := by
  have hF_at : DifferentiableAt ℝ (F t) (X t a) :=
    ((hF.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ (X t a)⟩)).differentiableAt
      one_ne_zero).comp (X t a) ((differentiableAt_const t).prodMk differentiableAt_id)
  have hX_at : DifferentiableAt ℝ (X t) a :=
    ((hX.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht, mem_univ a⟩)).differentiableAt
      one_ne_zero).comp a ((differentiableAt_const t).prodMk differentiableAt_id)
  exact (hF_at.hasDerivAt.comp a hX_at.hasDerivAt).deriv

lemma dt_comp {F X : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ univ))
    (hX : ContDiffOn ℝ 1 (Function.uncurry X) (I ×ˢ univ))
    {t : ℝ} (ht : t ∈ I) (a : ℝ) :
    dt (fun τ b ↦ F τ (X τ b)) t a = dt F t (X t a) + dx F t (X t a) * dt X t a := by
  have hU : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hF_fd : HasFDerivAt (Function.uncurry F)
      (fderiv ℝ (Function.uncurry F) (t, X t a)) (t, X t a) :=
    ((hF.contDiffAt (hU.mem_nhds ⟨ht, mem_univ (X t a)⟩)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hX_at : DifferentiableAt ℝ (fun τ ↦ X τ a) t :=
    ((hX.contDiffAt (hU.mem_nhds ⟨ht, mem_univ a⟩)).differentiableAt one_ne_zero).comp t
      (differentiableAt_id.prodMk (differentiableAt_const a))
  have hγ : HasDerivAt (fun τ : ℝ ↦ (τ, X τ a)) (1, dt X t a) t :=
    (hasDerivAt_id t).prodMk hX_at.hasDerivAt
  have hcomp := (hF_fd.comp_hasDerivAt t hγ).deriv
  have hlin : fderiv ℝ (Function.uncurry F) (t, X t a) (1, dt X t a) =
      fderiv ℝ (Function.uncurry F) (t, X t a) (1, 0) +
        dt X t a * fderiv ℝ (Function.uncurry F) (t, X t a) (0, 1) := by
    have hvec : ((1 : ℝ), dt X t a) = ((1 : ℝ), (0 : ℝ)) + dt X t a • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul]
  change deriv (Function.uncurry F ∘ fun τ : ℝ ↦ (τ, X τ a)) t = _
  rw [hcomp, hlin, ← dt_eq_fderiv hI hF ht (X t a), ← dx_eq_fderiv hI hF ht (X t a)]
  ring

lemma dx_mul {F G : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ univ))
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    dx (fun τ y ↦ F τ y * G τ y) t x = dx F t x * G t x + F t x * dx G t x :=
  ((hasDerivAt_dx hI hF ht x).fun_mul (hasDerivAt_dx hI hG ht x)).deriv

lemma dt_mul {F G : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ univ))
    (hG : ContDiffOn ℝ 1 (Function.uncurry G) (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    dt (fun τ y ↦ F τ y * G τ y) t x = dt F t x * G t x + F t x * dt G t x :=
  ((hasDerivAt_dt hI hF ht x).fun_mul (hasDerivAt_dt hI hG ht x)).deriv

/-! ### Periodic integration -/

/-- Change of variables for a smooth lifted circle homeomorphism `X(a + 1) = X(a) + 1`. -/
theorem integral_comp_lift_mul_deriv {X φ : ℝ → ℝ} (hX : ContDiff ℝ 1 X)
    (hX_lift : ∀ a : ℝ, X (a + 1) = X a + 1)
    (hφ : Continuous φ) (hφ_per : Function.Periodic φ 1) :
    ∫ a in (0 : ℝ)..1, φ (X a) * deriv X a = ∫ x in (0 : ℝ)..1, φ x := by
  have hsub : ∫ a in (0 : ℝ)..1, φ (X a) * deriv X a = ∫ x in X 0..X 1, φ x := by
    symm
    change ∫ x in X 0..X 1, φ x = ∫ a in (0 : ℝ)..1, (φ ∘ X) a * deriv X a
    exact (intervalIntegral.integral_comp_mul_deriv
      (fun a _ ↦ (hX.differentiable one_ne_zero a).hasDerivAt)
      (hX.continuous_deriv le_rfl).continuousOn hφ).symm
  rw [hsub]
  have hX1 : X 1 = X 0 + 1 := by simpa using hX_lift 0
  rw [hX1]
  have h := hφ_per.intervalIntegral_add_eq 0 (X 0)
  simpa using h.symm

/-! ### The cumulative mass and the lift -/

/-- Smooth `1`-periodic positive unit-mass continuity flow `∂ₜ m + ∂ₓ(m v) = 0` on `I × ℝ`. -/
private structure Transport where
  /-- Open time interval `I`. -/
  I : Set ℝ
  hI_open : IsOpen I
  hI_conn : IsPreconnected I
  /-- Strictly positive periodic density `m(t, x)`. -/
  m : ℝ → ℝ → ℝ
  /-- Periodic velocity field `v(t, x)`. -/
  v : ℝ → ℝ → ℝ
  hm_smooth : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ)
  hv_smooth : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ)
  hm_per : ∀ t ∈ I, Function.Periodic (m t) 1
  hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x
  hm_mass : ∀ t ∈ I, ∫ x in (0 : ℝ)..1, m t x = 1
  hCE : ∀ t ∈ I, ∀ x, dt m t x + dx (fun τ y ↦ m τ y * v τ y) t x = 0

namespace Transport

private lemma m_cont (T : Transport) {t : ℝ} (ht : t ∈ T.I) : Continuous (T.m t) :=
  slice_continuous T.hm_smooth.continuousOn ht

/-- Cumulative mass `∫₀ˣ m(t, y) dy`. -/
private def cumMass (T : Transport) (t x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, T.m t y

private lemma cumMass_smooth (T : Transport) :
    ContDiffOn ℝ ∞ (Function.uncurry T.cumMass) (T.I ×ˢ univ) := by
  let H : ℝ × ℝ → ℝ → ℝ := fun p u ↦ T.m p.1 (p.2 * u)
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ H q.1 q.2) ((T.I ×ˢ univ) ×ˢ univ) :=
    T.hm_smooth.comp (((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).mul contDiff_snd)).contDiffOn)
      (fun (q : (ℝ × ℝ) × ℝ) hq ↦ ⟨hq.1.1, mem_univ _⟩)
  rw [show Function.uncurry T.cumMass = fun p : ℝ × ℝ ↦ p.2 * ∫ u in (0 : ℝ)..1, H p u by
    ext p; dsimp only [Function.uncurry, cumMass, H]
    by_cases hp : p.2 = 0 <;> [simp [hp];
      (rw [intervalIntegral.integral_comp_mul_left (T.m p.1) hp]; simp [hp]) ] ]
  exact contDiffOn_snd.mul (PDEBase.Upstream.contDiffOn_intervalIntegral_unit
    (T.hI_open.prod isOpen_univ) hH)

private lemma cumMass_dx (T : Transport) {t : ℝ} (ht : t ∈ T.I) (x : ℝ) :
    dx T.cumMass t x = T.m t x :=
  (intervalIntegral.integral_hasDerivAt_right ((T.m_cont ht).intervalIntegrable 0 x)
    ((T.m_cont ht).stronglyMeasurableAtFilter volume (𝓝 x)) (T.m_cont ht).continuousAt).deriv

private lemma cumMass_dt (T : Transport) {t : ℝ} (ht : t ∈ T.I) (x : ℝ) :
    dt T.cumMass t x = -(T.m t x * T.v t x) + T.m t 0 * T.v t 0 := by
  have hM := T.cumMass_smooth
  have hg : ∀ y, HasDerivAt (fun y ↦ dt T.cumMass t y + T.m t y * T.v t y) 0 y := by
    intro y
    have h1 := hasDerivAt_dx T.hI_open (cd1 (dt_contDiffOn_infty T.hI_open hM)) ht y
    have h2 := hasDerivAt_dx T.hI_open (F := fun τ y ↦ T.m τ y * T.v τ y)
      ((cd1 T.hm_smooth).mul (cd1 T.hv_smooth)) ht y
    refine (h1.add h2).congr_deriv ?_
    have hsym := dt_dx_eq_dx_dt T.hI_open (cd2 hM) ht y
    have hdx : dt (dx T.cumMass) t y = dt T.m t y :=
      deriv_congr_open T.hI_open (fun τ hτ ↦ T.cumMass_dx hτ y) ht
    have hce := T.hCE t ht y
    linarith
  have hconst := is_const_of_deriv_eq_zero (fun y ↦ (hg y).differentiableAt)
    (fun y ↦ (hg y).deriv) x 0
  have h0 : dt T.cumMass t 0 = 0 := by simp [dt, cumMass]
  simp only [h0, zero_add] at hconst
  linarith

private lemma cumMass_shift (T : Transport) {t : ℝ} (ht : t ∈ T.I) (x : ℝ) :
    T.cumMass t (x + 1) = T.cumMass t x + 1 := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((T.m_cont ht).intervalIntegrable 0 x) ((T.m_cont ht).intervalIntegrable x (x + 1))
  rw [(T.hm_per t ht).intervalIntegral_add_eq x 0, zero_add, T.hm_mass t ht] at hadd
  exact hadd.symm

private lemma cumMass_strictMono (T : Transport) {t : ℝ} (ht : t ∈ T.I) :
    StrictMono (T.cumMass t) := fun a b hab ↦ by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((T.m_cont ht).intervalIntegrable 0 a) ((T.m_cont ht).intervalIntegrable a b)
  have hpos := intervalIntegral.integral_pos hab (T.m_cont ht).continuousOn
    (fun y _ ↦ (T.hm_pos t ht y).le) ⟨a, left_mem_Icc.mpr hab.le, T.hm_pos t ht a⟩
  change T.cumMass t a + ∫ y in a..b, T.m t y = T.cumMass t b at h1
  change T.cumMass t a < T.cumMass t b; linarith

private lemma cumMass_surjective (T : Transport) {t : ℝ} (ht : t ∈ T.I) :
    Function.Surjective (T.cumMass t) := by
  have hnat : ∀ n : ℕ, T.cumMass t (n : ℝ) = n := fun n ↦ by
    induction n with | zero => simp [cumMass] | succ n ih =>
      rw [Nat.cast_succ, T.cumMass_shift ht (n : ℝ), ih]
  have hneg : ∀ n : ℕ, T.cumMass t (-(n : ℝ)) = -(n : ℝ) := fun n ↦ by
    induction n with | zero => simp [cumMass] | succ n ih =>
      have h1 := T.cumMass_shift ht (-(n + 1 : ℝ))
      rw [show -(n + 1 : ℝ) + 1 = -(n : ℝ) by ring, ih] at h1; push_cast; linarith
  refine (slice_continuous T.cumMass_smooth.continuousOn ht).surjective ?_ ?_
  · rw [tendsto_atTop_atTop]; exact fun b ↦ let ⟨n, hn⟩ := exists_nat_ge b
      ⟨n, fun _ hx ↦ le_trans hn (hnat n ▸ (T.cumMass_strictMono ht).monotone hx)⟩
  · rw [tendsto_atBot_atBot]; exact fun b ↦ let ⟨n, hn⟩ := exists_nat_ge (-b)
      ⟨-(n : ℝ), fun _ hx ↦ by
        have hle := (T.cumMass_strictMono ht).monotone hx; rw [hneg n] at hle; linarith⟩

/-- Existence of a smooth mass-coordinate lift `X(t, a)`, with the cumulative-mass formula. -/
private theorem exists_lift (T : Transport) {t₀ : ℝ} (ht₀ : t₀ ∈ T.I) :
    ∃ X : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ (Function.uncurry X) (T.I ×ˢ univ) ∧
      (∀ t ∈ T.I, ∀ a, X t (a + 1) = X t a + 1) ∧ (∀ t ∈ T.I, ∀ a, 0 < dx X t a) ∧
      (∀ t ∈ T.I, ∀ a, T.m t (X t a) * dx X t a = 1) ∧
      (∀ t ∈ T.I, ∀ a, dt X t a = T.v t (X t a)) ∧
      (∀ t ∈ T.I, ∀ a, ∫ x in (0 : ℝ)..X t a, T.m t x =
        a + ∫ τ in t₀..t, T.m τ 0 * T.v τ 0) := by
  classical
  let g : ℝ → ℝ := fun τ ↦ T.m τ 0 * T.v τ 0; let c : ℝ → ℝ := fun t ↦ ∫ τ in t₀..t, g τ
  have hg_sm : ContDiffOn ℝ ∞ g T.I :=
    (T.hm_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hτ ↦ ⟨hτ, mem_univ 0⟩)).mul
      (T.hv_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hτ ↦ ⟨hτ, mem_univ 0⟩))
  have hc_hd : ∀ t ∈ T.I, HasDerivAt c (g t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hg_sm.continuousOn.mono (T.hI_conn.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (hg_sm.continuousOn.stronglyMeasurableAtFilter (μ := volume) T.hI_open t ht)
      ((hg_sm.continuousOn.continuousWithinAt ht).continuousAt (T.hI_open.mem_nhds ht))
  have hc_sm : ContDiffOn ℝ ∞ c T.I := (contDiffOn_infty_iff_deriv_of_isOpen T.hI_open).mpr
    ⟨fun t ht ↦ (hc_hd t ht).differentiableAt.differentiableWithinAt,
      hg_sm.congr (fun t ht ↦ (hc_hd t ht).deriv)⟩
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, T.cumMass p.1 p.2 - c p.1)
  have hΦ_sm : ContDiffOn ℝ ∞ Φ (T.I ×ˢ univ) := contDiffOn_fst.prodMk
    (T.cumMass_smooth.sub (hc_sm.comp contDiffOn_fst (fun (_ : ℝ × ℝ) hp ↦ hp.1)))
  let X : ℝ → ℝ → ℝ := fun t a ↦
    if h : t ∈ T.I then Classical.choose (T.cumMass_surjective h (a + c t)) else a
  have hX_def : ∀ {t : ℝ} (ht : t ∈ T.I) (a : ℝ), T.cumMass t (X t a) = a + c t := fun ht a ↦ by
    dsimp only [X]; split_ifs; exact Classical.choose_spec (T.cumMass_surjective ht (a + c _))
  have hX_lift : ∀ t ∈ T.I, ∀ a, X t (a + 1) = X t a + 1 := fun t ht a ↦
    (T.cumMass_strictMono ht).injective
      (by rw [hX_def ht (a + 1), T.cumMass_shift ht (X t a), hX_def ht a]; ring)
  have hX_sm : ContDiffOn ℝ ∞ (Function.uncurry X) (T.I ×ˢ univ) := by
    intro q hq; refine ContDiffAt.contDiffWithinAt ?_; have ht : q.1 ∈ T.I := hq.1
    let x := X q.1 q.2; have hΦ_val : Φ (q.1, x) = (q.1, q.2) := by simp [Φ, x, hX_def ht q.2]
    have hmem_x : ((q.1, x) : ℝ × ℝ) ∈ T.I ×ˢ univ := ⟨ht, mem_univ x⟩
    have hΦ_at := hΦ_sm.contDiffAt ((T.hI_open.prod isOpen_univ).mem_nhds hmem_x)
    let α := T.m q.1 x; let β := dt T.cumMass q.1 x - g q.1
    have hα : α ≠ 0 := (T.hm_pos q.1 ht x).ne'
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun v ↦ (v.1, β * v.1 + α * v.2), invFun := fun w ↦ (w.1, α⁻¹ * (w.2 - β * w.1))
        map_add' := fun _ _ ↦ by ext <;> simp; ring
        map_smul' := fun _ _ ↦ by ext <;> simp; ring
        left_inv := fun v ↦ Prod.ext rfl (by dsimp only; field_simp; ring)
        right_inv := fun w ↦ Prod.ext rfl (by dsimp only; field_simp; ring)
        continuous_toFun := continuous_fst.prodMk
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
        continuous_invFun := continuous_fst.prodMk
          (continuous_const.mul (continuous_snd.sub (continuous_const.mul continuous_fst))) }
    have hΦ_deriv : HasFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (q.1, x) := by
      have hcm_fd := ((T.cumMass_smooth.contDiffAt ((T.hI_open.prod isOpen_univ).mem_nhds
        hmem_x)).differentiableAt (by simp)).hasFDerivAt
      have h_sub := hcm_fd.fun_sub ((hc_hd q.1 ht).hasFDerivAt.comp (q.1, x)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)))
      exact ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).prodMk h_sub).congr_fderiv
        (ContinuousLinearMap.ext (fun w ↦ Prod.ext rfl (by
          change fderiv ℝ (Function.uncurry T.cumMass) (q.1, x) w - w.1 • g q.1 = β * w.1 + α * w.2
          conv_lhs => rw [show w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) by
            ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
            ← dt_eq_fderiv T.hI_open (cd1 T.cumMass_smooth) ht x,
            ← dx_eq_fderiv T.hI_open (cd1 T.cumMass_smooth) ht x, T.cumMass_dx ht x]
          dsimp only [α, β]; simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk]; ring)))
    have hΨ_ev := (hΦ_at.hasStrictFDerivAt' hΦ_deriv (by simp)).eventually_right_inverse
    rw [hΦ_val] at hΨ_ev
    have hX_ev : (fun p : ℝ × ℝ ↦ X p.1 p.2) =ᶠ[𝓝 (q.1, q.2)]
        fun p ↦ (hΦ_at.localInverse hΦ_deriv (by simp) p).2 := by
      filter_upwards [hΨ_ev, (T.hI_open.prod isOpen_univ).mem_nhds ⟨ht, mem_univ q.2⟩] with
        p hp1 hp2
      have h1 : (Φ (hΦ_at.localInverse hΦ_deriv (by simp) p)).1 = p.1 := congrArg Prod.fst hp1
      have h2 : (Φ (hΦ_at.localInverse hΦ_deriv (by simp) p)).2 = p.2 := congrArg Prod.snd hp1
      dsimp only [Φ] at h1 h2; rw [h1] at h2
      exact (T.cumMass_strictMono hp2.1).injective (by rw [hX_def hp2.1 p.2]; linarith)
    exact (contDiffAt_snd.comp (q.1, q.2) (by
      have h_loc := hΦ_at.to_localInverse hΦ_deriv (by simp)
      rwa [hΦ_val] at h_loc)).congr_of_eventuallyEq hX_ev
  have hX_jac : ∀ t ∈ T.I, ∀ a, T.m t (X t a) * dx X t a = 1 := fun t ht a ↦ by
    have hLHS := dx_comp T.hI_open (cd1 T.cumMass_smooth) (cd1 hX_sm) ht a
    rw [T.cumMass_dx ht (X t a)] at hLHS
    have hd : dx (fun τ b ↦ T.cumMass τ (X τ b)) t a = dx (fun τ b ↦ b + c τ) t a := by
      dsimp only [dx]; rw [funext (hX_def ht)]
    have hRHS : dx (fun τ b ↦ b + c τ) t a = 1 := by simp [dx]
    rw [hd, hRHS] at hLHS; linarith
  have hXa_pos : ∀ t ∈ T.I, ∀ a, 0 < dx X t a :=
    fun t ht a ↦ by nlinarith [hX_jac t ht a, T.hm_pos t ht (X t a)]
  have hX_vel : ∀ t ∈ T.I, ∀ a, dt X t a = T.v t (X t a) := fun t ht a ↦ by
    have hLHS := dt_comp T.hI_open (cd1 T.cumMass_smooth) (cd1 hX_sm) ht a
    have hRHS : dt (fun τ b ↦ b + c τ) t a = g t := ((hc_hd t ht).const_add a).deriv
    have hder := deriv_congr_open T.hI_open (fun τ hτ ↦ hX_def hτ a) ht
    change dt (fun τ b ↦ T.cumMass τ (X τ b)) t a = dt (fun τ b ↦ b + c τ) t a at hder
    rw [hLHS, hRHS, T.cumMass_dt ht (X t a), T.cumMass_dx ht (X t a)] at hder
    have hz : T.m t (X t a) * (dt X t a - T.v t (X t a)) = 0 := by dsimp only [g] at hder; linarith
    rcases mul_eq_zero.mp hz with hm0 | hdiff <;>
      [exact absurd hm0 (T.hm_pos t ht (X t a)).ne'; linarith]
  exact ⟨X, hX_sm, hX_lift, hXa_pos, hX_jac, hX_vel, fun t ht a ↦ hX_def ht a⟩

end Transport

end MassCoord

open MassCoord

/-- **Periodic mass coordinates.** Let `m > 0` and `v` be `C^∞` on `I × ℝ` (`I` an open interval),
`1`-periodic in `x`, with `∫₀¹ m(t, ·) = 1` and `∂ₜ m + ∂ₓ(m v) = 0`. Then there is a `C^∞` map
`X(t, a)`, strictly increasing in `a`, with `X(t, a + 1) = X(t, a) + 1`, `m(t, X) ∂ₐ X = 1`,
`∂ₜ X = v(t, X)`, and `∫₀^{X(t,a)} m(t, x) dx = a + ∫_{t₀}^t m(τ, 0) v(τ, 0) dτ`. -/
theorem exists_periodic_mass_coordinates {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {m v : ℝ → ℝ → ℝ}
    (hm : ContDiffOn ℝ ∞ (Function.uncurry m) (I ×ˢ univ))
    (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ univ))
    (hm_per : ∀ t ∈ I, Function.Periodic (m t) 1)
    (hv_per : ∀ t ∈ I, Function.Periodic (v t) 1)
    (hm_pos : ∀ t ∈ I, ∀ x, 0 < m t x)
    (hm_mass : ∀ t ∈ I, ∫ x in (0 : ℝ)..1, m t x = 1)
    (hCE : ∀ t ∈ I, ∀ x,
      deriv (fun τ ↦ m τ x) t + deriv (fun y ↦ m t y * v t y) x = 0) :
    ∃ X : ℝ → ℝ → ℝ, ContDiffOn ℝ ∞ (Function.uncurry X) (I ×ˢ univ) ∧
      (∀ t ∈ I, ∀ a, X t (a + 1) = X t a + 1) ∧
      (∀ t ∈ I, ∀ a, 0 < deriv (X t) a) ∧
      (∀ t ∈ I, ∀ a, m t (X t a) * deriv (X t) a = 1) ∧
      (∀ t ∈ I, ∀ a, deriv (fun τ ↦ X τ a) t = v t (X t a)) ∧
      (∀ t ∈ I, ∀ a, ∫ x in (0 : ℝ)..X t a, m t x =
        a + ∫ τ in t₀..t, m τ 0 * v τ 0) := by
  have _ := hv_per
  exact MassCoord.Transport.exists_lift
    { I := I, hI_open := hI, hI_conn := hI_conn, m := m, v := v, hm_smooth := hm,
      hv_smooth := hv, hm_per := hm_per, hm_pos := hm_pos, hm_mass := hm_mass,
      hCE := hCE } ht₀

/-- **The mass-coordinate dictionary.** For a `C^∞` lift `X` with `X(t, a + 1) = X(t, a) + 1`,
`m(t, X) ∂ₐ X = 1` and `∂ₜ X = v(t, X)`, the specific volume `s = ∂ₐ X` and the Lagrangian
velocity `w = v(t, X)` are `1`-periodic in `a`, `∂ₜ s = ∂ₐ w`, `m(t, X) = s⁻¹`, and
`∫₀¹ φ(x) m(t, x) dx = ∫₀¹ φ(X(t, a)) da` for continuous `1`-periodic `φ`. -/
theorem periodic_mass_coordinates_dictionary {I : Set ℝ} (hI : IsOpen I)
    {m v X : ℝ → ℝ → ℝ}
    (hX : ContDiffOn ℝ ∞ (Function.uncurry X) (I ×ˢ univ))
    (hm_cont : ContinuousOn (Function.uncurry m) (I ×ˢ univ))
    (hm_per : ∀ t ∈ I, Function.Periodic (m t) 1)
    (hv_per : ∀ t ∈ I, Function.Periodic (v t) 1)
    (hX_lift : ∀ t ∈ I, ∀ a, X t (a + 1) = X t a + 1)
    (hX_jac : ∀ t ∈ I, ∀ a, m t (X t a) * deriv (X t) a = 1)
    (hX_vel : ∀ t ∈ I, ∀ a, deriv (fun τ ↦ X τ a) t = v t (X t a)) :
    (∀ t ∈ I, Function.Periodic (deriv (X t)) 1) ∧
      (∀ t ∈ I, Function.Periodic (fun a ↦ v t (X t a)) 1) ∧
      (∀ t ∈ I, ∀ a, deriv (fun τ ↦ deriv (X τ) a) t = deriv (fun b ↦ v t (X t b)) a) ∧
      (∀ t ∈ I, ∀ a, m t (X t a) = (deriv (X t) a)⁻¹) ∧
      (∀ t ∈ I, ∀ φ : ℝ → ℝ, Continuous φ → Function.Periodic φ 1 →
        ∫ x in (0 : ℝ)..1, φ x * m t x = ∫ a in (0 : ℝ)..1, φ (X t a)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht a
    have hc : deriv (fun b ↦ X t (b + 1)) a = dx X t (a + 1) := by
      simpa [Function.comp_def] using ((hasDerivAt_dx hI (cd1 hX) ht (a + 1)).comp a
        ((hasDerivAt_id a).add_const 1)).deriv
    have hd : deriv (fun b ↦ X t b + 1) a = dx X t a :=
      ((hasDerivAt_dx hI (cd1 hX) ht a).add_const 1).deriv
    change dx X t (a + 1) = dx X t a
    rw [← hc, funext (hX_lift t ht), hd]
  · intro t ht a
    change v t (X t (a + 1)) = v t (X t a)
    rw [hX_lift t ht a, hv_per t ht _]
  · intro t ht a
    have h := dt_dx_eq_dx_dt hI (cd2 hX) ht a
    change deriv (fun τ ↦ dx X τ a) t = dx (dt X) t a at h
    have hvel : (fun b ↦ dt X t b) = fun b ↦ v t (X t b) := funext (hX_vel t ht)
    change deriv (fun τ ↦ dx X τ a) t = deriv (fun b ↦ dt X t b) a at h
    rw [hvel] at h
    exact h
  · intro t ht a
    exact eq_inv_of_mul_eq_one_left (hX_jac t ht a)
  · intro t ht φ hφ hφ_per
    have hm_c : Continuous (m t) := slice_continuous hm_cont ht
    have hch := integral_comp_lift_mul_deriv (slice_contDiff_1 hI (cd1 hX) ht)
      (hX_lift t ht) (hφ.mul hm_c) (fun x ↦ by simp [hφ_per x, hm_per t ht x])
    calc ∫ x in (0 : ℝ)..1, φ x * m t x = ∫ x in (0 : ℝ)..1, (φ * m t) x := rfl
      _ = ∫ a in (0 : ℝ)..1, (φ * m t) (X t a) * deriv (X t) a := hch.symm
      _ = ∫ a in (0 : ℝ)..1, φ (X t a) := by
        refine intervalIntegral.integral_congr (fun a _ ↦ ?_)
        dsimp only [Pi.mul_apply]
        rw [mul_assoc, hX_jac t ht a, mul_one]

/-- **Time invariance of the Jacobian-weighted density.** If `m`, `v`, `X` are `C²` on `I × ℝ`,
`∂ₜ m + ∂ₓ(m v) = 0` and `∂ₜ X = v(t, X)`, then `∂ₜ [m(t, X(t, a)) ∂ₐ X(t, a)] = 0`. -/
theorem mass_mul_jacobian_time_deriv_eq_zero {I : Set ℝ} (hI : IsOpen I)
    {m v X : ℝ → ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 (Function.uncurry m) (I ×ˢ univ))
    (hv : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ univ))
    (hX : ContDiffOn ℝ 2 (Function.uncurry X) (I ×ˢ univ))
    (hCE : ∀ t ∈ I, ∀ x,
      deriv (fun τ ↦ m τ x) t + deriv (fun y ↦ m t y * v t y) x = 0)
    (hvel : ∀ t ∈ I, ∀ a, deriv (fun τ ↦ X τ a) t = v t (X t a))
    {t : ℝ} (ht : t ∈ I) (a : ℝ) :
    deriv (fun τ ↦ m τ (X τ a) * deriv (X τ) a) t = 0 := by
  have hm1 : ContDiffOn ℝ 1 (Function.uncurry m) (I ×ˢ univ) := hm.of_le (by norm_num)
  have hX1 : ContDiffOn ℝ 1 (Function.uncurry X) (I ×ˢ univ) := hX.of_le (by norm_num)
  have hv1 : ContDiffOn ℝ 1 (Function.uncurry v) (I ×ˢ univ) := hv.of_le (by norm_num)
  have hmX : ContDiffOn ℝ 1 (Function.uncurry (fun τ b ↦ m τ (X τ b))) (I ×ˢ univ) :=
    hm1.comp (contDiffOn_fst.prodMk hX1) (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
  have hXa_cd : ContDiffOn ℝ 1 (Function.uncurry (dx X)) (I ×ˢ univ) :=
    dx_contDiffOn hI (by norm_num) hX
  change dt (fun τ b ↦ m τ (X τ b) * dx X τ b) t a = 0
  rw [dt_mul hI hmX hXa_cd ht a, dt_comp hI hm1 hX1 ht a]
  have hdt_Xa : dt (dx X) t a = dx v t (X t a) * dx X t a := by
    rw [dt_dx_eq_dx_dt hI hX ht a]
    have heq : (fun b ↦ dt X t b) = fun b ↦ v t (X t b) := funext (hvel t ht)
    change deriv (fun b ↦ dt X t b) a = _
    rw [heq]
    exact dx_comp hI hv1 hX1 ht a
  have hCE_at : dt m t (X t a) + (dx m t (X t a) * v t (X t a) +
      m t (X t a) * dx v t (X t a)) = 0 := by
    have h0 := hCE t ht (X t a)
    change dt m t (X t a) + dx (fun τ y ↦ m τ y * v τ y) t (X t a) = 0 at h0
    rwa [dx_mul hI hm1 hv1 ht (X t a)] at h0
  have hvel' : dt X t a = v t (X t a) := hvel t ht a
  rw [hdt_Xa, hvel']
  linear_combination (dx X t a) * hCE_at

end PDEBase.FokkerPlanck
