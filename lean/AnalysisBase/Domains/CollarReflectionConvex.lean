/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Domains.CollarReflectionDeriv

/-!
# Reflection across the boundary of a convex `C²` domain

Gomes–Ricciardi, proof of `lem:regularization` (the display after `\eqref{eq:tre}`) uses, for a
convex domain `Ω` with `d = signedDist Ω` concave:

1. `D²d ≤ 0` near the boundary (`C2Collar.inner_fderiv_gradient_nonpos`: for `x ∈ U`,
   `⟪D(∇d)(x) v, v⟫ ≤ 0`; proved along lines from the concavity of `d`, via the antitone
   derivative of a concave function of one variable);
2. for a symmetric `A ≤ 0` with `‖A‖ ≤ M` and `0 ≤ c`, `c M ≤ 1`:
   `⟪A v, v⟫ + c ‖A v‖² ≤ 0` (`inner_add_mul_norm_sq_apply_nonpos`; this is the paper's
   "`(I + 2 d D²d) D²d ≤ 0` for `|d| < 1/(2M)`", with `c = 2 |d|`, written without eigenvectors:
   `‖A v‖² ≤ -M ⟪A v, v⟫`, `norm_sq_apply_le_of_nonpos`);
3. the consequence for `DR`: for `z` outside the domain (`d z ≤ 0`) and `2 |d z| M ≤ 1`,
   `⟪DR(z) w, D²d(z) w⟫ ≤ 0` (`C2Collar.inner_fderiv_collarReflection_hessian_nonpos`, the
   quantity `⟨∇v DR(R y), ∇v D²d(R y)⟩` of the paper, `DR` being symmetric), and
   `‖DR(z) p‖ ≤ ‖p‖` for `|d z| M ≤ 1`
   (`C2Collar.norm_fderiv_collarReflection_apply_le`), the contraction property that makes
   `h(y, |∇v DR(R y)|) ≤ h(y, |∇v|)`.

The paper's identity `(due)` carries a coefficient `1` instead of `2` in front of
`⟨∇d,∇v⟩⟨D²d ∇d,∇v⟩`; the term vanishes (`D²d ∇d = 0`) so nothing changes.  The paper's eigenvalue
bound `(1 + 2 d λ) λ ≤ (1 - 2 M ε) λ` is correct.  We prove the contraction under the weaker
smallness `|d| M ≤ 1`.
-/

namespace AnalysisBase.Domains

open Set Metric Filter Topology

set_option linter.unusedSectionVars false

section LinearAlgebra

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For a symmetric negative semidefinite `A` with `‖A‖ ≤ M`: `‖A v‖² ≤ -M ⟪A v, v⟫`.
(Apply `⟪A w, w⟫ ≤ 0` to `w = v + M⁻¹ A v`.) -/
theorem norm_sq_apply_le_of_nonpos {A : F →L[ℝ] F}
    (hsymm : ∀ v w, inner ℝ (A v) w = inner ℝ (A w) v) (hneg : ∀ v, inner ℝ (A v) v ≤ 0)
    {M : ℝ} (hM : 0 < M) (hA : ‖A‖ ≤ M) (v : F) :
    ‖A v‖ ^ 2 ≤ -M * inner ℝ (A v) v := by
  have h1 := hneg (v + M⁻¹ • A v)
  have e1 : inner ℝ (A (A v)) v = ‖A v‖ ^ 2 := by
    rw [hsymm (A v) v, real_inner_self_eq_norm_sq]
  have e2 : inner ℝ (A (A v)) (A v) ≥ -(M * ‖A v‖ ^ 2) := by
    have h2 : |inner ℝ (A (A v)) (A v)| ≤ ‖A (A v)‖ * ‖A v‖ := abs_real_inner_le_norm _ _
    have h3 : ‖A (A v)‖ ≤ M * ‖A v‖ :=
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have h4 : ‖A (A v)‖ * ‖A v‖ ≤ M * ‖A v‖ * ‖A v‖ :=
      mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    have := (neg_abs_le (inner ℝ (A (A v)) (A v)))
    nlinarith
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right, e1, real_inner_self_eq_norm_sq] at h1
  simp only [conj_trivial] at h1
  have e3 : M⁻¹ * M = 1 := inv_mul_cancel₀ hM.ne'
  have e4 : 0 ≤ M⁻¹ ^ 2 := by positivity
  have e5 : M⁻¹ ^ 2 * (-(M * ‖A v‖ ^ 2)) ≤ M⁻¹ ^ 2 * inner ℝ (A (A v)) (A v) :=
    mul_le_mul_of_nonneg_left e2 e4
  have e6 : M⁻¹ ^ 2 * (-(M * ‖A v‖ ^ 2)) = -(M⁻¹ * ‖A v‖ ^ 2) := by
    calc M⁻¹ ^ 2 * (-(M * ‖A v‖ ^ 2)) = -((M⁻¹ * M) * (M⁻¹ * ‖A v‖ ^ 2)) := by ring
      _ = -(M⁻¹ * ‖A v‖ ^ 2) := by rw [e3, one_mul]
  have : inner ℝ (A v) v + M⁻¹ * ‖A v‖ ^ 2 ≤ 0 := by
    have e7 : M⁻¹ * (M⁻¹ * inner ℝ (A (A v)) (A v)) = M⁻¹ ^ 2 * inner ℝ (A (A v)) (A v) := by
      ring
    rw [e7] at h1
    linarith
  have h7 : M * (inner ℝ (A v) v + M⁻¹ * ‖A v‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hM.le this
  nlinarith

/-- **The paper's eigenvalue inequality, without eigenvectors.**  For a symmetric negative
semidefinite `A` with `‖A‖ ≤ M` and `0 ≤ c`, `c M ≤ 1`: `⟪A v, v⟫ + c ‖A v‖² ≤ 0`.
With `c = 2 s`: `⟪(I + 2 s A) A v, v⟫ ≤ 0` (see `inner_add_smul_apply_nonpos`). -/
theorem inner_add_mul_norm_sq_apply_nonpos {A : F →L[ℝ] F}
    (hsymm : ∀ v w, inner ℝ (A v) w = inner ℝ (A w) v) (hneg : ∀ v, inner ℝ (A v) v ≤ 0)
    {M : ℝ} (hM : 0 < M) (hA : ‖A‖ ≤ M) {c : ℝ} (hc : 0 ≤ c) (hcM : c * M ≤ 1) (v : F) :
    inner ℝ (A v) v + c * ‖A v‖ ^ 2 ≤ 0 := by
  have h1 := norm_sq_apply_le_of_nonpos hsymm hneg hM hA v
  have h2 := hneg v
  have h3 : 0 ≤ c * (-inner ℝ (A v) v) := mul_nonneg hc (neg_nonneg.2 h2)
  nlinarith

/-- `⟪(I + 2 s A) A v, v⟫ ≤ 0` for `A` symmetric, `A ≤ 0`, `‖A‖ ≤ M`, `0 ≤ s ≤ 1/(2M)`. -/
theorem inner_add_smul_apply_nonpos {A : F →L[ℝ] F}
    (hsymm : ∀ v w, inner ℝ (A v) w = inner ℝ (A w) v) (hneg : ∀ v, inner ℝ (A v) v ≤ 0)
    {M : ℝ} (hM : 0 < M) (hA : ‖A‖ ≤ M) {s : ℝ} (hs : 0 ≤ s) (hsM : 2 * s * M ≤ 1) (v : F) :
    inner ℝ (A v + (2 * s) • A (A v)) v ≤ 0 := by
  have := inner_add_mul_norm_sq_apply_nonpos hsymm hneg hM hA (c := 2 * s) (by positivity)
    (by linarith) v
  rw [inner_add_left, inner_smul_left, hsymm (A v) v, real_inner_self_eq_norm_sq]
  simpa using this

end LinearAlgebra

section Collar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {Ω : Set E} {δ : ℝ} {U : Set E}

private theorem hasDerivAt_line (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => x + t • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

/-- **`D²d ≤ 0` for convex `Ω`.**  If `Ω` is convex then `⟪D(∇d)(x) v, v⟫ ≤ 0` for `x ∈ U`. -/
theorem C2Collar.inner_fderiv_gradient_nonpos (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω) {x : E}
    (hx : x ∈ U) (v : E) : inner ℝ (fderiv ℝ (gradient (signedDist Ω)) x v) v ≤ 0 := by
  have hne : Ω.Nonempty := by
    obtain ⟨p, hp⟩ := h.frontier_nonempty
    exact (closure_nonempty_iff.1 ⟨p, frontier_subset_closure hp⟩)
  have hu : Ω ≠ univ := by
    intro hΩ
    obtain ⟨p, hp⟩ := h.frontier_nonempty
    rw [hΩ, frontier_univ] at hp
    exact hp
  have hconc := signedDist_concaveOn hconv h.isOpen_domain hne hu
  -- a neighbourhood of `0` on which the line stays in `U`
  have hev : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ U := by
    have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
    exact hc.continuousAt.eventually_mem (by simpa using h.isOpen.mem_nhds hx)
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1 hev
  set S : Set ℝ := Ioo (-ε) ε with hS
  have hSn : S ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hSU : ∀ t ∈ S, x + t • v ∈ U := fun t ht =>
    hεU (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨ht.1, ht.2⟩)
  set φ : ℝ → ℝ := fun t => signedDist Ω (x + t • v) with hφ
  have hφc : ConcaveOn ℝ S φ := by
    have hg := hconc.comp_affineMap (AffineMap.lineMap x (x + v))
    have hφeq : φ = signedDist Ω ∘ (AffineMap.lineMap x (x + v)) := by
      funext t
      simp [hφ, AffineMap.lineMap_apply, add_comm]
    rw [hφeq]
    exact hg.subset (subset_univ _) (convex_Ioo _ _)
  have hφd : ∀ t ∈ S, HasDerivAt φ (inner ℝ (gradient (signedDist Ω) (x + t • v)) v) t := by
    intro t ht
    have hd := (h.differentiableAt (hSU t ht)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x v t)
    rw [fderiv_apply_eq_inner] at hd
    exact hd
  have hanti := hφc.antitoneOn_deriv (fun t ht => (hφd t ht).differentiableAt)
  set ψ : ℝ → ℝ := fun t => inner ℝ (gradient (signedDist Ω) (x + t • v)) v with hψ
  have hψa : AntitoneOn ψ S := by
    intro a ha b hb hab
    have := hanti ha hb hab
    rw [(hφd a ha).deriv, (hφd b hb).deriv] at this
    exact this
  have hψd : HasDerivAt ψ (inner ℝ (fderiv ℝ (gradient (signedDist Ω)) x v) v) 0 := by
    have hg := (differentiableAt_gradient h.isOpen h.contDiffOn hx).hasFDerivAt
    have hg' : HasFDerivAt (gradient (signedDist Ω)) (fderiv ℝ (gradient (signedDist Ω)) x)
        (x + (0 : ℝ) • v) := by simpa using hg
    have h1 := hg'.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x v 0)
    have h2 := h1.inner ℝ (hasDerivAt_const (0 : ℝ) v)
    exact h2.congr_deriv (by simp)
  have hacc : AccPt (0 : ℝ) (Filter.principal S) := by
    rw [accPt_principal_iff_nhdsWithin]
    have e : S \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
      inter_mem (mem_nhdsWithin_of_mem_nhds hSn) self_mem_nhdsWithin
    have : (𝓝[≠] (0 : ℝ)).NeBot := inferInstance
    exact Filter.NeBot.mono this (nhdsWithin_le_of_mem e)
  exact hψd.hasDerivWithinAt.nonpos_of_antitoneOn hacc hψa

/-- The Hessian `D(∇d)(x)` is symmetric, as a bilinear statement on `U`. -/
theorem C2Collar.hessian_symm (h : C2Collar Ω δ U) {x : E} (hx : x ∈ U)
    (v w : E) :
    inner ℝ (fderiv ℝ (gradient (signedDist Ω)) x v) w =
      inner ℝ (fderiv ℝ (gradient (signedDist Ω)) x w) v :=
  inner_fderiv_gradient_symm h.isOpen h.contDiffOn hx v w

/-- `⟪∇d x, D(∇d)(x) w⟫ = 0` on `U`. -/
theorem C2Collar.inner_gradient_fderiv_gradient (h : C2Collar Ω δ U) {x : E} (hx : x ∈ U)
    (w : E) :
    inner ℝ (gradient (signedDist Ω) x) (fderiv ℝ (gradient (signedDist Ω)) x w) = 0 := by
  rw [real_inner_comm, h.hessian_symm hx, h.fderiv_gradient_apply_gradient hx,
    inner_zero_left]

/-- **The inequality used in the paper.**  Let `Ω` be convex, `z` outside the domain
(`d z ≤ 0`) in the collar, and `M > 0` with `‖D(∇d)(z)‖ ≤ M` and `2 |d z| M ≤ 1`.  Then
`⟪DR(z) w, D²d(z) w⟫ ≤ 0` for all `w`; this is the scalar product
`⟨∇v DR(R y), ∇v D²d(R y)⟩` of the proof of `lem:regularization` (with `z = R y`,
`w = ∇v(s, y)`, `d y = -d z`; `DR` is symmetric). -/
theorem C2Collar.inner_fderiv_collarReflection_hessian_nonpos (h : C2Collar Ω δ U)
    (hconv : Convex ℝ Ω) {z : E} (hz : |signedDist Ω z| ≤ δ) (hz0 : signedDist Ω z ≤ 0)
    {M : ℝ} (hM : 0 < M) (hzM : ‖fderiv ℝ (gradient (signedDist Ω)) z‖ ≤ M)
    (hsmall : 2 * |signedDist Ω z| * M ≤ 1) (w : E) :
    inner ℝ (fderiv ℝ (collarReflection Ω) z w)
      (fderiv ℝ (gradient (signedDist Ω)) z w) ≤ 0 := by
  have hzU := h.collar_subset hz
  set A := fderiv ℝ (gradient (signedDist Ω)) z with hA
  set g := gradient (signedDist Ω) z with hg
  have hgA : inner ℝ g (A w) = 0 := h.inner_gradient_fderiv_gradient hzU w
  have key := inner_add_mul_norm_sq_apply_nonpos (A := A) (h.hessian_symm hzU)
    (h.inner_fderiv_gradient_nonpos hconv hzU) hM hzM (c := 2 * |signedDist Ω z|)
    (by positivity) hsmall w
  rw [h.fderiv_collarReflection_apply hzU w, inner_sub_left, inner_sub_left, inner_smul_left,
    inner_smul_left, hgA, real_inner_comm (A w) w]
  rw [abs_of_nonpos hz0] at key
  rw [real_inner_self_eq_norm_sq] at *
  simp only [conj_trivial]
  nlinarith [key]

/-- **Contraction.**  Let `Ω` be convex, `z` outside the domain in the collar, and `M > 0` with
`‖D(∇d)(z)‖ ≤ M` and `|d z| M ≤ 1`.  Then `‖DR(z) p‖ ≤ ‖p‖` for all `p`.  Since `DR(z)` is
symmetric, `|∇v DR(R y)| ≤ |∇v|`, whence `h(y, |∇v DR(R y)|) ≤ h(y, |∇v|)` for `h` nondecreasing
(the conclusion drawn in the proof of `lem:regularization`). -/
theorem C2Collar.norm_fderiv_collarReflection_apply_le (h : C2Collar Ω δ U)
    (hconv : Convex ℝ Ω) {z : E} (hz : |signedDist Ω z| ≤ δ) (hz0 : signedDist Ω z ≤ 0)
    {M : ℝ} (hM : 0 < M) (hzM : ‖fderiv ℝ (gradient (signedDist Ω)) z‖ ≤ M)
    (hsmall : |signedDist Ω z| * M ≤ 1) (p : E) :
    ‖fderiv ℝ (collarReflection Ω) z p‖ ≤ ‖p‖ := by
  have hzU := h.collar_subset hz
  set A := fderiv ℝ (gradient (signedDist Ω)) z with hA
  set g := gradient (signedDist Ω) z with hg
  have hg1 : ‖g‖ = 1 := h.norm_gradient_eq_one hzU
  have hgA : inner ℝ g (A p) = 0 := h.inner_gradient_fderiv_gradient hzU p
  have key := inner_add_mul_norm_sq_apply_nonpos (A := A) (h.hessian_symm hzU)
    (h.inner_fderiv_gradient_nonpos hconv hzU) hM hzM (c := |signedDist Ω z|)
    (abs_nonneg _) hsmall p
  rw [abs_of_nonpos hz0] at key
  set s := -signedDist Ω z with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hpl : ‖fderiv ℝ (collarReflection Ω) z p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [h.fderiv_collarReflection_apply hzU p]
    set p0 := p - (2 * inner ℝ g p) • g with hp0
    have hn0 : ‖p0‖ = ‖p‖ := norm_sub_two_inner_smul hg1 p
    have hi : inner ℝ p0 (A p) = inner ℝ p (A p) := by
      rw [hp0, inner_sub_left, inner_smul_left, hgA]; simp
    have e : ‖p0 - (2 * signedDist Ω z) • A p‖ ^ 2 =
        ‖p0‖ ^ 2 - 2 * ((2 * signedDist Ω z) * inner ℝ p0 (A p)) +
          (2 * signedDist Ω z) ^ 2 * ‖A p‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [e, hn0, hi, real_inner_comm (A p) p]
    have hsd : signedDist Ω z = -s := by rw [hs]; ring
    rw [hsd]
    have hx : 0 ≤ s * (-(inner ℝ (A p) p + s * ‖A p‖ ^ 2)) :=
      mul_nonneg hs0 (by linarith)
    nlinarith [hx]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hpl

end Collar

end AnalysisBase.Domains
