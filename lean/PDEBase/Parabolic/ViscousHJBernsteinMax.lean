/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.ViscousHJBernsteinInequality

/-!
# The maximum step of Bernstein's method

Third file of the packet `TRAN-BERNSTEIN-CAUCHY` (plan in `ViscousHJBernsteinCalculus.lean`).

Last part of Step 2 of the proof of Theorem 1.25 of H. V. Tran, *Hamilton–Jacobi Equations: Theory
and Applications* (`chapter1-HJ.tex`, lines 1368 to 1395, and Remark 1.27, lines 1403 to 1411):
the book takes a maximum point `(x₀, t₀)` of `ψ = ½ |Du|²` on `ℝⁿ × [0, T]` and says that it might
not exist.  Here no maximum point is used at all.  The library's whole-space maximum principle
`core_max` (`WholeSpaceComparison.lean`), which perturbs by `δ e^{Kt}(1 + |x|²)` and lets
`δ → 0` internally, applies to `ψ` directly: it needs the inequality `ψ_t - ε Δψ + b · Dψ ≤ 0` only
at the points where `ψ > m`, and at such points `|Du| > R`, hence `Φ(x, Du) ≥ Z²`, and the
inequality of `bernstein_pointwise` gives `ψ_t - ε Δψ + b · Dψ ≤ Z² - Φ(x, Du) ≤ 0`.  The three
places of a maximum point at `t = 0`, in the interior and at `t = T` are handled by `core_max`
for `t = 0` and interior `t`; `t = T`, where `u` has only a one-sided time derivative, is reached by
applying `core_max` on `[0, T']` for `T' < T` and letting `T' → T` using continuity.

## Main declarations

* `bernstein_psi_le`: `|Du| ≤ max G R` on `ℝⁿ × [0, T]`, from the hypotheses of the coercivity.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace PDEBase.Parabolic

section MaxStep

variable {n : ℕ} {ε lam : ℝ} {H : Eucl n → Eucl n → ℝ}

theorem bernPsi_eq_half_dx1 (u : Eucl n × ℝ → ℝ) (x : Eucl n) (t : ℝ) :
    bernPsi u (x, t) = 1 / 2 * ‖dx1 u x t‖ ^ 2 := by
  rw [bernPsi_eq_half_norm_sq]
  have : gradient (fun y => u (y, t)) x = rieszSymm n (dx1 u x t) := rfl
  rw [this, norm_rieszSymm]

theorem norm_gradient_eq (u : Eucl n × ℝ → ℝ) (x : Eucl n) (t : ℝ) :
    ‖gradient (fun y => u (y, t)) x‖ = ‖dx1 u x t‖ := by
  have : gradient (fun y => u (y, t)) x = rieszSymm n (dx1 u x t) := rfl
  rw [this, norm_rieszSymm]

variable (hn : 0 < n) (hε : 0 < ε) (hlam : 0 ≤ lam) (hH : IsBoundedHamiltonian 3 H)
  {T A0 A1 A2 : ℝ} (hT : 0 < T) {u : Eucl n × ℝ → ℝ}
  (hu : IsRegularHJSolution ε lam H T u A0 A1 A2) {C0 C1 C2 : ℝ} (hb : HamBounds H A1 C0 C1 C2)
  (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)

include hn hε hlam hH hT hu hb hC1 hC2

theorem hasDerivAt_dx1_time (e : Eucl n) (he : ‖e‖ ≤ 1) (x : Eucl n) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun s => dx1 u x s e) (deriv (fun s => dx1 u x s e) t) t := by
  have h1 := ((hj_regularity_positive_time hn hε hlam hH hT hu hb hC1 hC2 e he).2.2 x).1
  have h2 : ContDiffAt ℝ 1 (fun s => dx1 u x s e) t :=
    h1.contDiffAt (Ioc_mem_nhds ht.1 ht.2)
  exact (h2.differentiableAt one_ne_zero).hasDerivAt

theorem differentiableAt_bernPsi_time (x : Eucl n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    DifferentiableAt ℝ (fun s => bernPsi u (x, s)) t := by
  have hn1 : ∀ i : Fin n, ‖(EuclideanSpace.single i (1 : ℝ) : Eucl n)‖ ≤ 1 := fun i => by simp
  exact (hasDerivAt_halfSumSq fun i =>
    hasDerivAt_dx1_time hn hε hlam hH hT hu hb hC1 hC2 _ (hn1 i) x ht).differentiableAt

/-- **The maximum step of the proof of Theorem 1.25, rigorous.**
Source: `chapter1-HJ.tex` lines 1368 to 1395 and Remark 1.27 (lines 1403 to 1411), made rigorous
without a maximum point (see the module docstring).  Let `u` be a regular solution on
`ℝⁿ × (0, T]` (`IsRegularHJSolution`) with `Du` continuous on `ℝⁿ × [0, T]` and `|Du(·, 0)| ≤ G`.
Suppose `|u_t + λ u| ≤ Z` on `ℝⁿ × (0, T)`, `0 ≤ R`, and `Φ(x, p) ≥ Z²` for `|p| ≥ R`
(a consequence of the coercivity of the book).  Then `|Du| ≤ max G R` on `ℝⁿ × [0, T]`.
The hypothesis `ε n ≤ 1` is used in `bernstein_pointwise`. -/
theorem bernstein_psi_le (hεn : ε * n ≤ 1) {Z R G : ℝ} (hR : 0 ≤ R)
    (hZ : ∀ x : Eucl n, ∀ t ∈ Ioo (0 : ℝ) T, |deriv (fun s => u (x, s)) t + lam * u (x, t)| ≤ Z)
    (hcoer : ∀ x p : Eucl n, R ≤ ‖p‖ → Z ^ 2 ≤ hjPhi H x p)
    (hcont : ContinuousOn (fun p : Eucl n × ℝ => dx1 u p.1 p.2) (univ ×ˢ Icc 0 T))
    (hG : ∀ x : Eucl n, ‖dx1 u x 0‖ ≤ G) :
    ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, ‖dx1 u x t‖ ≤ max G R := by
  have hn1 : ∀ i : Fin n, ‖(EuclideanSpace.single i (1 : ℝ) : Eucl n)‖ ≤ 1 := fun i => by simp
  have hT0 : (T : ℝ) ∈ Ioc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hA1 : 0 ≤ A1 := (norm_nonneg _).trans (hu.bound1 0 T hT0)
  have hGnn : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  set M : ℝ := max G R with hM
  have hRM : R ≤ M := le_max_right _ _
  have hGM : G ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := hR.trans hRM
  set m : ℝ := 1 / 2 * M ^ 2 with hm
  -- `ψ` is continuous on `ℝⁿ × [0, T']`
  have hwc : ∀ T' : ℝ, T' ≤ T → ContinuousOn (bernPsi u) (univ ×ˢ Icc 0 T') := by
    intro T' hT'
    have hc := hcont.mono (prod_mono (subset_refl (univ : Set (Eucl n)))
      (Icc_subset_Icc_right hT'))
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_)
    exact (hc.clm_apply continuousOn_const).pow 2
  -- the main claim on `ℝⁿ × [0, T']`, `T' < T`
  have hmain : ∀ T' : ℝ, 0 < T' → T' < T →
      ∀ p ∈ (univ : Set (Eucl n)) ×ˢ Icc (0 : ℝ) T', bernPsi u p ≤ m := by
    intro T' hT' hT'T
    have hIoc : Ioc (0 : ℝ) T' ⊆ Ioc 0 T := Ioc_subset_Ioc_right hT'T.le
    refine core_max hT' hε (w := bernPsi u) (b := fun p => hjDrift H u p.1 p.2) (B := C1) ?_ ?_ ?_
      (hwc T' hT'T.le) ?_ (m := m) ?_ ?_
    · intro p hp
      have h := hu.bound1 p.1 p.2 ⟨hp.2.1, hp.2.2.trans hT'T.le⟩
      exact norm_coefB_le hb (P := fun q : Eucl n × ℝ => dx1 u q.1 q.2) (p := p) h
    · intro t ht
      exact contDiff_halfSumSq fun i =>
        (hj_regularity_positive_time hn hε hlam hH hT hu hb hC1 hC2 _ (hn1 i)).2.1 t
          (hIoc ht) |>.1
    · intro x
      refine contDiffOn_const.mul (ContDiffOn.sum fun i _ => ?_)
      exact (((hj_regularity_positive_time hn hε hlam hH hT hu hb hC1 hC2 _ (hn1 i)).2.2 x).1.mono
        hIoc).pow 2
    · refine ⟨1 / 2 * (max A1 G) ^ 2, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      rw [bernPsi_eq_half_dx1]
      have hn' : ‖dx1 u p.1 p.2‖ ≤ max A1 G := by
        rcases eq_or_lt_of_le hp.2.1 with h0 | h0
        · rw [← h0]; exact (hG p.1).trans (le_max_right _ _)
        · exact (hu.bound1 p.1 p.2 ⟨h0, hp.2.2.trans hT'T.le⟩).trans (le_max_left _ _)
      have := pow_le_pow_left₀ (norm_nonneg _) hn' 2
      linarith
    · intro x
      rw [bernPsi_eq_half_dx1, hm]
      have := pow_le_pow_left₀ (norm_nonneg _) ((hG x).trans hGM) 2
      linarith
    · intro p hp hlt
      have htT : p.2 ∈ Ioo (0 : ℝ) T := ⟨hp.2.1, lt_of_le_of_lt hp.2.2 hT'T⟩
      have hder : derivWithin (fun s => bernPsi u (p.1, s)) (Ioc 0 T') p.2 =
          deriv (fun s => bernPsi u (p.1, s)) p.2 :=
        (differentiableAt_bernPsi_time hn hε hlam hH hT hu hb hC1 hC2 p.1 htT).derivWithin
          (uniqueDiffOn_Ioc 0 T' _ hp.2)
      rw [hder]
      have hpt := bernstein_pointwise hn hε hεn hlam hH hT hu hb hC1 hC2 p.1 htT
      -- `|Du| ≥ R` where `ψ > m`
      have hRn : R ≤ ‖gradient (fun y => u (y, p.2)) p.1‖ := by
        rw [norm_gradient_eq]
        by_contra hlt'
        push Not at hlt'
        rw [bernPsi_eq_half_dx1] at hlt
        have h1 : ‖dx1 u p.1 p.2‖ ^ 2 < R ^ 2 := by
          nlinarith [norm_nonneg (dx1 u p.1 p.2)]
        have h2 : R ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hR hRM 2
        rw [hm] at hlt
        linarith
      have hPhi := hcoer p.1 _ hRn
      have hs := hZ p.1 p.2 htT
      have hs2 : (deriv (fun s => u (p.1, s)) p.2 + lam * u (p.1, p.2)) ^ 2 ≤ Z ^ 2 :=
        by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      have hψ0 : 0 ≤ 2 * lam * bernPsi u p := by
        have := bernPsi_nonneg u p
        positivity
      linarith
  -- all of `ℝⁿ × [0, T]`
  have hall : ∀ x : Eucl n, ∀ t ∈ Icc (0 : ℝ) T, bernPsi u (x, t) ≤ m := by
    intro x
    have hlt : ∀ t ∈ Ico (0 : ℝ) T, bernPsi u (x, t) ≤ m := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0, bernPsi_eq_half_dx1, hm]
        have := pow_le_pow_left₀ (norm_nonneg _) ((hG x).trans hGM) 2
        linarith
      · exact hmain ((t + T) / 2) (by linarith [ht.2]) (by linarith [ht.2]) (x, t)
          ⟨trivial, ht.1, by linarith [ht.2]⟩
    have hf : ContinuousOn (fun s => bernPsi u (x, s)) (Icc 0 T) := by
      refine (hwc T le_rfl).comp (continuous_const.prodMk continuous_id).continuousOn ?_
      intro s hs
      exact ⟨trivial, hs⟩
    have hcl : IsClosed (Icc (0 : ℝ) T ∩ (fun s => bernPsi u (x, s)) ⁻¹' Iic m) :=
      hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hsub : closure (Ico (0 : ℝ) T) ⊆ Icc (0 : ℝ) T ∩ (fun s => bernPsi u (x, s)) ⁻¹' Iic m :=
      closure_minimal (fun s hs => ⟨Ico_subset_Icc_self hs, hlt s hs⟩) hcl
    rw [closure_Ico hT.ne] at hsub
    exact fun t ht => (hsub ht).2
  intro x t ht
  have h := hall x t ht
  rw [bernPsi_eq_half_dx1, hm] at h
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg (dx1 u x t)]

end MaxStep

end PDEBase.Parabolic

end
