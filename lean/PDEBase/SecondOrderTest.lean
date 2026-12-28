/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.Torus

/-!
# Second-order necessary condition at an interior local maximum

At a local maximum `x₀` of a `C²` function `g` on `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`), the gradient
vanishes and the Hessian is negative semidefinite. Consequently, for a symmetric positive
semidefinite matrix `M` and a vector `β`,
`0 ≤ -∑ᵢⱼ Mᵢⱼ ∂ᵢⱼ g(x₀) + ∑ᵢ βᵢ ∂ᵢ g(x₀)`.

## Main results

* `PDEBase.deriv_deriv_nonpos_of_isLocalMax`: the one-variable second-derivative test.
* `PDEBase.hessian_apply_self_nonpos_of_isLocalMax`: `D²g(x₀)(v, v) ≤ 0` at a local maximum.
* `PDEBase.sum_mul_nonpos_of_psd`: `∑ᵢⱼ Mᵢⱼ Sᵢⱼ ≤ 0` if `M` is symmetric positive semidefinite and
  the quadratic form of `S` is nonpositive.
* `PDEBase.spatial_operator_nonneg_of_isLocalMax`: the final statement.
* `PDEBase.sum_partialDeriv_partialDeriv_nonpos_of_isLocalMax` and `..._nonneg_of_isLocalMin`: the
  Laplacian at a local maximum or minimum, in coordinate partial derivatives.

The proof of the trace inequality writes `M = R * R` with `R = √M` symmetric.
-/

open Filter Topology

namespace PDEBase

/-- One-variable second-derivative test (necessary condition): if `φ` has a local maximum at `0`,
is differentiable near `0` and `deriv φ` is differentiable at `0`, then `φ''(0) ≤ 0`. -/
theorem deriv_deriv_nonpos_of_isLocalMax {φ : ℝ → ℝ} (hmax : IsLocalMax φ 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ t)
    (hdd : DifferentiableAt ℝ (deriv φ) 0) : deriv (deriv φ) 0 ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  set c := deriv (deriv φ) 0 with hc
  have h0 : deriv φ 0 = 0 := hmax.deriv_eq_zero
  set ψ : ℝ → ℝ := fun t => φ t - c / 4 * t ^ 2 with hψ
  have hψd : ∀ᶠ t in 𝓝 (0 : ℝ), deriv ψ t = deriv φ t - c / 2 * t := by
    filter_upwards [hd] with t ht
    have h1 : HasDerivAt (fun t : ℝ => c / 4 * t ^ 2) (c / 4 * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (c / 4))
    have := ht.hasDerivAt.sub h1
    have e : deriv ψ t = deriv (φ - fun t => c / 4 * t ^ 2) t := rfl
    rw [e, this.deriv]
    ring
  have hψdd : deriv (deriv ψ) 0 = c / 2 := by
    have hψd' : deriv ψ =ᶠ[𝓝 (0 : ℝ)] fun t => deriv φ t - c / 2 * t := hψd
    rw [hψd'.deriv_eq]
    have e : deriv (fun t => deriv φ t - c / 2 * t) 0 =
        deriv (deriv φ - fun t => c / 2 * t) 0 := rfl
    rw [e]
    have h2 : HasDerivAt (fun t : ℝ => c / 2 * t) (c / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c / 2)
    rw [(hdd.hasDerivAt.sub h2).deriv, ← hc]
    ring
  have hψ0 : deriv ψ 0 = 0 := by
    rw [hψd.self_of_nhds]; simp [h0]
  have hcont : ContinuousAt ψ 0 := by
    have : ContinuousAt φ 0 := hd.self_of_nhds.continuousAt
    exact this.sub (by fun_prop)
  have hmin : IsLocalMin ψ 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hψdd]; linarith) hψ0 hcont
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), False := by
    filter_upwards [nhdsWithin_le_nhds hmax, nhdsWithin_le_nhds hmin,
      self_mem_nhdsWithin] with t h1 h2 h3
    have h3' : t ≠ 0 := h3
    have : 0 < t ^ 2 := by positivity
    simp only [hψ] at h2
    simp at h1 h2
    nlinarith
  obtain ⟨_, h⟩ := hne.exists
  exact h

/-- At a local maximum of a function `C²` at `x₀`, the second derivative in every direction is
nonpositive: `D²g(x₀)(v, v) ≤ 0`. -/
theorem hessian_apply_self_nonpos_of_isLocalMax {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {x₀ : E}
    (hg : ContDiffAt ℝ 2 g x₀) (hmax : IsLocalMax g x₀) (v : E) :
    fderiv ℝ (fderiv ℝ g) x₀ v v ≤ 0 := by
  have hcd : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 g y := hg.eventually (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x₀ :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set L : ℝ → E := fun t => x₀ + t • v with hL
  have hLd : ∀ t, HasDerivAt L v t := by
    intro t
    simpa [hL] using ((hasDerivAt_id t).smul_const v).const_add x₀
  have hL0 : L 0 = x₀ := by simp [hL]
  have hLc : Tendsto L (𝓝 0) (𝓝 x₀) := by
    have : Continuous L := by fun_prop
    simpa [hL0] using this.tendsto 0
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 g (L t) := hLc.eventually hcd
  have hmaxφ : IsLocalMax (fun t => g (L t)) 0 := by
    have : ∀ᶠ y in 𝓝 x₀, g y ≤ g x₀ := hmax
    filter_upwards [hLc.eventually this] with t ht
    simpa [hL0] using ht
  have hφd : ∀ t, ContDiffAt ℝ 2 g (L t) →
      HasDerivAt (fun t => g (L t)) (fderiv ℝ g (L t) v) t := by
    intro t ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hLd t)
  have hderiv : (deriv fun t => g (L t)) =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ g (L t) v := by
    filter_upwards [hnear] with t ht using (hφd t ht).deriv
  have hF : HasDerivAt (fun t => fderiv ℝ g (L t) v) (fderiv ℝ (fderiv ℝ g) x₀ v v) 0 := by
    have h1 : HasDerivAt (fun t => fderiv ℝ g (L t)) (fderiv ℝ (fderiv ℝ g) x₀ v) 0 :=
      hfd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hLd 0) hL0.symm
    simpa using h1.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have hdd : DifferentiableAt ℝ (deriv fun t => g (L t)) 0 :=
    (hF.congr_of_eventuallyEq hderiv).differentiableAt
  have hres := deriv_deriv_nonpos_of_isLocalMax hmaxφ
    (by filter_upwards [hnear] with t ht using (hφd t ht).differentiableAt) hdd
  rwa [hderiv.deriv_eq, hF.deriv] at hres

/-- If `M` is symmetric positive semidefinite and the quadratic form of `S` is nonpositive, then
`∑ᵢⱼ Mᵢⱼ Sᵢⱼ ≤ 0`. -/
theorem sum_mul_nonpos_of_psd {n : ℕ} {M : Fin n → Fin n → ℝ} {S : Fin n → Fin n → ℝ}
    (hsymm : ∀ i j, M i j = M j i)
    (hpsd : ∀ ξ : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, M i j * ξ i * ξ j)
    (hS : ∀ ξ : Fin n → ℝ, ∑ i, ∑ j, S i j * ξ i * ξ j ≤ 0) :
    ∑ i, ∑ j, M i j * S i j ≤ 0 := by
  classical
  open MatrixOrder in
  have hP : (Matrix.of M).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      simp [Matrix.conjTranspose_apply, hsymm i j]
    · intro x
      have := hpsd x
      simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
        using this
  open MatrixOrder in
  have hnn : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ Matrix.of M := hP.nonneg
  open MatrixOrder in
  obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin n) (Fin n) ℝ, R.IsHermitian ∧ R * R = Matrix.of M := by
    refine ⟨CFC.sqrt (Matrix.of M), ?_, CFC.sqrt_mul_sqrt_self _ hnn⟩
    exact (CFC.sqrt_nonneg _).isSelfAdjoint
  obtain ⟨hRh, hRR⟩ := hR
  have hM : ∀ i j, M i j = ∑ k, R k i * R k j := by
    intro i j
    have := congrFun (congrFun hRR i) j
    simp only [Matrix.mul_apply, Matrix.of_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := hRh.apply k i
    simp only [star_trivial] at this
    rw [this]
  calc ∑ i, ∑ j, M i j * S i j
      = ∑ i, ∑ j, ∑ k, R k i * R k j * S i j := by simp_rw [hM, Finset.sum_mul]
    _ = ∑ i, ∑ k, ∑ j, R k i * R k j * S i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, R k i * R k j * S i j := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, S i j * R k i * R k j :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 0 := Finset.sum_nonpos fun k _ => hS (fun i => R k i)

/-- **Second-order necessary condition.** At a local maximum of a `C²` function, for a symmetric
positive semidefinite `M`, `0 ≤ -∑ᵢⱼ Mᵢⱼ ∂ᵢⱼ g(x₀) + ∑ᵢ βᵢ ∂ᵢ g(x₀)`. -/
theorem spatial_operator_nonneg_of_isLocalMax {n : ℕ}
    {M : Fin n → Fin n → ℝ} {β : Fin n → ℝ}
    (hsymm : ∀ i j, M i j = M j i)
    (hpsd : ∀ ξ : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, M i j * ξ i * ξ j)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 2 g x₀) (hmax : IsLocalMax g x₀) :
    0 ≤ -(∑ i : Fin n, ∑ j : Fin n,
          M i j *
            fderiv ℝ (fderiv ℝ g) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ i : Fin n, β i * fderiv ℝ g x₀ (EuclideanSpace.single i 1) := by
  have h1 : fderiv ℝ g x₀ = 0 := hmax.fderiv_eq_zero
  have hS : ∀ ξ : Fin n → ℝ, ∑ i, ∑ j,
      fderiv ℝ (fderiv ℝ g) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        ξ i * ξ j ≤ 0 := by
    intro ξ
    set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ξ with hv
    have hvexp : v = ∑ i, ξ i • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      simp [hv, Pi.single_apply]
    have := hessian_apply_self_nonpos_of_isLocalMax hg hmax v
    have key : fderiv ℝ (fderiv ℝ g) x₀ v v = ∑ i, ∑ j,
        fderiv ℝ (fderiv ℝ g) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
          ξ i * ξ j := by
      rw [hvexp]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rwa [key] at this
  have h2 := sum_mul_nonpos_of_psd hsymm hpsd hS
  simp only [h1, zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  linarith

/-! ### Partial derivatives in coordinates

The same tests written with `AnalysisBase.Domains.partialDeriv`, the coordinate partial
derivative used on the periodic cell. -/

/-- At a local maximum, every partial derivative vanishes. -/
theorem partialDeriv_eq_zero_of_isLocalMax {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hmax : IsLocalMax u x₀) (i : Fin d) :
    AnalysisBase.Domains.partialDeriv i u x₀ = 0 := by
  unfold AnalysisBase.Domains.partialDeriv
  rw [hmax.fderiv_eq_zero]
  simp

/-- At a local maximum of a `C²` function, every pure second partial derivative `∂ᵢ∂ᵢ u` is
nonpositive. -/
theorem partialDeriv_partialDeriv_nonpos_of_isLocalMax {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 2 u) (hmax : IsLocalMax u x₀) (i : Fin d) :
    AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x₀ ≤ 0 := by
  have hhess := hessian_apply_self_nonpos_of_isLocalMax hu.contDiffAt hmax
    (EuclideanSpace.single i (1 : ℝ))
  have hfd : HasFDerivAt (AnalysisBase.Domains.partialDeriv i u)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ u) x₀)) x₀ := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ u) x₀ :=
      (hu.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiable one_ne_zero x₀
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp
      x₀ h1.hasFDerivAt
  have hf' : fderiv ℝ (AnalysisBase.Domains.partialDeriv i u) x₀ =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ u) x₀) := hfd.fderiv
  have heq : AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x₀ =
      fderiv ℝ (fderiv ℝ u) x₀ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    change fderiv ℝ (AnalysisBase.Domains.partialDeriv i u) x₀ (EuclideanSpace.single i 1) = _
    rw [hf']
    rfl
  rw [heq]
  exact hhess

/-- At a local maximum of a `C²` function, the Laplacian `∑ᵢ ∂ᵢ∂ᵢ u` is nonpositive. -/
theorem sum_partialDeriv_partialDeriv_nonpos_of_isLocalMax {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 2 u) (hmax : IsLocalMax u x₀) :
    (∑ i : Fin d,
      AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x₀) ≤ 0 :=
  Finset.sum_nonpos fun i _ => partialDeriv_partialDeriv_nonpos_of_isLocalMax hu hmax i

/-- At a local minimum of a `C²` function, the Laplacian `∑ᵢ ∂ᵢ∂ᵢ u` is nonnegative. -/
theorem sum_partialDeriv_partialDeriv_nonneg_of_isLocalMin {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 2 u) (hmin : IsLocalMin u x₀) :
    0 ≤ ∑ i : Fin d,
      AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x₀ := by
  have hmax : IsLocalMax (fun y => -u y) x₀ := hmin.neg
  have hle := sum_partialDeriv_partialDeriv_nonpos_of_isLocalMax hu.neg hmax
  have hneg : ∀ i : Fin d,
      AnalysisBase.Domains.partialDeriv i
        (AnalysisBase.Domains.partialDeriv i (fun y => -u y)) x₀ =
      -AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u) x₀ := by
    intro i
    have h1 : AnalysisBase.Domains.partialDeriv i (fun y => -u y) =
        fun y => -AnalysisBase.Domains.partialDeriv i u y := by
      ext y
      unfold AnalysisBase.Domains.partialDeriv
      rw [fderiv_fun_neg]
      simp
    rw [h1]
    unfold AnalysisBase.Domains.partialDeriv
    rw [fderiv_fun_neg]
    simp
  simp_rw [hneg, Finset.sum_neg_distrib] at hle
  linarith

end PDEBase
