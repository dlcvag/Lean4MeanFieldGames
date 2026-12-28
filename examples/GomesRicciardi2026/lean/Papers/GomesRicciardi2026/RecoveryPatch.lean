/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RecoveryMollifyError

/-!
# Step 3 of the recovery lemma: the terminal patch (packet P7, paper 1624-1667)

Record: `docs/proposals/GR-RECOVERY-2.md`. Every definition is new and
internal to the proof (`docs/GR_GU_QUESTIONS.md`, question 28).

* `exists_cutoff_family`: the cutoffs `ζ_ε` with `ζ_ε = 0` for `t ≤ T-ε`, `ζ_ε = 1` for `t ≥ T`,
  `0 ≤ ζ_ε' ≤ C_0/ε` (the paper's `C^∞` function of 1627).
* `patch_pointwise`: the algebra of 1646-1662, for the patched function
  `v = (1-ζ) u + ζ (u_T + λ (T-t))`: with `-u_t + H(x,∇u) ≤ A`, `H(x,∇u_T) ≤ B`, `λ ≤ 0`, convexity,
  `-v_t + H(x,∇v) ≤ (1-ζ) A + ζ B + ζ' |u - u_T - λ(T-t)|`.
* `terminal_average_estimate`: `eq:stima` (1650): for a mollified function whose kernel only sees
  the
  glued strip, `|ũ - u_T(x) - λ(T-t)| ≤ (3|λ| + L) ε` (the paper prints `2|λ|ε`; the time term is
  `λ(t - σ - 2ε)` with `|t-σ| ≤ ε`, so `3|λ|ε`; `L` is a Lipschitz constant of `u_T`).

**The repair of `GR-SMOOTH-SOURCE`.** The paper's source `α^ε = α̃ + C_1 1_{(T-ε,T]}` has a jump at
`T-ε`, so it is not `C^∞`; moreover the line `(1-ζ)α̃ + ζ H(x,∇u_T) ≤ α̃ + ‖H(·,∇u_T)‖_∞`
(1659) needs `α̃ ≥ 0` there, which is not given. The source used here is the exact right side of
`patch_pointwise`, `S = (1-ζ) α̃ + ζ B + ζ' (L + 3|λ|) ε`, which is smooth when `α̃` is, equals `α̃`
for `t ≤ T-ε`, and differs from `α̃` by `ζ (B - α̃) + ζ' D ε`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026
open scoped ContDiff
open AnalysisBase.Domains (boxFold boxFoldSign boxInterfaces expandedBox)

namespace GomesRicciardiChallenge

variable {N : ℕ}

/-! ### The cutoff -/

theorem deriv_smoothTransition_bound :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C0 := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (deriv Real.smoothTransition) := hs.continuous_deriv (by simp)
  have hsupp : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc 0 1) isCompact_Icc ?_
    intro t ht
    by_contra hnot
    apply ht
    rcases not_and_or.1 (show ¬ (0 ≤ t ∧ t ≤ 1) from hnot) with h | h
    · have h0 : t < 0 := not_le.1 h
      have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h0] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [this.deriv_eq]; simp
    · have h1 : 1 < t := not_le.1 h
      have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with s hs
        exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [this.deriv_eq]; simp
  obtain ⟨C0, hC0⟩ := hc.bounded_above_of_compact_support hsupp
  exact ⟨C0, (norm_nonneg _).trans (hC0 0), fun t => by simpa using hC0 t⟩

/-- **The cutoffs `ζ_ε` of step 3.** -/
theorem exists_cutoff_family : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (T ε : ℝ), 0 < ε → ∃ ζ : ℝ → ℝ,
    ContDiff ℝ ∞ ζ ∧ (∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1) ∧ (∀ t, t ≤ T - ε → ζ t = 0) ∧
    (∀ t, T ≤ t → ζ t = 1) ∧ ∀ t, 0 ≤ deriv ζ t ∧ deriv ζ t ≤ C0 / ε := by
  obtain ⟨C0, hC0, hb⟩ := deriv_smoothTransition_bound
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨C0, hC0, fun T ε hε => ⟨fun t => Real.smoothTransition ((t - (T - ε)) / ε), ?_, ?_, ?_,
    ?_, ?_⟩⟩
  · exact hs.comp ((contDiff_id.sub contDiff_const).div_const ε)
  · exact fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  · intro t ht
    exact Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith))
  · intro t
    have hd : HasDerivAt (fun t => Real.smoothTransition ((t - (T - ε)) / ε))
        (deriv Real.smoothTransition ((t - (T - ε)) / ε) * (1 / ε)) t := by
      have h1 : HasDerivAt (fun t : ℝ => (t - (T - ε)) / ε) (1 / ε) t :=
        ((hasDerivAt_id t).sub_const _).div_const ε
      exact ((hs.differentiable (by simp)) _).hasDerivAt.comp t h1
    rw [hd.deriv]
    have hmono : 0 ≤ deriv Real.smoothTransition ((t - (T - ε)) / ε) :=
      Real.smoothTransition.monotone.deriv_nonneg
    refine ⟨mul_nonneg hmono (by positivity), ?_⟩
    calc deriv Real.smoothTransition ((t - (T - ε)) / ε) * (1 / ε) ≤ C0 * (1 / ε) := by
          gcongr
          exact (le_abs_self _).trans (hb _)
      _ = C0 / ε := by ring

/-! ### The algebra of the patch -/

/-- **`patch_pointwise`** (paper 1646-1662). -/
theorem patch_pointwise {Hx : Point N → ℝ} (hconv : ConvexOn ℝ univ Hx) {ut u w0 A B ζ ζ' lam E : ℝ}
    {p q : Point N} (hu : -ut + Hx p ≤ A) (hq : Hx q ≤ B) (hlam : lam ≤ 0) (hζ0 : 0 ≤ ζ)
    (hζ1 : ζ ≤ 1) (hζ' : 0 ≤ ζ') (hE : ζ' * |u - w0| ≤ E) :
    -((1 - ζ) * ut - ζ' * u + ζ * (-lam) + ζ' * w0) + Hx ((1 - ζ) • p + ζ • q) ≤
      (1 - ζ) * A + ζ * B + E := by
  have hc := hconv.2 (Set.mem_univ p) (Set.mem_univ q) (sub_nonneg.2 hζ1) hζ0 (by ring)
  simp only [smul_eq_mul] at hc
  have h1 : ζ' * (u - w0) ≤ E := (mul_le_mul_of_nonneg_left (le_abs_self _) hζ').trans hE
  have h2 : ζ * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hζ0 hlam
  have h3 : (1 - ζ) * (-ut + Hx p) ≤ (1 - ζ) * A :=
    mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hζ1)
  have h4 : ζ * Hx q ≤ ζ * B := mul_le_mul_of_nonneg_left hq hζ0
  nlinarith [h1, h2, h3, h4, hc]


/-- **`eq:stima`** (paper 1650): when the kernel at `z` only sees the glued strip (`σ ≥ T` on
`closedBall z ε`, i.e. `z.1 ≥ T + ε`), the mollified value is within `(3|λ| + L) ε` of
`u_T(x) + λ(T - t)`, `t = z.1 - 2ε` the paper's time, `L` a Lipschitz constant of `u_T` on `Ω̄`. -/
theorem terminal_average_estimate {a b : Point N} (hab : ∀ i, a i < b i) {T T' lam : ℝ}
    {L : NNReal} {uT : Point N → ℝ} {vb : SpaceTime N → ℝ}
    (hL : LipschitzOnWith L uT (Icc a b))
    (hvi : Integrable vb (cylMeasure (expLo a b) (expHi a b) T'))
    (hvb : ∀ w : SpaceTime N, T ≤ w.1 → vb w = uT (boxFold a b w.2) + lam * (T - w.1))
    {ρ : SpaceTime N → ℝ} {ε : ℝ} (hρ : IsKernel ρ ε) {z : SpaceTime N}
    (hz : Metric.closedBall z ε ⊆ cylinder (expLo a b) (expHi a b) T') (hzT : T + ε ≤ z.1)
    (hzx : z.2 ∈ Icc a b) :
    |moll ρ ((cylinder (expLo a b) (expHi a b) T').indicator vb) z -
        (uT z.2 + lam * (T - (z.1 - 2 * ε)))| ≤ (3 * |lam| + L) * ε := by
  set μ := cylMeasure (expLo a b) (expHi a b) T' with hμ
  have hDm : MeasurableSet (cylinder (expLo a b) (expHi a b) T') := measurableSet_cylinder _ _ _
  have hε := hρ.pos
  have hξ := contDiff_shiftKernel hρ.smooth z
  have hξc := hasCompactSupport_shiftKernel hρ.tsupport_sub z
  have hk1 : ∫ w, ρ (z - w) ∂μ = 1 := integral_shiftKernel_restrict hρ (fun w hw => hz hw)
  have hki : Integrable (fun w => ρ (z - w)) μ :=
    (hξ.continuous.integrable_of_hasCompactSupport hξc).integrableOn
  set c := uT z.2 + lam * (T - (z.1 - 2 * ε)) with hc
  rw [moll_indicator_apply hDm]
  have hvk : Integrable (fun w => vb w * ρ (z - w)) μ :=
    integrable_mul_continuous hvi hξ.continuous
  have e1 : (∫ w, vb w * ρ (z - w) ∂μ) - c = ∫ w, (vb w - c) * ρ (z - w) ∂μ := by
    have hk : (∫ w, c * ρ (z - w) ∂μ) = c := by rw [integral_const_mul, hk1, mul_one]
    calc (∫ w, vb w * ρ (z - w) ∂μ) - c = (∫ w, vb w * ρ (z - w) ∂μ) - ∫ w, c * ρ (z - w) ∂μ := by
          rw [hk]
      _ = ∫ w, (vb w * ρ (z - w) - c * ρ (z - w)) ∂μ := (integral_sub hvk (hki.const_mul c)).symm
      _ = ∫ w, (vb w - c) * ρ (z - w) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun w => by ring)
  rw [e1]
  have hint : Integrable (fun w => ((3 * |lam| + L) * ε) * ρ (z - w)) μ := hki.const_mul _
  have hae : ∀ᵐ w ∂μ, ‖(vb w - c) * ρ (z - w)‖ ≤ ((3 * |lam| + L) * ε) * ρ (z - w) := by
    have h1 : ∀ᵐ w ∂μ, w ∈ cylinder (expLo a b) (expHi a b) T' :=
      ae_restrict_mem hDm
    filter_upwards [h1] with w hw1
    by_cases hball : w ∈ Metric.closedBall z ε
    · have hdist := hball
      rw [Metric.mem_closedBall, Prod.dist_eq] at hdist
      have ht : |z.1 - w.1| ≤ ε := by
        have := (le_max_left _ _).trans hdist
        rwa [Real.dist_eq, abs_sub_comm] at this
      have hx : ‖z.2 - w.2‖ ≤ ε := by
        have := (le_max_right _ _).trans hdist
        rwa [dist_eq_norm, norm_sub_rev] at this
      have hwT : T ≤ w.1 := by linarith [(abs_le.1 ht).2]
      have hwI : w.2 ∈ Icc (expLo a b) (expHi a b) :=
        AnalysisBase.Domains.boxOpen_subset_Icc _ _ hw1.2
      have hfI : boxFold a b w.2 ∈ Icc a b :=
        AnalysisBase.Domains.mapsTo_boxFold (fun i => (hab i).le) hwI
      have hlip : |uT (boxFold a b w.2) - uT z.2| ≤ L * ε := by
        have h2 := hL.dist_le_mul _ hfI z.2 hzx
        rw [Real.dist_eq] at h2
        refine h2.trans ?_
        refine mul_le_mul_of_nonneg_left ?_ L.2
        have h3 := (AnalysisBase.Domains.lipschitzWith_one_boxFold (a := a) (b := b)
          (fun i => (hab i).le)).dist_le_mul w.2 z.2
        rw [AnalysisBase.Domains.boxFold_of_mem_Icc hzx] at h3
        simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h3
        have hx' : ‖w.2 - z.2‖ ≤ ε := by rwa [norm_sub_rev]
        rw [dist_eq_norm]
        exact h3.trans hx'
      have hvw : vb w - c = (uT (boxFold a b w.2) - uT z.2) + lam * (z.1 - 2 * ε - w.1) := by
        rw [hvb w hwT, hc]; ring
      have htime : |lam * (z.1 - 2 * ε - w.1)| ≤ 3 * |lam| * ε := by
        rw [abs_mul]
        have : |z.1 - 2 * ε - w.1| ≤ 3 * ε := by
          rw [abs_le] at ht ⊢
          constructor <;> linarith [ht.1, ht.2]
        calc |lam| * |z.1 - 2 * ε - w.1| ≤ |lam| * (3 * ε) :=
              mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = 3 * |lam| * ε := by ring
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ.nonneg _), hvw]
      refine mul_le_mul_of_nonneg_right ?_ (hρ.nonneg _)
      calc |(uT (boxFold a b w.2) - uT z.2) + lam * (z.1 - 2 * ε - w.1)|
          ≤ |uT (boxFold a b w.2) - uT z.2| + |lam * (z.1 - 2 * ε - w.1)| := abs_add_le _ _
        _ ≤ L * ε + 3 * |lam| * ε := add_le_add hlip htime
        _ = (3 * |lam| + L) * ε := by ring
    · rw [kernel_vanishes_outside hρ.tsupport_sub z w hball]
      simp
  have h5 := norm_integral_le_of_norm_le hint hae
  rw [Real.norm_eq_abs] at h5
  refine h5.trans (le_of_eq ?_)
  rw [integral_const_mul, hk1, mul_one]


/-! ### The patched function and its derivative -/

/-- The patched function `v = (1-ζ) u + ζ (u_T + λ (T-t))` of step 3 (paper 1634). -/
def patchFun (ζ : ℝ → ℝ) (T lam : ℝ) (uT : Point N → ℝ) (u : SpaceTime N → ℝ) :
    SpaceTime N → ℝ :=
  fun z => (1 - ζ z.1) * u z + ζ z.1 * (uT z.2 + lam * (T - z.1))

/-- The derivative of the patched function at a point where `u` has derivative `du` and `u_T` has
derivative `DuT`. -/
def patchDer (ζ : ℝ → ℝ) (T lam : ℝ) (uTx : ℝ) (DuT : Point N →L[ℝ] ℝ) (u : ℝ)
    (du : SpaceTime N →L[ℝ] ℝ) (t : ℝ) : SpaceTime N →L[ℝ] ℝ :=
  (1 - ζ t) • du + (deriv ζ t * (uTx + lam * (T - t) - u) - ζ t * lam) •
    ContinuousLinearMap.fst ℝ ℝ (Point N) + ζ t • DuT.comp (ContinuousLinearMap.snd ℝ ℝ (Point N))

theorem hasFDerivAt_patchFun {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) {T lam : ℝ} {uT : Point N → ℝ}
    {u : SpaceTime N → ℝ} {du : SpaceTime N →L[ℝ] ℝ} {DuT : Point N →L[ℝ] ℝ} {z : SpaceTime N}
    (hu : HasFDerivAt u du z) (hT : HasFDerivAt uT DuT z.2) :
    HasFDerivAt (patchFun ζ T lam uT u) (patchDer ζ T lam (uT z.2) DuT (u z) du z.1) z := by
  have hz1 : HasFDerivAt (fun z : SpaceTime N => z.1) (ContinuousLinearMap.fst ℝ ℝ (Point N)) z :=
    hasFDerivAt_fst
  have hz2 : HasFDerivAt (fun z : SpaceTime N => z.2)
      (ContinuousLinearMap.snd ℝ ℝ (Point N)) z := hasFDerivAt_snd
  have hζd : HasDerivAt ζ (deriv ζ z.1) z.1 :=
    ((hζ.differentiable (by simp)) z.1).hasDerivAt
  have h1 : HasFDerivAt (fun z : SpaceTime N => ζ z.1)
      (deriv ζ z.1 • ContinuousLinearMap.fst ℝ ℝ (Point N)) z :=
    hζd.comp_hasFDerivAt z hz1
  have h2 : HasFDerivAt (fun z : SpaceTime N => uT z.2 + lam * (T - z.1))
      (DuT.comp (ContinuousLinearMap.snd ℝ ℝ (Point N)) +
        (-lam) • ContinuousLinearMap.fst ℝ ℝ (Point N)) z := by
    have h3 : HasFDerivAt (fun z : SpaceTime N => lam * (T - z.1))
        ((-lam) • ContinuousLinearMap.fst ℝ ℝ (Point N)) z := by
      have := ((hasFDerivAt_const T z).sub hz1).const_mul lam
      convert this using 1
      refine ContinuousLinearMap.ext fun v => ?_
      simp
    exact (hT.comp z hz2).add h3
  have h4 := (((hasFDerivAt_const (1 : ℝ) z).sub h1).mul hu).add (h1.mul h2)
  have h5 : HasFDerivAt (patchFun ζ T lam uT u) _ z := h4
  refine h5.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [patchDer, add_apply, smul_apply,
    sub_apply, ContinuousLinearMap.comp_apply, zero_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    Pi.sub_apply]
  ring

/-- **The inequality of the patched function at a point** (paper 1646-1662, with the repaired
source): if `u` has derivative `du` and `u_T` the derivative `DuT` at `z`, `-u_t + H(x,∇u) ≤ A`,
`H(x,∇u_T) ≤ B`, then `-v_t + H(x,∇v) ≤ (1-ζ) A + ζ B + E`. -/
theorem patched_inequality_at {Hx : Point N → ℝ} (hconv : ConvexOn ℝ univ Hx) {ζ : ℝ → ℝ}
    {T lam A B E : ℝ} {uT : Point N → ℝ} {u : SpaceTime N → ℝ} {du : SpaceTime N →L[ℝ] ℝ}
    {DuT : Point N →L[ℝ] ℝ} {z : SpaceTime N}
    (hu : -(du (1, 0)) + Hx (fun i => du (0, Pi.single i 1)) ≤ A)
    (hq : Hx (fun i => DuT (Pi.single i 1)) ≤ B) (hlam : lam ≤ 0) (hζ0 : 0 ≤ ζ z.1)
    (hζ1 : ζ z.1 ≤ 1) (hζ' : 0 ≤ deriv ζ z.1)
    (hE : deriv ζ z.1 * |u z - (uT z.2 + lam * (T - z.1))| ≤ E) :
    let dV := patchDer ζ T lam (uT z.2) DuT (u z) du z.1;
    -(dV (1, 0)) + Hx (fun i => dV (0, Pi.single i 1)) ≤ (1 - ζ z.1) * A + ζ z.1 * B + E := by
  intro dV
  have e1 : dV (1, 0) = (1 - ζ z.1) * du (1, 0) - deriv ζ z.1 * u z - ζ z.1 * lam +
      deriv ζ z.1 * (uT z.2 + lam * (T - z.1)) := by
    simp [dV, patchDer]; ring
  have e2 : (fun i => dV (0, Pi.single i 1)) =
      (1 - ζ z.1) • (fun i => du (0, Pi.single i 1)) + ζ z.1 • (fun i => DuT (Pi.single i 1)) := by
    funext i
    simp [dV, patchDer]
  rw [e1, e2]
  have := patch_pointwise hconv (ut := du (1, 0)) (u := u z) (w0 := uT z.2 + lam * (T - z.1))
    (p := fun i => du (0, Pi.single i 1)) (q := fun i => DuT (Pi.single i 1)) hu hq hlam hζ0 hζ1
    hζ' hE
  convert this using 2
  ring

end GomesRicciardiChallenge

end
