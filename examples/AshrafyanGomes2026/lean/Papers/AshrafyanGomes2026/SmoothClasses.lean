/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AshrafyanGomes2026.SmoothOptimality
import Papers.AshrafyanGomes2026.RecoveryAux
import Papers.AshrafyanGomes2026.ZeroEnergy
import Papers.AshrafyanGomes2026.RecoveryProduct

/-! # Smooth stream functions in the admissible classes, and the calibration of Section 6

The facts about the classes `𝒜` and `ℬ` that the examples of Section 6 of
`main_lipschitz_final.tex` use without comment:
* a function smooth on a neighbourhood of `Ω̄` is in `W^{1,1}(Ω)`, its pointwise `TD²ψ` is a
  density of the distribution `TD²ψ`, and its energy `J[ψ]` in `𝒜` is the integral of the
  pointwise intensity (`smooth_mem`);
* a smooth function is in `W^{1,1}_0(Ω)` when smooth cutoffs `ηₙ ∈ C_c^∞(Ω)`, `0 ≤ ηₙ ≤ 1`,
  equal to `1` near each point of `Ω` for large `n`, keep `ψ ∇ηₙ` bounded on `Ω`
  (`memW110_of_cutoffs`); this is how "has trace `j̄`" is checked;
* Proposition 5.8 under the hypotheses its proof uses, `Ω` open, bounded and Lipschitz
  (`smooth_optimality_of_lipschitz`; the proof is the one of `smooth_optimality`), and its use in
  Section 6: a `ψ ∈ 𝒜` with an `L¹` density `g` of `TD²ψ` and `Z · g = |g|` a.e. minimizes `J`
  on `𝒜` and `𝒥` on `ℬ` (`calibration_isMin`). -/

noncomputable section

namespace CrowdCollision

namespace Examples

open Real Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff

variable {Ω : Set (ℝ × ℝ)}

/-! ### Smooth functions -/

/-- `∫_Ω ψ ∂²Φ = ∫_Ω ∂²ψ Φ` for a smooth `ψ` and a test function `Φ`, for the second derivative
`∂_a ∂_b`, written with the weak gradients of `ψ` and of its derivatives. -/
theorem integral_mul_dd {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {Φ : ℝ × ℝ → ℝ}
    (hΦ : IsTestFn Ω Φ) :
    (∫ p in Ω, ψ p * dx (dy Φ) p = ∫ p in Ω, dx (dy ψ) p * Φ p) ∧
    (∫ p in Ω, ψ p * dx (dx Φ) p = ∫ p in Ω, dx (dx ψ) p * Φ p) ∧
    (∫ p in Ω, ψ p * dy (dy Φ) p = ∫ p in Ω, dy (dy ψ) p * Φ p) := by
  have hx := Relaxed.contDiff_dx hψ
  have hy := Relaxed.contDiff_dy hψ
  have tx := Relaxed.isTestFn_dx hΦ
  have ty := Relaxed.isTestFn_dy hΦ
  refine ⟨?_, ?_, ?_⟩
  · rw [(Relaxed.hasWeakGrad_smooth (Ω := Ω) hψ _ ty).1,
      (Relaxed.hasWeakGrad_smooth (Ω := Ω) hx _ hΦ).2, neg_neg]
    congr 1
    funext p
    rw [SmoothOpt.dx_dy_comm_C2 (SmoothOpt.contDiff_two_of_infty hψ) p]
  · rw [(Relaxed.hasWeakGrad_smooth (Ω := Ω) hψ _ tx).1,
      (Relaxed.hasWeakGrad_smooth (Ω := Ω) hx _ hΦ).1, neg_neg]
  · rw [(Relaxed.hasWeakGrad_smooth (Ω := Ω) hψ _ ty).2,
      (Relaxed.hasWeakGrad_smooth (Ω := Ω) hy _ hΦ).2, neg_neg]

/-- A smooth function is in `W^{1,1}(Ω)` of a bounded `Ω`. -/
theorem memW11_of_contDiff (hb : Bornology.IsBounded Ω) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) : MemW11 Ω ψ :=
  ⟨integrableOn_of_continuous hb hψ.continuous, dx ψ, dy ψ,
    integrableOn_of_continuous hb (Relaxed.contDiff_dx hψ).continuous,
    integrableOn_of_continuous hb (Relaxed.contDiff_dy hψ).continuous,
    Relaxed.hasWeakGrad_smooth hψ⟩

/-- The pointwise `TD²ψ` of a smooth function is a density of the distribution `TD²ψ`. -/
theorem hasTD2Density_of_contDiff (hb : Bornology.IsBounded Ω) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) :
    HasTD2Density Ω ψ (fun p => (TD2 ψ p).1) (fun p => (TD2 ψ p).2) := by
  have c1 : Continuous (dx (dy ψ)) :=
    (Relaxed.contDiff_dx (Relaxed.contDiff_dy hψ)).continuous
  have c2 : Continuous (dx (dx ψ)) :=
    (Relaxed.contDiff_dx (Relaxed.contDiff_dx hψ)).continuous
  have c3 : Continuous (dy (dy ψ)) :=
    (Relaxed.contDiff_dy (Relaxed.contDiff_dy hψ)).continuous
  have hψi := integrableOn_of_continuous hb hψ.continuous
  have k1 := integrableOn_of_continuous hb c1
  have k2 := integrableOn_of_continuous hb c2
  have k3 := integrableOn_of_continuous hb c3
  refine ⟨k1.const_mul 2, k2.sub k3, fun Φ₁ Φ₂ h1 h2 => ?_⟩
  obtain ⟨e1, -, -⟩ := integral_mul_dd (Ω := Ω) hψ h1
  obtain ⟨-, f2, f3⟩ := integral_mul_dd (Ω := Ω) hψ h2
  have i1 := Relaxed.tf_integrableOn_mul (Relaxed.isTestFn_dx (Relaxed.isTestFn_dy h1)) hψi
  have i2 := Relaxed.tf_integrableOn_mul (Relaxed.isTestFn_dx (Relaxed.isTestFn_dx h2)) hψi
  have i3 := Relaxed.tf_integrableOn_mul (Relaxed.isTestFn_dy (Relaxed.isTestFn_dy h2)) hψi
  have j1 := Relaxed.tf_integrableOn_mul h1 k1
  have j2 := Relaxed.tf_integrableOn_mul h2 k2
  have j3 := Relaxed.tf_integrableOn_mul h2 k3
  have i23 : IntegrableOn (fun p => ψ p * dx (dx Φ₂) p - ψ p * dy (dy Φ₂) p) Ω := i2.sub i3
  have j23 : IntegrableOn (fun p => dx (dx ψ) p * Φ₂ p - dy (dy ψ) p * Φ₂ p) Ω := j2.sub j3
  unfold TD2Pairing
  calc ∫ p in Ω, ψ p * (2 * dx (dy Φ₁) p + (dx (dx Φ₂) p - dy (dy Φ₂) p))
      = ∫ p in Ω, (2 * (ψ p * dx (dy Φ₁) p) +
          (ψ p * dx (dx Φ₂) p - ψ p * dy (dy Φ₂) p)) := by
        congr 1; funext p; ring
    _ = 2 * (∫ p in Ω, ψ p * dx (dy Φ₁) p) +
          ((∫ p in Ω, ψ p * dx (dx Φ₂) p) - ∫ p in Ω, ψ p * dy (dy Φ₂) p) := by
        rw [integral_add (i1.const_mul 2) i23, integral_const_mul, integral_sub i2 i3]
    _ = 2 * (∫ p in Ω, dx (dy ψ) p * Φ₁ p) +
          ((∫ p in Ω, dx (dx ψ) p * Φ₂ p) - ∫ p in Ω, dy (dy ψ) p * Φ₂ p) := by
        rw [e1, f2, f3]
    _ = ∫ p in Ω, ((TD2 ψ p).1 * Φ₁ p + (TD2 ψ p).2 * Φ₂ p) := by
        rw [← integral_const_mul, ← integral_sub j2 j3,
          ← integral_add (j1.const_mul 2) j23]
        congr 1; funext p; simp only [TD2]; ring

/-- For a density given by the pointwise `TD²ψ`, the energy `J[ψ]` in `𝒜` is the integral of the
pointwise intensity. -/
theorem energyA_eq_denseEnergy (hΩ : IsOpen Ω) {ψ : ℝ × ℝ → ℝ}
    (h : HasTD2Density Ω ψ (fun p => (TD2 ψ p).1) (fun p => (TD2 ψ p).2)) :
    energyA Ω ψ = denseEnergy Ω ψ := by
  rw [energyA_eq hΩ h, denseEnergy, ← integral_const_mul]
  rfl

/-! ### Functions that agree on `Ω` -/

theorem memW11_congr (hΩ : IsOpen Ω) {ψ ψ' : ℝ × ℝ → ℝ} (h : EqOn ψ ψ' Ω)
    (h' : MemW11 Ω ψ') : MemW11 Ω ψ := by
  obtain ⟨hi, g₁, g₂, h₁, h₂, hg⟩ := h'
  refine ⟨hi.congr_fun h.symm hΩ.measurableSet, g₁, g₂, h₁, h₂, fun φ hφ => ?_⟩
  obtain ⟨a, b⟩ := hg φ hφ
  have e : ∀ f : ℝ × ℝ → ℝ, ∫ p in Ω, ψ p * f p = ∫ p in Ω, ψ' p * f p := fun f =>
    setIntegral_congr_fun hΩ.measurableSet fun p hp => by simp only [h hp]
  exact ⟨(e _).trans a, (e _).trans b⟩

theorem hasTD2Density_congr (hΩ : IsOpen Ω) {ψ ψ' g₁ g₂ g₁' g₂' : ℝ × ℝ → ℝ}
    (h : EqOn ψ ψ' Ω) (hg₁ : EqOn g₁ g₁' Ω) (hg₂ : EqOn g₂ g₂' Ω)
    (h' : HasTD2Density Ω ψ' g₁' g₂') : HasTD2Density Ω ψ g₁ g₂ := by
  obtain ⟨i₁, i₂, hp⟩ := h'
  refine ⟨i₁.congr_fun hg₁.symm hΩ.measurableSet, i₂.congr_fun hg₂.symm hΩ.measurableSet,
    fun Φ₁ Φ₂ h1 h2 => ?_⟩
  have e1 : TD2Pairing Ω ψ Φ₁ Φ₂ = TD2Pairing Ω ψ' Φ₁ Φ₂ :=
    setIntegral_congr_fun hΩ.measurableSet fun p hp => by simp only [h hp]
  rw [e1, hp Φ₁ Φ₂ h1 h2]
  exact setIntegral_congr_fun hΩ.measurableSet fun p hp => by simp only [hg₁ hp, hg₂ hp]

/-- `TD²` sees only the values on an open set. -/
theorem eqOn_TD2 (hΩ : IsOpen Ω) {ψ ψ' : ℝ × ℝ → ℝ} (h : EqOn ψ ψ' Ω) :
    EqOn (TD2 ψ) (TD2 ψ') Ω := fun p hp => by
  simp only [TD2, eqOn_dx hΩ (eqOn_dy hΩ h) hp, eqOn_dx hΩ (eqOn_dx hΩ h) hp,
    eqOn_dy hΩ (eqOn_dy hΩ h) hp]

/-- A smooth function on an open `U`, times a smooth cutoff supported in `U`, is smooth. -/
theorem contDiff_cutoff_mul_infty {χ ψ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hχ : ContDiff ℝ ∞ χ)
    (hU : IsOpen U) (hs : tsupport χ ⊆ U) (hψ : ContDiffOn ℝ ∞ ψ U) :
    ContDiff ℝ ∞ (fun p => χ p * ψ p) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.mul (hψ.contDiffAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport χ := fun h => hx (hs h)
    have : (fun p => χ p * ψ p) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- **A function smooth on a neighbourhood of `Ω̄`** is in `W^{1,1}(Ω)`, its pointwise `TD²ψ` is a
density of `TD²ψ`, and `J[ψ]` is the integral of the pointwise intensity. -/
theorem smooth_mem (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ U) :
    MemW11 Ω ψ ∧ HasTD2Density Ω ψ (fun p => (TD2 ψ p).1) (fun p => (TD2 ψ p).2) ∧
      energyA Ω ψ = denseEnergy Ω ψ := by
  obtain ⟨χ, hχ, -, hχU, -, hχ1⟩ := Relaxed.compact_cutoff hb.isCompact_closure hU hΩU
  set ψ' : ℝ × ℝ → ℝ := fun p => χ p * ψ p
  have hψ' : ContDiff ℝ ∞ ψ' := contDiff_cutoff_mul_infty hχ hU hχU hψ
  have heq : EqOn ψ ψ' Ω := fun p hp => by simp [ψ', hχ1 p (subset_closure hp)]
  have hT := eqOn_TD2 hΩ heq
  have hd : HasTD2Density Ω ψ (fun p => (TD2 ψ p).1) (fun p => (TD2 ψ p).2) :=
    hasTD2Density_congr hΩ heq (fun p hp => by simp only [hT hp])
      (fun p hp => by simp only [hT hp]) (hasTD2Density_of_contDiff hb hψ')
  exact ⟨memW11_congr hΩ heq (memW11_of_contDiff hb hψ'), hd, energyA_eq_denseEnergy hΩ hd⟩

/-! ### `W^{1,1}_0` by cutoffs -/

/-- **Zero trace by cutoffs.** A smooth `u` is in `W^{1,1}_0(Ω)` of a bounded `Ω` if there are
cutoffs `ηₙ ∈ C_c^∞(Ω)` with `0 ≤ ηₙ ≤ 1`, equal to `1` near each point of `Ω` for large `n`,
such that `u ∂_xηₙ` and `u ∂_yηₙ` are bounded on `Ω` uniformly in `n`: then `ηₙ u → u` in
`W^{1,1}(Ω)` by dominated convergence. -/
theorem memW110_of_cutoffs (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) {η : ℕ → ℝ × ℝ → ℝ} (hη : ∀ n, IsTestFn Ω (η n))
    (h01 : ∀ n p, 0 ≤ η n p ∧ η n p ≤ 1)
    (hone : ∀ p ∈ Ω, ∀ᶠ n in atTop, η n =ᶠ[𝓝 p] fun _ => 1) {B : ℝ}
    (hB : ∀ n, ∀ p ∈ Ω, |u p * dx (η n) p| ≤ B ∧ |u p * dy (η n) p| ≤ B) :
    MemW110 Ω u := by
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have cdx : Continuous (dx u) := (Relaxed.contDiff_dx hu).continuous
  have cdy : Continuous (dy u) := (Relaxed.contDiff_dy hu).continuous
  set φ : ℕ → ℝ × ℝ → ℝ := fun n p => η n p * u p with hφdef
  have hφt : ∀ n, IsTestFn Ω (φ n) := fun n =>
    ⟨(hη n).1.mul hu, (hη n).2.1.mul_right, (tsupport_mul_subset_left).trans (hη n).2.2⟩
  have hηd : ∀ n, Differentiable ℝ (η n) := fun n => (hη n).1.differentiable (by simp)
  have edx : ∀ n p, dx (φ n) p - dx u p = u p * dx (η n) p + (η n p - 1) * dx u p := by
    intro n p
    simp only [φ]
    rw [Relaxed.dx_mul (hηd n) hud]
    ring
  have edy : ∀ n p, dy (φ n) p - dy u p = u p * dy (η n) p + (η n p - 1) * dy u p := by
    intro n p
    simp only [φ]
    rw [Relaxed.dy_mul (hηd n) hud]
    ring
  have e0 : ∀ n p, φ n p - u p = (η n p - 1) * u p := fun n p => by simp only [φ]; ring
  have hη1 : ∀ n p, |η n p - 1| ≤ 1 := fun n p => by
    rw [abs_le]; constructor <;> linarith [(h01 n p).1, (h01 n p).2]
  refine ⟨integrableOn_of_continuous hb hu.continuous, dx u, dy u,
    integrableOn_of_continuous hb cdx, integrableOn_of_continuous hb cdy, φ, hφt, ?_⟩
  set F : ℕ → ℝ × ℝ → ℝ := fun n p =>
    |φ n p - u p| + |dx (φ n) p - dx u p| + |dy (φ n) p - dy u p| with hF
  have hlim : Tendsto (fun n => ∫ p in Ω, F n p) atTop (𝓝 (∫ p in Ω, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p => |u p| + (B + |dx u p|) + (B + |dy u p|)) (fun n => ?_) ?_ (fun n => ?_) ?_
    · have h1 : Continuous (φ n) := (hφt n).1.continuous
      have h2 : Continuous (dx (φ n)) := (Relaxed.contDiff_dx (hφt n).1).continuous
      have h3 : Continuous (dy (φ n)) := (Relaxed.contDiff_dy (hφt n).1).continuous
      exact (((h1.sub hu.continuous).abs.add (h2.sub cdx).abs).add
        (h3.sub cdy).abs).aestronglyMeasurable
    · exact integrableOn_of_continuous hb ((hu.continuous.abs.add
        (continuous_const.add cdx.abs)).add (continuous_const.add cdy.abs))
    · refine ae_restrict_of_forall_mem hΩ.measurableSet fun p hp => ?_
      have hF0 : 0 ≤ F n p := by positivity
      rw [Real.norm_of_nonneg hF0]
      simp only [F]
      rw [e0, edx, edy]
      have a1 : |(η n p - 1) * u p| ≤ |u p| := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hη1 n p))
      have a2 : |u p * dx (η n) p + (η n p - 1) * dx u p| ≤ B + |dx u p| := by
        refine (abs_add_le _ _).trans (add_le_add (hB n p hp).1 ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hη1 n p)
      have a3 : |u p * dy (η n) p + (η n p - 1) * dy u p| ≤ B + |dy u p| := by
        refine (abs_add_le _ _).trans (add_le_add (hB n p hp).2 ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hη1 n p)
      linarith
    · refine ae_restrict_of_forall_mem hΩ.measurableSet fun p hp => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hone p hp] with n hn
      have v1 : η n p = 1 := hn.self_of_nhds
      have v2 : dx (η n) p = 0 := Relaxed.dx_eq_zero_of_eventuallyEq hn
      have v3 : dy (η n) p = 0 := Relaxed.dy_eq_zero_of_eventuallyEq hn
      simp only [F]
      rw [e0, edx, edy, v1, v2, v3]
      simp
  simpa using hlim


/-! ### Proposition 5.8 and the calibration -/

/-- **Proposition 5.8** under the hypotheses its proof uses: `Ω` open, bounded and with a
Lipschitz boundary. The statement and the proof are those of `smooth_optimality`, which assumes
A2–A3 in full; the lifting enters only through the classes. -/
theorem smooth_optimality_of_lipschitz {ψb : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {Z₁ Z₂ : ℝ × ℝ → ℝ}
    (hZ₁ : ContDiffOn ℝ 2 Z₁ U) (hZ₂ : ContDiffOn ℝ 2 Z₂ U)
    (hZ : ∀ p ∈ closure Ω, Z₁ p ^ 2 + Z₂ p ^ 2 ≤ 1)
    (hint : ∀ p ∈ Ω, 2 * dx (dy Z₁) p + (dx (dx Z₂) p - dy (dy Z₂) p) = 0)
    {ν : Plane → Plane} (hν : IsOutwardNormal Ω ν)
    (hbdry : ∀ᵐ y ∂(arclength.restrict (frontier (toPlane '' Ω))),
      2 * Z₁ (y 0, y 1) * (ν y 0) * (ν y 1) +
        Z₂ (y 0, y 1) * ((ν y 0) ^ 2 - (ν y 1) ^ 2) = 0) :
    (∀ h, MemW110 Ω h → ∀ μ, RepresentsTD2 Ω h μ → measurePairing μ Z₁ Z₂ = 0) ∧
    ∀ ψ ∈ classB Ω ψb, ∀ μ, RepresentsTD2 Ω ψ μ →
      measurePairing μ Z₁ Z₂ = (TD2Variation Ω ψ).toReal →
        (∀ χ ∈ classB Ω ψb, energyB Ω ψ ≤ energyB Ω χ) ∧
        (ψ ∈ classA Ω ψb → ∀ χ ∈ classA Ω ψb, energyA Ω ψ ≤ energyA Ω χ) := by
  have part1 : ∀ h, MemW110 Ω h → ∀ μ, RepresentsTD2 Ω h μ → measurePairing μ Z₁ Z₂ = 0 :=
    fun h hh μ hμ => SmoothOpt.pairing_eq_zero hΩ hb hL hU hΩU hZ₁ hZ₂ hint hν hbdry hh hμ
  refine ⟨part1, fun ψ hψ μψ hμψ hpair => ?_⟩
  have hmin : ∀ χ ∈ classB Ω ψb, energyB Ω ψ ≤ energyB Ω χ := by
    intro χ hχ
    obtain ⟨μχ, hμχ⟩ := ((representsTD2_iff hΩ hχ.1).1.1) hχ.2.1
    have hh : MemW110 Ω (fun p => χ p - ψ p) := by
      have := hχ.2.2.sub hψ.2.2
      have e : (fun p => (χ p - ψb p) - (ψ p - ψb p)) = fun p => χ p - ψ p := by
        funext p; ring
      rwa [e] at this
    have hrep := SmoothOpt.representsTD2_sub hχ.1.1 hψ.1.1 hμχ hμψ
    have h0 := part1 _ hh _ hrep
    have hf : MeasureTheory.IsFiniteMeasure μχ.variation := ⟨hμχ.1⟩
    have hf' : MeasureTheory.IsFiniteMeasure μψ.variation := ⟨hμψ.1⟩
    rw [SmoothOpt.measurePairing_sub_Z hb hU hΩU hZ₁ hZ₂ hμχ.2.1 hμψ.2.1 hrep.2.1] at h0
    have hle := SmoothOpt.measurePairing_le hb hU hΩU hZ₁ hZ₂ hZ hμχ.2.1
    rw [(representsTD2_iff hΩ hχ.1).2.1 μχ hμχ] at hle
    have hreal : (TD2Variation Ω ψ).toReal ≤ (TD2Variation Ω χ).toReal := by
      rw [← hpair]
      linarith
    have hvar : TD2Variation Ω ψ ≤ TD2Variation Ω χ :=
      (ENNReal.toReal_le_toReal hψ.2.1.ne hχ.2.1.ne).1 hreal
    unfold energyB
    exact mul_le_mul' le_rfl hvar
  refine ⟨hmin, fun hψA χ hχA => ?_⟩
  have h1 := hmin χ (Relaxed.classA_subset_classB hΩ hχA)
  rw [energyB_eq_energyA hΩ hψA, energyB_eq_energyA hΩ hχA] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (SmoothOpt.energyA_nonneg Ω χ)).1 h1

/-- The pairing of the measure `g dx` with a bounded continuous field. -/
theorem measurePairing_densityMeasure_of_bounded {g₁ g₂ Φ₁ Φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IntegrableOn g₁ Ω) (h₂ : IntegrableOn g₂ Ω) (c₁ : Continuous Φ₁) (c₂ : Continuous Φ₂)
    {C : ℝ} (hC₁ : ∀ p, |Φ₁ p| ≤ C) (hC₂ : ∀ p, |Φ₂ p| ≤ C) :
    measurePairing (Relaxed.densityMeasure Ω g₁ g₂) Φ₁ Φ₂ =
      ∫ p in Ω, (g₁ p * Φ₁ p + g₂ p * Φ₂ p) := by
  have hv := Relaxed.integrable_fld h₁ h₂
  have key : ∀ Φ : ℝ × ℝ → ℝ, Continuous Φ → (∀ p, |Φ p| ≤ C) → ∀ i : Fin 2,
      (∫ᵛ x, Φ x ∂•(Relaxed.densityMeasure Ω g₁ g₂)) i =
        ∫ p in Ω, Φ p * Relaxed.fld g₁ g₂ p i := by
    intro Φ hΦ hC i
    have hi : Integrable (fun x => Φ x • Relaxed.fld g₁ g₂ x) (volume.restrict Ω) :=
      hv.bdd_smul C hΦ.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by simpa using hC x)
    unfold Relaxed.densityMeasure
    rw [AnalysisBase.FunctionalAnalysis.integral_withDensity_vector (volume.restrict Ω)
      (Relaxed.fld g₁ g₂) hv Φ hΦ.measurable ⟨C, fun x => by simpa using hC x⟩]
    calc (∫ x in Ω, Φ x • Relaxed.fld g₁ g₂ x) i =
          ∫ x in Ω, (Φ x • Relaxed.fld g₁ g₂ x) i :=
          ((EuclideanSpace.proj i).integral_comp_comm hi).symm
      _ = ∫ p in Ω, Φ p * Relaxed.fld g₁ g₂ p i := by simp
  have i1 : IntegrableOn (fun p => g₁ p * Φ₁ p) Ω :=
    h₁.mul_bdd c₁.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by simpa using hC₁ p)
  have i2 : IntegrableOn (fun p => g₂ p * Φ₂ p) Ω :=
    h₂.mul_bdd c₂.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by simpa using hC₂ p)
  unfold measurePairing
  rw [key Φ₁ c₁ hC₁ 0, key Φ₂ c₂ hC₂ 1]
  simp only [Relaxed.fld_zero, Relaxed.fld_one]
  rw [← integral_add (i1.congr (ae_of_all _ fun p => by ring))
    (i2.congr (ae_of_all _ fun p => by ring))]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only
  ring

/-- **The calibration of Section 6.** Under the hypotheses of Proposition 5.8 on `Z`, a `ψ ∈ 𝒜`
with a density `g` of `TD²ψ` such that `Z · g = |g|` on `Ω` minimizes `J` on `𝒜` and `𝒥` on `ℬ`:
the measure `g dx` represents `TD²ψ`, and `∫ Z · g = ∫ |g| = |TD²ψ|(Ω)`. -/
theorem calibration_isMin {ψb ψ g₁ g₂ : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {Z₁ Z₂ : ℝ × ℝ → ℝ}
    (hZ₁ : ContDiffOn ℝ 2 Z₁ U) (hZ₂ : ContDiffOn ℝ 2 Z₂ U)
    (hZ : ∀ p ∈ closure Ω, Z₁ p ^ 2 + Z₂ p ^ 2 ≤ 1)
    (hint : ∀ p ∈ Ω, 2 * dx (dy Z₁) p + (dx (dx Z₂) p - dy (dy Z₂) p) = 0)
    {ν : Plane → Plane} (hν : IsOutwardNormal Ω ν)
    (hbdry : ∀ᵐ y ∂(arclength.restrict (frontier (toPlane '' Ω))),
      2 * Z₁ (y 0, y 1) * (ν y 0) * (ν y 1) +
        Z₂ (y 0, y 1) * ((ν y 0) ^ 2 - (ν y 1) ^ 2) = 0)
    (hψ : ψ ∈ classA Ω ψb) (hg : HasTD2Density Ω ψ g₁ g₂)
    (hcal : ∀ p ∈ Ω, Z₁ p * g₁ p + Z₂ p * g₂ p = √(g₁ p ^ 2 + g₂ p ^ 2)) :
    (∀ χ ∈ classA Ω ψb, energyA Ω ψ ≤ energyA Ω χ) ∧
    (∀ χ ∈ classB Ω ψb, energyB Ω ψ ≤ energyB Ω χ) := by
  obtain ⟨h₁, h₂, hpair⟩ := hg
  set μ := Relaxed.densityMeasure Ω g₁ g₂
  have hv := Relaxed.integrable_fld h₁ h₂
  have hfin : μ.variation Set.univ < ⊤ := by
    rw [Relaxed.variation_densityMeasure h₁ h₂ _ MeasurableSet.univ, Measure.restrict_univ]
    exact hv.hasFiniteIntegral
  have h0 : μ.variation Ωᶜ = 0 := by
    rw [Relaxed.variation_densityMeasure h₁ h₂ _ hΩ.measurableSet.compl]
    refine setLIntegral_measure_zero _ _ ?_
    rw [Measure.restrict_apply hΩ.measurableSet.compl]
    simp
  have hrep : RepresentsTD2 Ω ψ μ := ⟨hfin, h0, fun Φ₁ Φ₂ hΦ₁ hΦ₂ => by
    rw [hpair Φ₁ Φ₂ hΦ₁ hΦ₂, Relaxed.measurePairing_densityMeasure h₁ h₂ hΦ₁ hΦ₂]⟩
  have hint' : 0 ≤ ∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2) :=
    setIntegral_nonneg hΩ.measurableSet fun p _ => Real.sqrt_nonneg _
  have hvar : TD2Variation Ω ψ = ENNReal.ofReal (∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2)) := by
    rw [← (representsTD2_iff hΩ hψ.1).2.1 μ hrep,
      Relaxed.variation_densityMeasure h₁ h₂ _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_norm_eq_lintegral_enorm hv]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [← Real.sqrt_sq (norm_nonneg (Relaxed.fld g₁ g₂ p)), Relaxed.norm_fld_sq]
  obtain ⟨Y₁, Y₂, cY₁, cY₂, kY₁, kY₂, eY₁, eY₂⟩ :=
    SmoothOpt.exists_cutoff_field hb hU hΩU hZ₁ hZ₂
  obtain ⟨C₁, hC₁⟩ := (cY₁.continuous.bounded_above_of_compact_support kY₁)
  obtain ⟨C₂, hC₂⟩ := (cY₂.continuous.bounded_above_of_compact_support kY₂)
  have hpairZ : measurePairing μ Z₁ Z₂ = (TD2Variation Ω ψ).toReal := by
    rw [SmoothOpt.measurePairing_congr h0 (fun p hp => (eY₁ p (subset_closure hp)).symm)
      (fun p hp => (eY₂ p (subset_closure hp)).symm),
      measurePairing_densityMeasure_of_bounded h₁ h₂ cY₁.continuous cY₂.continuous
        (C := max C₁ C₂) (fun p => by simpa using (hC₁ p).trans (le_max_left _ _))
        (fun p => by simpa using (hC₂ p).trans (le_max_right _ _)),
      hvar, ENNReal.toReal_ofReal hint']
    refine setIntegral_congr_fun hΩ.measurableSet fun p hp => ?_
    rw [eY₁ p (subset_closure hp), eY₂ p (subset_closure hp), ← hcal p hp]
    ring
  obtain ⟨hB, hA⟩ := (smooth_optimality_of_lipschitz (ψb := ψb) hΩ hb hL hU hΩU hZ₁ hZ₂ hZ hint
    hν hbdry).2 ψ (Relaxed.classA_subset_classB hΩ hψ) μ hrep hpairZ
  exact ⟨hA hψ, hB⟩

end Examples

end CrowdCollision
