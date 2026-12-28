/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceLimit

/-!
# The limit pair belongs to `𝒦`, the distributional inequality (packet P9, paper 1943–1957, E11)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

`limit_admissible`: the pair `(v̄, ᾱ)` of the limit of `weak_limits` (with the traces of the BV
structure `HasBoxBV`) is admissible for the relaxed problem. The Hamilton–Jacobi inequality
`eq:distribution` is the limit of the inequalities of the smooth pairs `(v_k, α_k)`
(`relaxedDataSrc_admissible`): `∫ v_k φ_t → ∫ v̄ φ_t` (`L¹`), `∫ α_k φ → ∫ ᾱ φ` (weak `L^{q'}`),
`∫ H(x,∇v̄) φ ≤ liminf ∫ H(x,∇v_k) φ` (`H_lsc_limit`); the terminal inequality is the integrated
one-sided consequence of the compactness theorem (`terminal_ae_le`), no equality is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026 AnalysisBase.Convex
open AnalysisBase.BoundedVariation AnalysisBase.Sobolev.BoxSobolev

namespace GomesRicciardiChallenge

section Admissible

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ} {q r C : ℝ}

/-- **`(v̄, ᾱ) ∈ 𝒦`** (1943–1957). -/
theorem limit_admissible [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal (conjExp q))]
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) {w : ℕ → C1Cyl a b T}
    (hw : ∀ m, w m ∈ termSet a b T uT)
    {vb : SpaceTime (n + 1) → ℝ} {g : SpaceTime (n + 1) → Point (n + 1)}
    {τ : SignedMeasure (SpaceTime (n + 1))} {v0 vEnd : Point (n + 1) → ℝ}
    {vLat : SpaceTime (n + 1) → ℝ}
    {G : Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal r) (cylMeasure a b T)}
    {A : Lp ℝ (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)}
    (hbv : HasBoxBV a b T vb g τ v0 vEnd vLat)
    (hL1 : Tendsto (fun m => ∫ z, |(w m).val z - vb z| ∂(cylMeasure a b T)) atTop (𝓝 0))
    (hterm : ∀ f' : Point (n + 1) → ℝ, ContDiff ℝ 1 f' → (∀ y ∈ Icc a b, 0 ≤ f' y) →
      (∫ x, vEnd x * f' x ∂(boxMeasure a b)) ≤ ∫ x, uT x * f' x ∂(boxMeasure a b))
    (hGg : ∀ᵐ z ∂(cylMeasure a b T), G z = WithLp.toLp 2 (g z))
    (hGw : ∀ ℓ : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin (n + 1))) (ENNReal.ofReal r)
          (cylMeasure a b T)),
        Tendsto (fun m => ℓ ((memLp_grad_toLp (w m) r).toLp _)) atTop (𝓝 (ℓ G)))
    (hAw : ∀ ℓ : StrongDual ℝ (Lp ℝ (ENNReal.ofReal (conjExp q)) (cylMeasure a b T)),
        Tendsto (fun m => ℓ ((clipSrc_memLp hp (w m)).toLp _)) atTop (𝓝 (ℓ A))) :
    (({ v := vb, α := ⇑A, g := g, τ := τ, u0 := v0, uEnd := vEnd, uLat := vLat } :
      RelaxedData (n + 1))).IsAdmissible a b T H uT q r := by
  classical
  have hgm : ∀ i, MemLp (fun z => g z i) (ENNReal.ofReal r) (cylMeasure a b T) :=
    fun i => memLp_grad_of_weak hGg i
  refine ⟨isAnisoBV_iff_hasBoxBV.2 hbv, Lp.memLp A, hgm, ?_,
    terminal_ae_le hp hbv.integrable_uEnd hterm⟩
  intro φ hφ0
  have hsm : ∀ m, (relaxedDataSrc H (w m) (clipSrc f H (w m))).IsAdmissible a b T H uT q r :=
    fun m => relaxedDataSrc_admissible hp (w m) (hw m) (clipSrc_memLp hp (w m))
      (Eventually.of_forall fun z => le_clipSrc (w m) z)
  have hjm : ∀ m, Integrable (fun z => H z.2 ((w m).grad z) * φ.toFun z) (cylMeasure a b T) ∧
      (∫ z, ((w m).val z * φ.dt z + H z.2 ((w m).grad z) * φ.toFun z) ∂(cylMeasure a b T)) ≤
        (∫ z, clipSrc f H (w m) z * φ.toFun z ∂(cylMeasure a b T)) +
          ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b) := fun m => (hsm m).hj φ hφ0
  have hwu : ∀ m, Integrable (w m).val (cylMeasure a b T) := fun m => (hsm m).bv.integrable_u
  obtain ⟨Md, hMd⟩ := boxCylinder_ae_bound (a := a) (b := b) (T := T) φ.continuous_dt
  obtain ⟨Mφ, hMφ⟩ := boxCylinder_ae_bound (a := a) (b := b) (T := T) φ.continuous
  have hHg : Integrable (fun z => H z.2 (g z) * φ.toFun z) (cylMeasure a b T) :=
    (H_integrable hp hgm).mul_bdd φ.continuous.aestronglyMeasurable hMφ
  refine ⟨hHg, ?_⟩
  -- the limits
  have hψ : MemLp φ.toFun ⊤ (cylMeasure a b T) := memLp_top_of_continuous φ.continuous
  have h1 : Tendsto (fun m => ∫ z, clipSrc f H (w m) z * φ.toFun z ∂(cylMeasure a b T)) atTop
      (𝓝 (∫ z, A z * φ.toFun z ∂(cylMeasure a b T))) := by
    have := hAw (lpPairingTop (cylMeasure a b T) hψ)
    simp only [lpPairingTop_apply] at this
    refine this.congr fun m => integral_congr_ae ?_
    filter_upwards [(clipSrc_memLp hp (w m)).coeFn_toLp] with z hz
    rw [hz]
  have h2 : Tendsto (fun m => ∫ z, (w m).val z * φ.dt z ∂(cylMeasure a b T)) atTop
      (𝓝 (∫ z, vb z * φ.dt z ∂(cylMeasure a b T))) :=
    tendsto_integral_mul_of_L1 hwu hbv.integrable_u φ.continuous_dt.aestronglyMeasurable hMd hL1
  set U : ℝ := ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b) with hU
  have hc : Tendsto (fun m => ((∫ z, clipSrc f H (w m) z * φ.toFun z ∂(cylMeasure a b T)) + U) -
      ∫ z, (w m).val z * φ.dt z ∂(cylMeasure a b T)) atTop
      (𝓝 (((∫ z, A z * φ.toFun z ∂(cylMeasure a b T)) + U) -
        ∫ z, vb z * φ.dt z ∂(cylMeasure a b T))) :=
    (h1.add tendsto_const_nhds).sub h2
  have hle : ∀ m, ∫ z, H z.2 ((w m).grad z) * φ.toFun z ∂(cylMeasure a b T) ≤
      ((∫ z, clipSrc f H (w m) z * φ.toFun z ∂(cylMeasure a b T)) + U) -
        ∫ z, (w m).val z * φ.dt z ∂(cylMeasure a b T) := fun m => by
    obtain ⟨hI, hineq⟩ := hjm m
    rw [integral_add (φ.integrable_mul_dt a b T (hwu m)) hI] at hineq
    linarith
  have hlsc := H_lsc_limit hp φ hφ0 hGg hgm hGw (fun m => (hjm m).1) (Eventually.of_forall hle) hc
  have hvd : Integrable (fun z => vb z * φ.dt z) (cylMeasure a b T) :=
    φ.integrable_mul_dt a b T hbv.integrable_u
  rw [integral_add hvd hHg]
  linarith

end Admissible

end GomesRicciardiChallenge
end
