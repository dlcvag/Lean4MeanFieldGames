/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.ConvexRellich
import AnalysisBase.Lp.VectorWeakCompactness

/-!
# Rellich's theorem with identification of the weak limit

For `1 < p < ∞` and a bounded sequence `(uₙ, gₙ)` in `W^{1,p}(Ω)`, `Ω` a bounded convex `C²`
domain, a subsequence satisfies `uₙ → v` strongly in `L^p(Ω)` and `gₙ ⇀ gv` weakly in `L^p(Ω)`
(tested against every `L^{p'}(Ω)` function), and `(v, gv) ∈ W^{1,p}(Ω)`: the strong limit has the
weak limit of the gradients as its weak gradient.

The weak compactness of `(gₙ)` is the one of `L^p(Ω; ℝᵈ)`
(`exists_subseq_weakly_tendsto_lp_vector`), applied to the coordinates of `gₙ` in an orthonormal
basis; the closedness of the graph is `MemW1pOn.of_weak_lp`.

* `rellich_convex_weak`: the statement.
-/

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal NNReal InnerProductSpace

namespace AnalysisBase.Sobolev.OpenWeak

open AnalysisBase.Domains AnalysisBase.Lp

noncomputable section

set_option linter.unusedSectionVars false

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ}

/-- The coordinates of a covector `E →L[ℝ] ℝ` in an orthonormal basis, as a continuous linear
map into `ℝᵈ`. -/
def covecCoord (b : OrthonormalBasis (Fin d) ℝ E) : (E →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).comp
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (b i))

/-- The covector with given coordinates in an orthonormal basis. -/
def covecAssemble (b : OrthonormalBasis (Fin d) ℝ E) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (E →L[ℝ] ℝ) :=
  ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (innerSL ℝ (b i))

theorem covecCoord_apply (b : OrthonormalBasis (Fin d) ℝ E) (A : E →L[ℝ] ℝ) (i : Fin d) :
    covecCoord b A i = A (b i) := by
  simp [covecCoord]

theorem covecAssemble_apply (b : OrthonormalBasis (Fin d) ℝ E) (y : EuclideanSpace ℝ (Fin d))
    (w : E) : covecAssemble b y w = ∑ i, y i * ⟪b i, w⟫_ℝ := by
  simp [covecAssemble]

theorem covecAssemble_covecCoord (b : OrthonormalBasis (Fin d) ℝ E) (A : E →L[ℝ] ℝ) :
    covecAssemble b (covecCoord b A) = A := by
  ext w
  rw [covecAssemble_apply]
  simp only [covecCoord_apply]
  conv_rhs => rw [← b.sum_repr' w]
  simp [map_sum, mul_comm]

end Coordinates

section WeakLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Set E} {δ : ℝ} {U : Set E}

/-- **Rellich's theorem with identification of the weak limit.** Let `Ω` be a bounded convex
domain with a `C²` collar, `1 < p < ∞`, and `(uₙ, gₙ) ∈ W^{1,p}(Ω)` with
`‖uₙ‖_{L^p(Ω)} + ‖gₙ‖_{L^p(Ω)} ≤ K < ∞`. Then there are a subsequence `φ`, `v ∈ L^p(Ω)` and
`gv ∈ L^p(Ω; E*)` such that `u_{φ k} → v` in `L^p(Ω)`, `g_{φ k} ⇀ gv` weakly in `L^p(Ω)`
(tested against `L^{p'}(Ω)` and every direction `w`), and `(v, gv) ∈ W^{1,p}(Ω)`. -/
theorem rellich_convex_weak (h : C2Collar Ω δ U) (hconv : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) {u : ℕ → E → ℝ}
    {g : ℕ → E → E →L[ℝ] ℝ} (hW : ∀ n, MemW1pOn μ Ω p (u n) (g n)) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hbd : ∀ n, eLpNorm (u n) p (μ.restrict Ω) + eLpNorm (g n) p (μ.restrict Ω) ≤ K) :
    ∃ (φ : ℕ → ℕ) (v : E → ℝ) (gv : E → E →L[ℝ] ℝ), StrictMono φ ∧ MemW1pOn μ Ω p v gv ∧
      Tendsto (fun k => eLpNorm (u (φ k) - v) p (μ.restrict Ω)) atTop (𝓝 0) ∧
      ∀ ψ : E → ℝ, MemLp ψ (ENNReal.conjExponent p) (μ.restrict Ω) → ∀ w : E,
        Tendsto (fun k => ∫ x in Ω, g (φ k) x w * ψ x ∂μ) atTop
          (𝓝 (∫ x in Ω, gv x w * ψ x ∂μ)) := by
  have hp1 : 1 ≤ p := hp.le
  have : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨φ₁, v, hφ₁, hv, hlim⟩ := rellich_convex h hconv hb hp1 hpt hW hK hbd
  have hHC : p.HolderConjugate (ENNReal.conjExponent p) := ENNReal.HolderConjugate.conjExponent hp1
  have : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  have hfin : IsFiniteMeasure (μ.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  set b := stdOrthonormalBasis ℝ E with hbdef
  set Φ := covecCoord b with hΦ
  set Ψ := covecAssemble b with hΨ
  have hĝ : ∀ k, MemLp (fun x => Φ (g (φ₁ k) x)) p (μ.restrict Ω) := fun k =>
    Φ.comp_memLp' (hW (φ₁ k)).2.1
  have hbdd : Bornology.IsBounded (Set.range fun k => (hĝ k).toLp (fun x => Φ (g (φ₁ k) x))) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(ENNReal.ofReal ‖Φ‖ * K).toReal, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Lp.norm_toLp]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) ?_
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hĝ k).aestronglyMeasurable
      (Eventually.of_forall fun x => Φ.le_opNorm _) p).trans ?_
    exact mul_le_mul' le_rfl (le_add_self.trans (hbd (φ₁ k)))
  obtain ⟨ĥ, k, hk, hweak⟩ := exists_subseq_weakly_tendsto_lp_vector
    (μ := μ.restrict Ω) hp hpt hbdd
  set gv : E → E →L[ℝ] ℝ := fun x => Ψ (ĥ x) with hgv
  have hgvm : MemLp gv p (μ.restrict Ω) := Ψ.comp_memLp' (Lp.memLp ĥ)
  have hlim' : Tendsto (fun n => eLpNorm (u (φ₁ (k n)) - v) p (μ.restrict Ω)) atTop (𝓝 0) :=
    hlim.comp hk.tendsto_atTop
  -- weak convergence of the functions, from strong convergence
  have hu_weak : ∀ ψ : E → ℝ, MemLp ψ (ENNReal.conjExponent p) (μ.restrict Ω) →
      Tendsto (fun n => ∫ x in Ω, u (φ₁ (k n)) x * ψ x ∂μ) atTop
        (𝓝 (∫ x in Ω, v x * ψ x ∂μ)) := by
    intro ψ hψ
    set ℓ : StrongDual ℝ (Lp ℝ p (μ.restrict Ω)) :=
      (((ContinuousLinearMap.mul ℝ ℝ).lpPairing (μ.restrict Ω) p (ENNReal.conjExponent p)).flip
        (hψ.toLp ψ)) with hℓ
    have hℓapply : ∀ y : Lp ℝ p (μ.restrict Ω), ℓ y = ∫ x in Ω, y x * ψ x ∂μ := by
      intro y
      simp only [hℓ, ContinuousLinearMap.flip_apply]
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hψ.coeFn_toLp] with x hx
      simp [hx]
    have hconvLp : Tendsto (fun n => ((hW (φ₁ (k n))).1).toLp (u (φ₁ (k n)))) atTop
        (𝓝 (hv.toLp v)) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine hlim'.congr fun n => eLpNorm_congr_ae ?_
      filter_upwards [((hW (φ₁ (k n))).1).coeFn_toLp, hv.coeFn_toLp] with x h1 h2
      simp [h1, h2]
    have := (ℓ.continuous.tendsto _).comp hconvLp
    simp only [Function.comp_def, hℓapply] at this
    have e1 : ∀ n, ∫ x in Ω, (((hW (φ₁ (k n))).1).toLp (u (φ₁ (k n)))) x * ψ x ∂μ =
        ∫ x in Ω, u (φ₁ (k n)) x * ψ x ∂μ := fun n => by
      refine integral_congr_ae ?_
      filter_upwards [((hW (φ₁ (k n))).1).coeFn_toLp] with x hx
      rw [hx]
    have e2 : ∫ x in Ω, (hv.toLp v) x * ψ x ∂μ = ∫ x in Ω, v x * ψ x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hv.coeFn_toLp] with x hx
      rw [hx]
    rw [e2] at this
    simpa only [e1] using this
  -- weak convergence of the gradients
  have hg_weak : ∀ ψ : E → ℝ, MemLp ψ (ENNReal.conjExponent p) (μ.restrict Ω) → ∀ w : E,
      Tendsto (fun n => ∫ x in Ω, g (φ₁ (k n)) x w * ψ x ∂μ) atTop
        (𝓝 (∫ x in Ω, gv x w * ψ x ∂μ)) := by
    intro ψ hψ w
    set Tw := (ContinuousLinearMap.apply ℝ ℝ w).comp Ψ with hTw
    set B := (ContinuousLinearMap.mul ℝ ℝ).comp Tw with hB
    set ℓ := (B.lpPairing (μ.restrict Ω) p (ENNReal.conjExponent p)).flip (hψ.toLp ψ) with hℓ
    have hℓ' : ∀ y : Lp (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) p (μ.restrict Ω),
        ℓ y = ∫ x in Ω, Ψ (y x) w * ψ x ∂μ := by
      intro y
      simp only [hℓ, ContinuousLinearMap.flip_apply]
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hψ.coeFn_toLp] with x hx
      simp [hB, hTw, hx]
    have e1 : ∀ n, ℓ ((hĝ (k n)).toLp (fun x => Φ (g (φ₁ (k n)) x))) =
        ∫ x in Ω, g (φ₁ (k n)) x w * ψ x ∂μ := fun n => by
      rw [hℓ']
      refine integral_congr_ae ?_
      filter_upwards [(hĝ (k n)).coeFn_toLp] with x hx
      rw [hx]
      simp [hΨ, hΦ, covecAssemble_covecCoord]
    have e2 : ℓ ĥ = ∫ x in Ω, gv x w * ψ x ∂μ := hℓ' ĥ
    simpa only [e1, e2] using hweak ℓ
  refine ⟨φ₁ ∘ k, v, gv, hφ₁.comp hk, ?_, hlim', hg_weak⟩
  exact MemW1pOn.of_weak_lp (l := atTop) hp1 (un := fun n => u (φ₁ (k n)))
    (gn := fun n => g (φ₁ (k n))) (fun n => hW _) hv hgvm hu_weak hg_weak

end WeakLimit

end

end AnalysisBase.Sobolev.OpenWeak
