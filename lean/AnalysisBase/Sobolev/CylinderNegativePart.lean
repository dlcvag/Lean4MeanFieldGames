/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.CylinderDensity
import AnalysisBase.Sobolev.CylinderTraceTheorem

/-!
# The negative part of a Sobolev function on the cylinder

For `u : SobolevGraph d T p` (`1 ≤ p ≤ ∞`) the negative part `u⁻ = max (-u) 0` is again a
Sobolev function, with weak derivatives `-1_{u<0} ∂u` in every direction, and every slice trace of
`u⁻` is the negative part of the slice trace of `u`.

The proof approximates `s ↦ max (-s) 0` by the `C¹` functions
`G_ε(s) = √(min s 0 ^ 2 + ε ^ 2) - ε`, which have derivative bounded by `1`, are constant (zero)
on `[0, ∞)`, and converge to `max (-s) 0`, with `G_ε' → -1_{s<0}` pointwise (also at `s = 0`).
The smooth chain rule `cylinder_smooth_chain_rule` gives the weak derivatives of `G_ε ∘ u`, and
dominated convergence passes to the limit. No statement about `∇u = 0` on `{u = 0}` is needed.
The slice statement follows from uniqueness of the continuous time representative.

## Main results

* `negative_part_sobolev`: existence of `v : SobolevGraph d T p` with the stated components and
  slices.
* `terminalTrace_negPart_eq_zero`: if the terminal trace of `u` is a.e. nonnegative then the
  negative part has zero terminal trace, i.e. lies in `terminalWeakGraph`.
-/

open MeasureTheory Set Filter Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderTrace
open AnalysisBase.Sobolev.CylinderTraceTheorem
open scoped ENNReal NNReal

namespace AnalysisBase.Sobolev.CylinderNegativePart

noncomputable section

/-! ## The `C¹` approximations -/

/-- The `C¹` approximation `√(min s 0 ^ 2 + ε ^ 2) - ε` of `s ↦ max (-s) 0`. -/
def negApprox (ε s : ℝ) : ℝ := Real.sqrt (min s 0 ^ 2 + ε ^ 2) - ε

/-- The derivative of `negApprox ε`. -/
def negApproxDeriv (ε s : ℝ) : ℝ := min s 0 / Real.sqrt (min s 0 ^ 2 + ε ^ 2)

theorem sqrt_min_sq_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 < Real.sqrt (min s 0 ^ 2 + ε ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

theorem continuous_negApproxDeriv {ε : ℝ} (hε : 0 < ε) : Continuous (negApproxDeriv ε) := by
  unfold negApproxDeriv
  refine Continuous.div (continuous_id.min continuous_const) ?_
    (fun s => (sqrt_min_sq_pos hε s).ne')
  exact Real.continuous_sqrt.comp (((continuous_id.min continuous_const).pow 2).add
    continuous_const)

theorem hasDerivAt_negApprox {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (negApprox ε) (negApproxDeriv ε s) s := by
  have hF : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Real.sqrt (r ^ 2 + ε ^ 2) - ε)
      (r / Real.sqrt (r ^ 2 + ε ^ 2)) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + ε ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (ε ^ 2)
    have h2 := (h1.sqrt (by positivity)).sub_const ε
    convert h2 using 1
    have : 0 < Real.sqrt (r ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
    field_simp
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have hev : (fun r : ℝ => Real.sqrt (r ^ 2 + ε ^ 2) - ε) =ᶠ[𝓝 s] negApprox ε := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      simp [negApprox, min_eq_left (le_of_lt (mem_Iio.1 hr))]
    have := (hF s).congr_of_eventuallyEq hev.symm
    simpa [negApproxDeriv, min_eq_left hs.le] using this
  · subst hs
    have hL : HasDerivWithinAt (negApprox ε) 0 (Iic 0) 0 := by
      have := ((hF 0).hasDerivWithinAt (s := Iic 0))
      have h0 : (0 : ℝ) / Real.sqrt (0 ^ 2 + ε ^ 2) = 0 := by simp
      rw [h0] at this
      refine this.congr (fun r hr => ?_) (by simp [negApprox])
      simp [negApprox, min_eq_left (mem_Iic.1 hr)]
    have hR : HasDerivWithinAt (negApprox ε) 0 (Ici 0) 0 := by
      have hc : ∀ r ∈ Ici (0 : ℝ), negApprox ε r = 0 := by
        intro r hr
        simp [negApprox, min_eq_right (mem_Ici.1 hr), Real.sqrt_sq hε.le]
      exact (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr hc (hc 0 self_mem_Ici)
    have := (hL.union hR)
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa [negApproxDeriv] using this
  · have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 s] negApprox ε := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      simp [negApprox, min_eq_right (le_of_lt (mem_Ioi.1 hr)), Real.sqrt_sq hε.le]
    have := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev.symm
    simpa [negApproxDeriv, min_eq_right hs.le] using this

theorem deriv_negApprox {ε : ℝ} (hε : 0 < ε) : deriv (negApprox ε) = negApproxDeriv ε :=
  funext fun s => (hasDerivAt_negApprox hε s).deriv

theorem contDiff_negApprox {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (negApprox ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_negApprox hε s).differentiableAt, ?_⟩
  rw [deriv_negApprox hε]
  exact continuous_negApproxDeriv hε

theorem abs_negApproxDeriv_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) : ‖deriv (negApprox ε) s‖ ≤ 1 := by
  rw [deriv_negApprox hε]
  unfold negApproxDeriv
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sqrt_min_sq_pos hε s)]
  rw [div_le_one (sqrt_min_sq_pos hε s)]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ε])

theorem abs_negApprox_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) : ‖negApprox ε s‖ ≤ ‖s‖ := by
  have h0 : 0 ≤ negApprox ε s := by
    unfold negApprox
    have : ε ≤ Real.sqrt (min s 0 ^ 2 + ε ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (min s 0)])
    linarith
  have h1 : negApprox ε s ≤ |min s 0| := by
    unfold negApprox
    have : Real.sqrt (min s 0 ^ 2 + ε ^ 2) ≤ |min s 0| + ε := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_abs (min s 0), abs_nonneg (min s 0)]
    linarith
  have h2 : |min s 0| ≤ ‖s‖ := by
    rw [Real.norm_eq_abs]
    rcases le_total s 0 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; simp
  rw [Real.norm_eq_abs, abs_of_nonneg h0] at *
  exact h1.trans h2

/-- The step `ε_k = 1 / (k + 1)`. -/
abbrev epsSeq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem epsSeq_pos (k : ℕ) : 0 < epsSeq k := by unfold epsSeq; positivity

theorem tendsto_negApprox (s : ℝ) :
    Tendsto (fun k : ℕ => negApprox (epsSeq k) s) atTop (𝓝 (max (-s) 0)) := by
  rcases lt_or_ge s 0 with hs | hs
  · have hlim : Tendsto (fun k : ℕ => Real.sqrt (s ^ 2 + epsSeq k ^ 2) - epsSeq k) atTop
        (𝓝 (Real.sqrt (s ^ 2 + 0 ^ 2) - 0)) := by
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact ((Real.continuous_sqrt.tendsto _).comp
        (tendsto_const_nhds.add (h0.pow 2))).sub h0
    have hval : Real.sqrt (s ^ 2 + 0 ^ 2) - 0 = max (-s) 0 := by
      rw [max_eq_left (by linarith)]; simp [Real.sqrt_sq_eq_abs, abs_of_neg hs]
    rw [hval] at hlim
    refine hlim.congr fun k => ?_
    simp [negApprox, min_eq_left hs.le]
  · have : ∀ k : ℕ, negApprox (epsSeq k) s = 0 := fun k => by
      unfold negApprox
      rw [min_eq_right hs, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (epsSeq_pos k).le,
        sub_self]
    simp only [this, max_eq_right (by linarith : -s ≤ 0)]
    exact tendsto_const_nhds

theorem tendsto_negApproxDeriv (s : ℝ) :
    Tendsto (fun k : ℕ => deriv (negApprox (epsSeq k)) s) atTop
      (𝓝 (if s < 0 then -1 else 0)) := by
  simp_rw [deriv_negApprox (epsSeq_pos _)]
  rcases lt_or_ge s 0 with hs | hs
  · have hlim : Tendsto (fun k : ℕ => s / Real.sqrt (s ^ 2 + epsSeq k ^ 2)) atTop
        (𝓝 (s / Real.sqrt (s ^ 2 + 0 ^ 2))) := by
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      refine tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto _).comp
        (tendsto_const_nhds.add (h0.pow 2))) ?_
      exact (Real.sqrt_pos.2 (by nlinarith [sq_pos_of_neg hs])).ne'
    have hval : s / Real.sqrt (s ^ 2 + 0 ^ 2) = -1 := by
      simp [Real.sqrt_sq_eq_abs, abs_of_neg hs, hs.ne]
    rw [hval] at hlim
    simp only [hs, ite_true]
    refine hlim.congr fun k => ?_
    simp [negApproxDeriv, min_eq_left hs.le]
  · simp only [not_lt.2 hs, ite_false]
    have : ∀ k : ℕ, negApproxDeriv (epsSeq k) s = 0 := fun k => by
      simp [negApproxDeriv, min_eq_right hs]
    simp only [this]
    exact tendsto_const_nhds

/-! ## Passing to the limit in a weak identity -/

section Limit

variable {d : ℕ} {T : ℝ}

/-- The limit step: if every `G_{ε_k} ∘ f` satisfies the weak identity against the pair of
bounded tests `(ψ₁, ψ₂)`, then so does `f⁻`, with derivative `-1_{f<0} g`. -/
theorem negPart_weak_identity {f g ψ₁ ψ₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) (hg : Integrable g (cylinderMeasure d T))
    (hψ₁ : MemLp ψ₁ ⊤ (cylinderMeasure d T)) (hψ₂ : MemLp ψ₂ ⊤ (cylinderMeasure d T))
    (h : ∀ k : ℕ, ∫ z, (deriv (negApprox (epsSeq k)) (f z) * g z) * ψ₁ z
        ∂cylinderMeasure d T = -∫ z, negApprox (epsSeq k) (f z) * ψ₂ z ∂cylinderMeasure d T) :
    (∫ z, (if f z < 0 then -g z else 0) * ψ₁ z ∂cylinderMeasure d T) =
      -∫ z, max (-f z) 0 * ψ₂ z ∂cylinderMeasure d T := by
  have hcont : ∀ k, Continuous (negApprox (epsSeq k)) := fun k =>
    (contDiff_negApprox (epsSeq_pos k)).continuous
  have hcontD : ∀ k, Continuous (deriv (negApprox (epsSeq k))) := fun k => by
    rw [deriv_negApprox (epsSeq_pos k)]; exact continuous_negApproxDeriv (epsSeq_pos k)
  have hgψ := integrable_mul_test hg hψ₁
  have hfψ := integrable_mul_test hf hψ₂
  -- left side
  have hL : Tendsto (fun k : ℕ => ∫ z, (deriv (negApprox (epsSeq k)) (f z) * g z) * ψ₁ z
      ∂cylinderMeasure d T) atTop
      (𝓝 (∫ z, (if f z < 0 then -g z else 0) * ψ₁ z ∂cylinderMeasure d T)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖g z * ψ₁ z‖) ?_ hgψ.norm
      ?_ ?_
    · intro k
      exact (((hcontD k).comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
        hg.aestronglyMeasurable).mul hψ₁.aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun z => ?_
      rw [mul_assoc, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_negApproxDeriv_le (epsSeq_pos k) _)
    · refine Eventually.of_forall fun z => ?_
      have := ((tendsto_negApproxDeriv (f z)).mul_const (g z)).mul_const (ψ₁ z)
      convert this using 2
      by_cases hz : f z < 0 <;> simp [hz]
  have hR : Tendsto (fun k : ℕ => -∫ z, negApprox (epsSeq k) (f z) * ψ₂ z ∂cylinderMeasure d T)
      atTop (𝓝 (-∫ z, max (-f z) 0 * ψ₂ z ∂cylinderMeasure d T)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      (fun z => ‖f z * ψ₂ z‖) ?_ hfψ.norm ?_ ?_)
    · intro k
      exact ((hcont k).comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
        hψ₂.aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun z => ?_
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (abs_negApprox_le (epsSeq_pos k) _) (norm_nonneg _)
    · exact Eventually.of_forall fun z => (tendsto_negApprox (f z)).mul_const (ψ₂ z)
  exact tendsto_nhds_unique hL (hR.congr fun k => (h k).symm)

/-- The negative-part pairs are measurable: `-1_{f<0} g` is an a.e. limit of measurable terms. -/
theorem aestronglyMeasurable_negDeriv {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f (cylinderMeasure d T))
    (hg : AEStronglyMeasurable g (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun z => if f z < 0 then -g z else 0) (cylinderMeasure d T) := by
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun k z => deriv (negApprox (epsSeq k)) (f z) * g z) ?_
    (Eventually.of_forall fun z => ?_)
  · intro k
    have hc : Continuous (deriv (negApprox (epsSeq k))) := by
      rw [deriv_negApprox (epsSeq_pos k)]; exact continuous_negApproxDeriv (epsSeq_pos k)
    exact (hc.comp_aestronglyMeasurable hf).mul hg
  · have := (tendsto_negApproxDeriv (f z)).mul_const (g z)
    convert this using 2
    by_cases hz : f z < 0 <;> simp [hz]

theorem integrable_negDeriv {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f (cylinderMeasure d T))
    (hg : Integrable g (cylinderMeasure d T)) :
    Integrable (fun z => if f z < 0 then -g z else 0) (cylinderMeasure d T) :=
  hg.norm.mono' (aestronglyMeasurable_negDeriv hf hg.aestronglyMeasurable)
    (Eventually.of_forall fun z => by by_cases hz : f z < 0 <;> simp [hz])

/-- Weak time derivative of the negative part. -/
theorem hasWeakTimeDeriv_negPart {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : HasWeakTimeDeriv (T := T) f g) :
    HasWeakTimeDeriv (T := T) (fun z => max (-f z) 0) (fun z => if f z < 0 then -g z else 0) := by
  refine ⟨hfg.1.neg.pos_part, integrable_negDeriv hfg.1.aestronglyMeasurable hfg.2.1,
    fun φ hφ => ?_⟩
  refine negPart_weak_identity hfg.1 hfg.2.1 (φ.toCylinder_memLp_top T) (φ.timeDeriv_memLp_top T)
    fun k => ?_
  exact ((cylinder_smooth_chain_rule (T := T) (contDiff_negApprox (epsSeq_pos k))
    (abs_negApproxDeriv_le (epsSeq_pos k))).1 hfg).2.2 φ hφ

/-- Weak spatial derivative of the negative part. -/
theorem hasWeakSpaceDeriv_negPart {i : Fin d} {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : HasWeakSpaceDeriv (T := T) i f g) :
    HasWeakSpaceDeriv (T := T) i (fun z => max (-f z) 0)
      (fun z => if f z < 0 then -g z else 0) := by
  refine ⟨hfg.1.neg.pos_part, integrable_negDeriv hfg.1.aestronglyMeasurable hfg.2.1,
    fun φ => ?_⟩
  refine negPart_weak_identity hfg.1 hfg.2.1 (φ.toCylinder_memLp_top T)
    (φ.spaceDeriv_memLp_top T i) fun k => ?_
  exact ((cylinder_smooth_chain_rule (T := T) (contDiff_negApprox (epsSeq_pos k))
    (abs_negApproxDeriv_le (epsSeq_pos k))).2 i hfg).2.2 φ

end Limit

/-! ## The Sobolev class of the negative part -/

/-- `s ↦ max (-s) 0`. -/
abbrev negFn (x : ℝ) : ℝ := max (-x) 0

theorem lipschitzWith_negFn : LipschitzWith 1 negFn := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := abs_max_sub_max_le_abs (-x) (-y) 0
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, negFn]
  refine h.trans (le_of_eq ?_)
  rw [show -x - -y = -(x - y) by ring, abs_neg]

theorem negFn_zero : negFn 0 = 0 := by simp [negFn]

variable {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The derivative component `-1_{f<0} g` as a cylinder `Lp` class. -/
def negDerivLp (f g : CylinderLp d T p) : CylinderLp d T p :=
  ((Lp.memLp g).of_le (aestronglyMeasurable_negDeriv (Lp.aestronglyMeasurable f)
    (Lp.aestronglyMeasurable g)) (Eventually.of_forall fun z => by
      by_cases hz : f z < 0 <;> simp [hz])).toLp (fun z => if f z < 0 then -g z else 0)

omit [Fact (1 ≤ p)] in
theorem negDerivLp_ae (f g : CylinderLp d T p) :
    (negDerivLp f g : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => if f z < 0 then -g z else 0 :=
  MemLp.coeFn_toLp _

/-- The Jet of the negative part of a Sobolev class. -/
def negPartJet (u : SobolevGraph d T p) : Jet d T p
  | none => lipschitzWith_negFn.compLp negFn_zero (u.1 none)
  | some i => negDerivLp (u.1 none) (u.1 (some i))

theorem negPartJet_mem (u : SobolevGraph d T p) : negPartJet u ∈ weakGraph d T p := by
  obtain ⟨ht, hx⟩ := (mem_weakGraph_iff u.1).mp u.2
  have hv : ((negPartJet u none : CylinderLp d T p) : ℝ × UnitAddTorus (Fin d) → ℝ)
      =ᵐ[cylinderMeasure d T] fun z => max (-(u.1 none z)) 0 :=
    lipschitzWith_negFn.coeFn_compLp negFn_zero _
  rw [mem_weakGraph_iff]
  refine ⟨?_, fun i => ?_⟩
  · exact (hasWeakTimeDeriv_congr hv.symm (negDerivLp_ae _ _).symm).1 (hasWeakTimeDeriv_negPart ht)
  · exact (hasWeakSpaceDeriv_congr hv.symm (negDerivLp_ae _ _).symm).1
      (hasWeakSpaceDeriv_negPart (hx i))

/-- The negative part of a Sobolev class, as an element of the Sobolev graph. -/
def negPart (u : SobolevGraph d T p) : SobolevGraph d T p := ⟨negPartJet u, negPartJet_mem u⟩

theorem negPart_none (u : SobolevGraph d T p) :
    ((negPart u).1 none : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => max (-(u.1 none z)) 0 :=
  lipschitzWith_negFn.coeFn_compLp negFn_zero _

theorem negPart_some (u : SobolevGraph d T p) (i : Option (Fin d)) :
    ((negPart u).1 (some i) : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => if u.1 none z < 0 then -(u.1 (some i) z) else 0 :=
  negDerivLp_ae _ _

/-- Slice compatibility: the slice trace of the negative part is the negative part of the slice
trace, at every time of `[0, T]`. -/
theorem sliceTrace_negPart (hT : 0 < T) (u : SobolevGraph d T p) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (fun x => sliceTrace hT p hs (negPart u) x) =ᵐ[torusMeasure d]
      fun x => max (-(sliceTrace hT p hs u x)) 0 := by
  let U := sobolevTimeRep hT.le u
  let W : ℝ → SpatialLp d p := fun t => lipschitzWith_negFn.compLp negFn_zero (U t)
  have hU := isTimeRepresentative_sobolevTimeRep hT u
  have hW : IsTimeRepresentative ((negPart u).1 none) W := by
    refine ⟨(lipschitzWith_negFn.continuous_compLp negFn_zero).comp_continuousOn hU.1, ?_⟩
    have h2 : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (fun x => ((negPart u).1 none : CylinderLp d T p) (t, x))
          =ᵐ[torusMeasure d] fun x => negFn (u.1 none (t, x)) :=
      Measure.ae_ae_of_ae_prod (negPart_none u)
    filter_upwards [hU.2, h2] with t ht1 ht2
    exact ((lipschitzWith_negFn.coeFn_compLp negFn_zero (U t)).trans
      (ht1.fun_comp negFn)).trans ht2.symm
  have heq := sobolevTimeRep_unique hT (negPart u) hW hs
  change (sobolevTimeRep hT.le (negPart u) s : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] _
  rw [← heq]
  exact lipschitzWith_negFn.coeFn_compLp negFn_zero (U s)

/-- The negative part of a Sobolev function is Sobolev, with weak derivatives `-1_{u<0} ∂u`,
and its slice at every time `s ∈ [0, T]` is the negative part of the slice of `u`.

The first two conjuncts hold for every `T`; the slice statement uses `0 < T`. -/
theorem negative_part_sobolev (hT : 0 < T) (u : SobolevGraph d T p) :
    ∃ v : SobolevGraph d T p,
      ((v.1 none : (ℝ × UnitAddTorus (Fin d)) → ℝ) =ᵐ[cylinderMeasure d T]
        fun z => max (-(u.1 none z)) 0) ∧
      (∀ i : Option (Fin d),
        (v.1 (some i) : (ℝ × UnitAddTorus (Fin d)) → ℝ) =ᵐ[cylinderMeasure d T]
          fun z => if u.1 none z < 0 then -(u.1 (some i) z) else 0) ∧
      ∀ s : ℝ, ∀ hs : s ∈ Icc 0 T,
        (fun x => sliceTrace hT p hs v x) =ᵐ[torusMeasure d]
          fun x => max (-(sliceTrace hT p hs u x)) 0 :=
  ⟨negPart u, negPart_none u, negPart_some u, fun _ hs => sliceTrace_negPart hT u hs⟩

/-- If the terminal trace of `u` is a.e. nonnegative, the negative part has zero terminal trace;
equivalently it lies in the zero-terminal subspace `terminalWeakGraph`. -/
theorem terminalTrace_negPart_eq_zero (hT : 0 < T) (u : SobolevGraph d T p)
    (hu : ∀ᵐ x ∂torusMeasure d, 0 ≤ terminalTrace hT p u x) :
    terminalTrace hT p (negPart u) = 0 := by
  have hsl := sliceTrace_negPart hT u (right_mem_Icc.mpr hT.le)
  refine Lp.ext ((hsl.trans ?_).trans (Lp.coeFn_zero ℝ p (torusMeasure d)).symm)
  filter_upwards [hu] with x hx
  exact max_eq_right (neg_nonpos.2 hx)

end

end AnalysisBase.Sobolev.CylinderNegativePart
