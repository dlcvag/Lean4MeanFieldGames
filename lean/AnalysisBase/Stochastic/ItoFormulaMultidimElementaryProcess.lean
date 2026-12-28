/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ItoFormulaElementary

/-! # The `n`-dimensional Itô process with elementary coefficients

Øksendal, *Stochastic Differential Equations*, Theorem 4.2.1, for the Itô process
`X_i(s) = X₀_i + ∫_0^s u_i dr + ∑_l ∫_0^s v_il dB_l` of an `m`-dimensional Brownian motion `B`,
whose drifts `u_i` and integrands `v_il` are elementary processes. Each coordinate is a sum of
one-dimensional processes, so its regularity follows from that of `elementaryItoProcess`.

## Main results

* `AnalysisBase.Stochastic.elementaryItoProcessMultidim`: the process.
* `AnalysisBase.Stochastic.elementaryItoProcessMultidim_apply`,
  `AnalysisBase.Stochastic.elementaryItoProcessMultidim_zero`: its coordinates, and its start.
* `AnalysisBase.Stochastic.measurable_elementaryItoProcessMultidim`,
  `AnalysisBase.Stochastic.adapted_elementaryItoProcessMultidim`,
  `AnalysisBase.Stochastic.continuous_elementaryItoProcessMultidim`: it is jointly measurable and
  adapted, and its paths are continuous where those of `B` are.
* `AnalysisBase.Stochastic.elementaryItoProcessMultidim_sub`: its increments. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {S T : ℝ≥0} {n m : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}

/-- The `n`-dimensional **Itô process with elementary coefficients**
`X_i(s) = X₀_i + ∫_0^s u_i dr + ∑_l ∫_0^s v_il dB_l`, where `u_i` and `v_il` are the elementary
processes of `φ i` and `ψ i l` and the `dB_l`-integral is the indefinite integral
`elementaryIntegralProcess` against the coordinate `B_l`. -/
noncomputable def elementaryItoProcessMultidim (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
    (X₀ : Ω → EuclideanSpace ℝ (Fin n)) (φ : Fin n → (ElementaryGen ℱ S T →₀ ℝ))
    (ψ : Fin n → Fin m → (ElementaryGen ℱ S T →₀ ℝ)) (s : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ X₀ ω i + ∫ r, ((φ i).sum fun γ c ↦ c * γ.process r ω) ∂(timeVolume 0 s) +
    ∑ l, elementaryIntegralProcess (fun s ω ↦ B s ω l) (ψ i l) s ω

/-- The coordinates of the Itô process with elementary coefficients. -/
@[simp] theorem elementaryItoProcessMultidim_apply (X₀ : Ω → EuclideanSpace ℝ (Fin n))
    (φ : Fin n → (ElementaryGen ℱ S T →₀ ℝ)) (ψ : Fin n → Fin m → (ElementaryGen ℱ S T →₀ ℝ))
    (s : ℝ≥0) (ω : Ω) (i : Fin n) :
    elementaryItoProcessMultidim B X₀ φ ψ s ω i = X₀ ω i +
      ∫ r, ((φ i).sum fun γ c ↦ c * γ.process r ω) ∂(timeVolume 0 s) +
        ∑ l, elementaryIntegralProcess (fun s ω ↦ B s ω l) (ψ i l) s ω := rfl

/-- The `n`-dimensional Itô process with elementary coefficients starts at `X₀`. -/
theorem elementaryItoProcessMultidim_zero (X₀ : Ω → EuclideanSpace ℝ (Fin n))
    (φ : Fin n → (ElementaryGen ℱ S T →₀ ℝ)) (ψ : Fin n → Fin m → (ElementaryGen ℱ S T →₀ ℝ)) :
    elementaryItoProcessMultidim B X₀ φ ψ 0 = X₀ := by
  funext ω
  ext i
  simp [integral_sum_process_timeVolume, elementaryIntegralProcess,
    ElementaryGen.integralProcess]

/-- The coordinate `i`, as the sum of a one-dimensional process with drift only and the
one-dimensional stochastic integrals. -/
private lemma coord_eq (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (X₀ : Ω → EuclideanSpace ℝ (Fin n))
    (φ : Fin n → (ElementaryGen ℱ S T →₀ ℝ)) (ψ : Fin n → Fin m → (ElementaryGen ℱ S T →₀ ℝ))
    (i : Fin n) :
    (fun s ω ↦ elementaryItoProcessMultidim B X₀ φ ψ s ω i) = fun s ω ↦
      elementaryItoProcess (fun _ _ ↦ (0 : ℝ)) (fun ω ↦ X₀ ω i) (φ i) 0 s ω +
        ∑ l, elementaryItoProcess (fun s ω ↦ B s ω l) 0 0 (ψ i l) s ω := by
  funext s ω
  simp [elementaryItoProcess, elementaryIntegralProcess, ElementaryGen.integralProcess,
    add_assoc]

/-- A map into `EuclideanSpace ℝ (Fin n)` is measurable if its coordinates are. -/
private lemma measurable_of_coord {α : Type*} {mα : MeasurableSpace α}
    {f : α → EuclideanSpace ℝ (Fin n)} (h : ∀ i, Measurable fun a ↦ f a i) : Measurable f := by
  have : f = fun a ↦ WithLp.toLp 2 fun i ↦ f a i := rfl
  rw [this]
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 h)

/-- The Itô process with elementary coefficients is jointly measurable. -/
theorem measurable_elementaryItoProcessMultidim {X₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hX₀ : Measurable X₀) (hBm : Measurable (Function.uncurry B))
    (φ : Fin n → (ElementaryGen ℱ S T →₀ ℝ)) (ψ : Fin n → Fin m → (ElementaryGen ℱ S T →₀ ℝ)) :
    Measurable (Function.uncurry (elementaryItoProcessMultidim B X₀ φ ψ)) := by
  refine measurable_of_coord fun i ↦ ?_
  have h := congrFun (coord_eq B X₀ φ ψ i)
  have hfun : (fun p : ℝ≥0 × Ω ↦ Function.uncurry (elementaryItoProcessMultidim B X₀ φ ψ) p i) =
      fun p ↦ Function.uncurry (fun s ω ↦
        elementaryItoProcess (fun _ _ ↦ (0 : ℝ)) (fun ω ↦ X₀ ω i) (φ i) 0 s ω +
          ∑ l, elementaryItoProcess (fun s ω ↦ B s ω l) 0 0 (ψ i l) s ω) p := by
    funext p
    exact congrFun (congrFun (coord_eq B X₀ φ ψ i) p.1) p.2
  rw [hfun]
  refine (measurable_elementaryItoProcess ((EuclideanSpace.proj i).continuous.measurable.comp hX₀)
    measurable_const _ _).add (Finset.measurable_sum _ fun l _ ↦ ?_)
  have hl : Measurable (Function.uncurry fun s ω ↦ B s ω l) :=
    (EuclideanSpace.proj l).continuous.measurable.comp hBm
  exact measurable_elementaryItoProcess measurable_const hl _ _

/-- The Itô process with elementary coefficients is adapted. -/
theorem adapted_elementaryItoProcessMultidim {X₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hX₀ : Measurable[ℱ 0] X₀) (hBa : Adapted ℱ B)
    (φ : Fin n → (ElementaryGen ℱ S T →₀ ℝ)) (ψ : Fin n → Fin m → (ElementaryGen ℱ S T →₀ ℝ)) :
    Adapted ℱ (elementaryItoProcessMultidim B X₀ φ ψ) := by
  intro s
  refine measurable_of_coord (mα := ℱ s) fun i ↦ ?_
  have hfun : (fun ω ↦ elementaryItoProcessMultidim B X₀ φ ψ s ω i) = fun ω ↦
      elementaryItoProcess (fun _ _ ↦ (0 : ℝ)) (fun ω ↦ X₀ ω i) (φ i) 0 s ω +
        ∑ l, elementaryItoProcess (fun s ω ↦ B s ω l) 0 0 (ψ i l) s ω :=
    funext fun ω ↦ congrFun (congrFun (coord_eq B X₀ φ ψ i) s) ω
  rw [hfun]
  refine (adapted_elementaryItoProcess (ℱ := ℱ)
    ((EuclideanSpace.proj i).continuous.measurable.comp hX₀) (fun _ ↦ measurable_const) _ _ s).add
    (Finset.measurable_sum _ fun l _ ↦ ?_)
  exact adapted_elementaryItoProcess (ℱ := ℱ) measurable_const
    (fun t ↦ (EuclideanSpace.proj l).continuous.measurable.comp (hBa t)) _ _ s

/-- The paths of the Itô process with elementary coefficients are continuous where those of `B`
are. -/
theorem continuous_elementaryItoProcessMultidim (X₀ : Ω → EuclideanSpace ℝ (Fin n))
    (φ : Fin n → (ElementaryGen ℱ S T →₀ ℝ)) (ψ : Fin n → Fin m → (ElementaryGen ℱ S T →₀ ℝ))
    {ω : Ω} (hω : Continuous fun t ↦ B t ω) :
    Continuous fun s ↦ elementaryItoProcessMultidim B X₀ φ ψ s ω := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hfun : (fun s ↦ elementaryItoProcessMultidim B X₀ φ ψ s ω i) = fun s ↦
      elementaryItoProcess (fun _ _ ↦ (0 : ℝ)) (fun ω ↦ X₀ ω i) (φ i) 0 s ω +
        ∑ l, elementaryItoProcess (fun s ω ↦ B s ω l) 0 0 (ψ i l) s ω :=
    funext fun s ↦ congrFun (congrFun (coord_eq B X₀ φ ψ i) s) ω
  have key : Continuous fun s ↦
      elementaryItoProcess (fun _ _ ↦ (0 : ℝ)) (fun ω ↦ X₀ ω i) (φ i) 0 s ω +
        ∑ l, elementaryItoProcess (fun s ω ↦ B s ω l) 0 0 (ψ i l) s ω :=
    (continuous_elementaryItoProcess _ _ _ continuous_const).add
      (continuous_finsetSum _ fun l _ ↦ continuous_elementaryItoProcess _ _ _
        ((EuclideanSpace.proj l).continuous.comp hω))
  rw [← hfun] at key
  exact key

/-- The increment of the `i`-th coordinate over `[τ, τ']` is the drift integral over `[τ, τ']`
plus the increments of the `dB_l`-integrals. -/
theorem elementaryItoProcessMultidim_sub {τ τ' : ℝ≥0} (h : τ ≤ τ')
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (X₀ : Ω → EuclideanSpace ℝ (Fin n))
    (φ : Fin n → (ElementaryGen ℱ S T →₀ ℝ)) (ψ : Fin n → Fin m → (ElementaryGen ℱ S T →₀ ℝ))
    (ω : Ω) (i : Fin n) :
    elementaryItoProcessMultidim B X₀ φ ψ τ' ω i - elementaryItoProcessMultidim B X₀ φ ψ τ ω i =
      ∫ r, ((φ i).sum fun γ c ↦ c * γ.process r ω) ∂(timeVolume τ τ') +
        ∑ l, (elementaryIntegralProcess (fun s ω ↦ B s ω l) (ψ i l) τ' ω -
          elementaryIntegralProcess (fun s ω ↦ B s ω l) (ψ i l) τ ω) := by
  have h1 := elementaryItoProcess_sub h (fun _ _ ↦ (0 : ℝ)) (fun ω ↦ X₀ ω i) (φ i) 0 ω
  have h2 : ∀ l, elementaryItoProcess (fun s ω ↦ B s ω l) 0 0 (ψ i l) τ' ω -
      elementaryItoProcess (fun s ω ↦ B s ω l) 0 0 (ψ i l) τ ω =
      elementaryIntegralProcess (fun s ω ↦ B s ω l) (ψ i l) τ' ω -
        elementaryIntegralProcess (fun s ω ↦ B s ω l) (ψ i l) τ ω := fun l ↦ by
    have := elementaryItoProcess_sub h (fun s ω ↦ B s ω l) (0 : Ω → ℝ) (0 : _ →₀ ℝ) (ψ i l) ω
    simpa using this
  have h3 := congrFun (congrFun (coord_eq B X₀ φ ψ i) τ') ω
  have h4 := congrFun (congrFun (coord_eq B X₀ φ ψ i) τ) ω
  have h0 : ∀ t, elementaryIntegralProcess (fun _ _ ↦ (0 : ℝ)) (0 : ElementaryGen ℱ S T →₀ ℝ) t ω
      = 0 := fun t ↦ by simp [elementaryIntegralProcess]
  rw [h0, h0, sub_zero, add_zero] at h1
  have h5 : ∑ l, elementaryItoProcess (fun s ω ↦ B s ω l) 0 0 (ψ i l) τ' ω -
      ∑ l, elementaryItoProcess (fun s ω ↦ B s ω l) 0 0 (ψ i l) τ ω =
      ∑ l, (elementaryIntegralProcess (fun s ω ↦ B s ω l) (ψ i l) τ' ω -
        elementaryIntegralProcess (fun s ω ↦ B s ω l) (ψ i l) τ ω) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ h2 l
  rw [h3, h4]
  linarith

end AnalysisBase.Stochastic
