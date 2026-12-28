/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.DualityMain

/-!
# The inflow layer: definitions and pointwise facts (`gap:properness`, competitor)

Record: `docs/proposals/GR-DUALITY-3.md`, section 2. For a continuous function
`J : ℝ × ℝᴺ → ℝ` (an extension of the inflow `j`) the flux

`w̄_i(t,x) = J(t, x|_{x_i=a_i}) ψ_i(x_i - a_i) - J(t, x|_{x_i=b_i}) ψ_i(b_i - x_i)`

has `∂_i w̄_i = -h_i` with `h_i = -(A_i ψ_i'(x_i-a_i) + B_i ψ_i'(b_i-x_i)) ≥ 0`, and the density is
`m̄ = m₀ + Σ_i ∫₀ᵗ h_i`. This file has the definitions (`layer`, `dlayer`, `faceA`, `faceB`,
`fluxComp`, `inflow`, `massBulk`) and the facts that need no integration: values of the profile,
signs, bounds, continuity, and the derivative of `w̄_i` along `x_i`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

/-! ### The profile `ψ` -/

/-- The layer profile `ψ_ℓ(s) = 1 - smoothTransition(s/ℓ)`: `1` at `0`, `0` on `[ℓ, ∞)`. -/
def layer (ℓ s : ℝ) : ℝ := 1 - Real.smoothTransition (s / ℓ)

/-- `ψ_ℓ'(s)`. -/
def dlayer (ℓ s : ℝ) : ℝ := -(deriv Real.smoothTransition (s / ℓ) * (1 / ℓ))

theorem layer_zero (ℓ : ℝ) : layer ℓ 0 = 1 := by simp [layer, Real.smoothTransition.zero]

theorem layer_self {ℓ : ℝ} (hℓ : ℓ ≠ 0) : layer ℓ ℓ = 0 := by
  simp [layer, div_self hℓ, Real.smoothTransition.one]

theorem layer_nonneg (ℓ s : ℝ) : 0 ≤ layer ℓ s := by
  unfold layer; linarith [Real.smoothTransition.le_one (s / ℓ)]

theorem layer_le_one (ℓ s : ℝ) : layer ℓ s ≤ 1 := by
  unfold layer; linarith [Real.smoothTransition.nonneg (s / ℓ)]

theorem continuous_layer (ℓ : ℝ) : Continuous (layer ℓ) :=
  continuous_const.sub (Real.smoothTransition.continuous.comp (continuous_id.div_const ℓ))

theorem hasDerivAt_layer {ℓ : ℝ} (s : ℝ) : HasDerivAt (layer ℓ) (dlayer ℓ s) s := by
  unfold layer dlayer
  have h1 : HasDerivAt (fun s : ℝ => s / ℓ) (1 / ℓ) s := (hasDerivAt_id s).div_const ℓ
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (s / ℓ)) (s / ℓ) :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) _).hasDerivAt
  have := (h2.comp s h1).const_sub 1
  convert this using 1
  simp

theorem continuous_dlayer (ℓ : ℝ) : Continuous (dlayer ℓ) := by
  unfold dlayer
  have : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  exact (this.comp (continuous_id.div_const ℓ)).mul continuous_const |>.neg

theorem dlayer_nonpos {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℝ) : dlayer ℓ s ≤ 0 := by
  unfold dlayer
  have hd : 0 ≤ deriv Real.smoothTransition (s / ℓ) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have : 0 ≤ deriv Real.smoothTransition (s / ℓ) * (1 / ℓ) := mul_nonneg hd (by positivity)
  linarith

/-- The derivative of the profile is bounded. -/
theorem exists_bound_dlayer : ∃ M : ℝ, 0 ≤ M ∧ ∀ ℓ s : ℝ, 0 < ℓ → |dlayer ℓ s| ≤ M / ℓ := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  refine ⟨M, hM0, fun ℓ s hℓ => ?_⟩
  unfold dlayer
  rw [abs_neg, abs_mul, abs_of_pos (one_div_pos.2 hℓ), div_eq_mul_one_div M ℓ]
  exact mul_le_mul_of_nonneg_right (hM _) (by positivity)

/-! ### The data of the layer -/

variable {N : ℕ} (a b : Point N) (J : SpaceTime N → ℝ)

/-- `J(t, x|_{x_i = a_i})`. -/
def faceA (i : Fin N) (z : SpaceTime N) : ℝ := J (z.1, update z.2 i (a i))

/-- `J(t, x|_{x_i = b_i})`. -/
def faceB (i : Fin N) (z : SpaceTime N) : ℝ := J (z.1, update z.2 i (b i))

/-- The flux component `w̄_i`. -/
def fluxComp (i : Fin N) (z : SpaceTime N) : ℝ :=
  faceA a J i z * layer (b i - a i) (z.2 i - a i) - faceB b J i z * layer (b i - a i) (b i - z.2 i)

/-- The nonnegative source `h_i = -∂_i w̄_i`. -/
def inflow (i : Fin N) (z : SpaceTime N) : ℝ :=
  -(faceA a J i z * dlayer (b i - a i) (z.2 i - a i) +
    faceB b J i z * dlayer (b i - a i) (b i - z.2 i))

/-- `Σ_i ∫₀ᵗ h_i(s,x) ds`. -/
def massBulk (z : SpaceTime N) : ℝ := ∑ i, ∫ s in (0 : ℝ)..z.1, inflow a b J i (s, z.2)

variable {a b J}

theorem continuous_faceA (hJ : Continuous J) (i : Fin N) : Continuous (faceA a J i) := by
  unfold faceA
  refine hJ.comp (continuous_fst.prodMk ?_)
  exact continuous_pi fun k => by
    by_cases h : k = i
    · subst h; simp only [update_self]; exact continuous_const
    · simp only [update_of_ne h]; exact (continuous_apply k).comp continuous_snd

theorem continuous_faceB (hJ : Continuous J) (i : Fin N) : Continuous (faceB b J i) := by
  unfold faceB
  refine hJ.comp (continuous_fst.prodMk ?_)
  exact continuous_pi fun k => by
    by_cases h : k = i
    · subst h; simp only [update_self]; exact continuous_const
    · simp only [update_of_ne h]; exact (continuous_apply k).comp continuous_snd

theorem continuous_fluxComp (hJ : Continuous J) (i : Fin N) :
    Continuous (fluxComp a b J i) := by
  unfold fluxComp
  have hc : Continuous fun z : SpaceTime N => z.2 i := (continuous_apply i).comp continuous_snd
  exact ((continuous_faceA hJ i).mul ((continuous_layer _).comp (hc.sub continuous_const))).sub
    ((continuous_faceB hJ i).mul ((continuous_layer _).comp (continuous_const.sub hc)))

theorem continuous_inflow (hJ : Continuous J) (i : Fin N) : Continuous (inflow a b J i) := by
  unfold inflow
  have hc : Continuous fun z : SpaceTime N => z.2 i := (continuous_apply i).comp continuous_snd
  exact (((continuous_faceA hJ i).mul ((continuous_dlayer _).comp (hc.sub continuous_const))).add
    ((continuous_faceB hJ i).mul ((continuous_dlayer _).comp (continuous_const.sub hc)))).neg

theorem continuous_massBulk (hJ : Continuous J) : Continuous (massBulk a b J) := by
  unfold massBulk
  refine continuous_finsetSum _ fun i _ => ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (z : SpaceTime N) (s : ℝ) => inflow a b J i (s, z.2))
    ((continuous_inflow hJ i).comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    continuous_fst

/-- The `t`-derivative of the bulk mass is the sum of the sources. -/
theorem hasDerivAt_massBulk (hJ : Continuous J) (t : ℝ) (x : Point N) :
    HasDerivAt (fun s => massBulk a b J (s, x)) (∑ i, inflow a b J i (t, x)) t := by
  unfold massBulk
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hc : Continuous fun s : ℝ => inflow a b J i (s, x) :=
    (continuous_inflow hJ i).comp (continuous_id.prodMk continuous_const)
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem massBulk_zero (x : Point N) : massBulk a b J (0, x) = 0 := by
  simp [massBulk]

end GomesRicciardiChallenge
end
