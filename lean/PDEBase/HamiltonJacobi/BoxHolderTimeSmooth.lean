/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.BoxHolderTimePath
import PDEBase.HamiltonJacobi.BoxHolderTimeTent
import PDEBase.HamiltonJacobi.BoxHolderTimeAverage

/-!
# The one-sided Hölder estimate in time for smooth subsolutions

PROVISIONAL AND UNREVIEWED (see `docs/proposals/GR-RELAX-2.md`). Steps 1–3 of the proof of
`lem:holder` of Gomes–Ricciardi (`final_version.tex` 1676–1727, after Cardaliaguet, Lemma 3.3),
for a smooth subsolution and an arbitrary measurable parameter set `S` of positive finite measure:
the per-path estimate (`BoxHolderTimeTent`) is averaged over `S` (`BoxHolderTimeAverage`).

## Main result

`holder_time_smooth`: with `ϖ`, `κ` the paper's exponents (`holderVarpi`, `holderKappa`), if the
tent paths `x + h(τ)σ` (`σ ∈ S`) stay in a measurable set `V` on which `v` is a differentiable
subsolution of `-v_t + H(x,∇v) ≤ α` (continuous on `[s,t] × V`), `α` is continuous with
`J = ∫_s^t ∫_V |α|^{q'} < ∞`, and `H(y,p) + p ξ ≥ -K (‖ξ‖^{r'} + 1)` (the Young bound), then
`v(s,x) ≤ v(t,x) + C (t-s)^κ (‖α‖_{L^{q'}((s,t)×V)} + 1)`, with `C = holderConst ..` depending only
on `n = dim E`, `q`, `r`, `K`, a bound `R` for `‖σ‖` on `S`, the measure `μ(S)` and an upper bound
`T` of `t - s`.

Nothing is assumed about how `S` is chosen: the paper's ball `B_{δ0}` (interior estimate, `V` the
larger set) or any other set satisfying the hypotheses can be used. The conclusion holds for every
`x` whose tent paths for all `σ ∈ S` stay in `V`.
-/

set_option autoImplicit false

open Set Filter MeasureTheory

open scoped ENNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- The constant of `holder_time_smooth`:
`K (T^{1-κ} + (ϖ R)^{r'} 2/(2^κ κ)) + μ(S)^{1/q - 1} (2/(qκ))^{1/q} / 2^κ`, with `m = μ(S)`. -/
def holderConst (n : ℕ) (q r K R m T : ℝ) : ℝ :=
  K * (T ^ (1 - holderKappa n q r) + (holderVarpi n q r * R) ^ (r / (r - 1)) *
      (2 / (2 ^ holderKappa n q r * holderKappa n q r))) +
    m ^ (1 / q - 1) * (2 / (q * holderKappa n q r)) ^ (1 / q) / 2 ^ holderKappa n q r

theorem holderKappa_le_one {n : ℕ} {q r : ℝ} (hq : 1 < q) (hr : 1 < r) :
    holderKappa n q r ≤ 1 := by
  have hv : 0 < holderVarpi n q r :=
    div_pos (by linarith) (holderDenom_pos hq hr)
  rw [holderKappa_eq_div hq hr, div_le_one (by linarith)]
  have : 0 ≤ (n : ℝ) * holderVarpi n q r * (q - 1) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hv.le) (by linarith)
  linarith

/-- The weight integral: `∫_s^t h(τ)^{-b} dτ` for the tent profile (`ϖ b < 1`). -/
theorem lintegral_tent_weight {ϖ b s t : ℝ} (hst : s < t) (hb : ϖ * b < 1) :
    ∫⁻ τ in Ioo s t, ENNReal.ofReal (tentH ϖ s t τ) ^ (-b) =
      ENNReal.ofReal (2 * (((t - s) / 2) ^ (-(ϖ * b) + 1) / (-(ϖ * b) + 1))) := by
  have he : -1 < -(ϖ * b) := by linarith
  have hpt : ∀ τ ∈ Ioo s t, ENNReal.ofReal (tentH ϖ s t τ) ^ (-b) =
      ENNReal.ofReal ((min (τ - s) (t - τ)) ^ (-(ϖ * b))) := by
    intro τ hτ
    have hmin : 0 < min (τ - s) (t - τ) := lt_min (sub_pos.2 hτ.1) (sub_pos.2 hτ.2)
    rw [ENNReal.ofReal_rpow_of_pos (tentH_pos hτ)]
    congr 1
    unfold tentH
    rw [← Real.rpow_mul hmin.le]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
  have hI := intervalIntegrable_tent_rpow hst.le he
  have hint : IntegrableOn (fun τ => (min (τ - s) (t - τ)) ^ (-(ϖ * b))) (Ioo s t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).1 hI
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo s t)] fun τ => (min (τ - s) (t - τ)) ^ (-(ϖ * b)) :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun τ hτ =>
      Real.rpow_nonneg (lt_min (sub_pos.2 hτ.1) (sub_pos.2 hτ.2)).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hst.le, integral_rpow_tent hst.le he]

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The one-sided Hölder estimate in time for smooth subsolutions** (`lem:holder`, the smooth
case of the proof, steps 1–3; paper 1676–1727, after Cardaliaguet's Lemma 3.3), for an arbitrary
measurable parameter set `S` with `0 < μ(S) < ∞` and `‖σ‖ ≤ R` on `S`. See the module docstring
for the hypotheses; `ϖ = holderVarpi n q r`, `κ = holderKappa n q r`, `n = dim E`, the exponent of
the source is `q' = q/(q-1)` and `ρ = r' = r/(r-1)`. -/
theorem holder_time_smooth (μ : Measure E) [μ.IsAddHaarMeasure]
    {H : E → (E →L[ℝ] ℝ) → ℝ} {K R T q r : ℝ} (hq : 1 < q) (hr : 1 < r)
    (h7 : (Module.finrank ℝ E : ℝ) * (q - 1) < r) (hK : 0 ≤ K) (hR : 0 ≤ R)
    {S V : Set E}
    (hFY : ∀ y ∈ V, ∀ (p : E →L[ℝ] ℝ) (ξ : E),
      -(K * (‖ξ‖ ^ (r / (r - 1)) + 1)) ≤ H y p + p ξ)
    (hS : MeasurableSet S) (hV : MeasurableSet V) (hSpos : 0 < μ S)
    (hSfin : μ S ≠ ⊤) (hSR : ∀ σ ∈ S, ‖σ‖ ≤ R)
    {v α : ℝ × E → ℝ} {s t : ℝ} (hst : s < t) (hT : t - s ≤ T) {x : E}
    (hpath : ∀ σ ∈ S, ∀ τ ∈ Icc s t,
      tentPath (holderVarpi (Module.finrank ℝ E) q r) s t x σ τ ∈ V)
    (hvc : ContinuousOn v (Icc s t ×ˢ V)) (hvd : ∀ z ∈ Ioo s t ×ˢ V, DifferentiableAt ℝ v z)
    (hHJ : ∀ z ∈ Ioo s t ×ˢ V, -(fderiv ℝ v z (1, 0)) +
      H z.2 ((fderiv ℝ v z).comp (ContinuousLinearMap.inr ℝ ℝ E)) ≤ α z)
    (hα : Continuous α)
    (hJ : ∫⁻ τ in Ioo s t, ∫⁻ y in V, ENNReal.ofReal |α (τ, y)| ^ (q / (q - 1)) ∂μ ∂volume ≠ ⊤) :
    v (s, x) ≤ v (t, x) +
      holderConst (Module.finrank ℝ E) q r K R (μ S).toReal T *
        (t - s) ^ holderKappa (Module.finrank ℝ E) q r *
        ((∫⁻ τ in Ioo s t, ∫⁻ y in V, ENNReal.ofReal |α (τ, y)| ^ (q / (q - 1)) ∂μ ∂volume).toReal
          ^ ((q - 1) / q) + 1) := by
  set n : ℕ := Module.finrank ℝ E with hn
  set ϖ := holderVarpi n q r with hϖ
  set κ := holderKappa n q r with hκ
  set ρ := r / (r - 1) with hρ
  set J := ∫⁻ τ in Ioo s t, ∫⁻ y in V, ENNReal.ofReal |α (τ, y)| ^ (q / (q - 1)) ∂μ ∂volume
    with hJdef
  set m := (μ S).toReal with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hSpos.ne' hSfin
  have hρpos : 0 < ρ := div_pos (by linarith) (by linarith)
  have hϖpos : 0 < ϖ := div_pos (by linarith) (holderDenom_pos hq hr)
  have hκpos : 0 < κ := holderKappa_pos hq hr h7
  have hκle : κ ≤ 1 := holderKappa_le_one hq hr
  have hκeq : κ = 1 + ρ * (ϖ - 1) := holderKappa_eq_one_add hq hr
  have hκdiv : κ = (1 - n * ϖ * (q - 1)) / q := holderKappa_eq_div hq hr
  have he : -1 < (ϖ - 1) * ρ := by nlinarith
  have hϖb : ϖ * (n * (q - 1)) < 1 := by
    have := holderVarpi_mul_lt_one (N := n) hq hr h7
    nlinarith
  have hqκ : -(ϖ * (n * (q - 1))) + 1 = q * κ := by
    rw [hκdiv]; field_simp; ring
  have hq0 : 0 < q := by linarith
  have hts : 0 < t - s := sub_pos.2 hst
  have hTpos : 0 < T := by linarith
  set u : ℝ := (t - s) / 2 with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  set X : ℝ := (t - s) ^ κ with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hts _
  have huκ : u ^ κ = X / 2 ^ κ := by rw [hu, hX, Real.div_rpow hts.le (by norm_num)]
  set kin : ℝ := K * ((t - s) + (ϖ * R) ^ ρ * (2 * (u ^ κ / κ))) with hkin
  -- step 1: the per-path estimate, uniform in `σ ∈ S`
  have h1 : ∀ σ ∈ S, v (s, x) - v (t, x) - kin ≤
      ∫ τ in s..t, α (τ, tentPath ϖ s t x σ τ) := by
    intro σ hσ
    have key := tent_path_bound (H := H) hϖpos hρpos he hFY hst (hpath σ hσ) hvc hvd hHJ hα
    have e1 : (ϖ - 1) * ρ + 1 = κ := by rw [hκeq]; ring
    rw [e1] at key
    have hle : (ϖ * ‖σ‖) ^ ρ ≤ (ϖ * R) ^ ρ :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (hSR σ hσ) hϖpos.le)
        hρpos.le
    have h2u : 0 ≤ 2 * (u ^ κ / κ) := by positivity
    have : K * ((t - s) + (ϖ * ‖σ‖) ^ ρ * (2 * (u ^ κ / κ))) ≤ kin := by
      rw [hkin]
      gcongr
    linarith
  -- step 2: pass to the integral of `|α|`
  have h2 : ∀ σ ∈ S, ENNReal.ofReal (v (s, x) - v (t, x) - kin) ≤
      ∫⁻ τ in Ioo s t, ENNReal.ofReal |α (τ, x + tentH ϖ s t τ • σ)| := by
    intro σ hσ
    have hc : Continuous fun τ => α (τ, tentPath ϖ s t x σ τ) :=
      hα.comp (continuous_id.prodMk (continuous_tentPath hϖpos s t x σ))
    have hle : ∫ τ in s..t, α (τ, tentPath ϖ s t x σ τ) ≤
        ∫ τ in s..t, |α (τ, tentPath ϖ s t x σ τ)| :=
      intervalIntegral.integral_mono_on hst.le (hc.intervalIntegrable _ _)
        (hc.abs.intervalIntegrable _ _) (fun τ _ => le_abs_self _)
    calc ENNReal.ofReal (v (s, x) - v (t, x) - kin)
        ≤ ENNReal.ofReal (∫ τ in s..t, |α (τ, tentPath ϖ s t x σ τ)|) :=
          ENNReal.ofReal_le_ofReal ((h1 σ hσ).trans hle)
      _ = ∫⁻ τ in Ioc s t, ENNReal.ofReal |α (τ, x + tentH ϖ s t τ • σ)| := by
          rw [intervalIntegral.integral_of_le hst.le,
            ofReal_integral_eq_lintegral_ofReal
              (hc.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (Eventually.of_forall fun _ => abs_nonneg _)]
          rfl
      _ = _ := (setLIntegral_congr Ioo_ae_eq_Ioc).symm
  -- step 3: Hölder and the change of variables
  have hhm : Measurable (tentH ϖ s t) := (continuous_tentH hϖpos s t).measurable
  have hG : Measurable fun z : ℝ × E => ENNReal.ofReal |α z| :=
    ENNReal.measurable_ofReal.comp hα.abs.measurable
  have hPP' : (Real.conjExponent q).HolderConjugate q :=
    (Real.HolderConjugate.conjExponent hq).symm
  have hconj : Real.conjExponent q = q / (q - 1) := rfl
  have h3 := lintegral_avg_holder μ hS hV hhm (fun τ hτ => tentH_pos hτ) hG hPP' x
    (fun τ hτ σ hσ => hpath σ hσ τ ⟨hτ.1.le, hτ.2.le⟩)
  have hex : -((Module.finrank ℝ E : ℝ) / Real.conjExponent q) * q = -(n * (q - 1)) := by
    rw [hconj, hn]; field_simp
  rw [hex, lintegral_tent_weight hst hϖb, hqκ, hconj, ← hJdef] at h3
  set Wr : ℝ := 2 * (u ^ (q * κ) / (q * κ)) with hWr
  have hWr0 : 0 ≤ Wr := by positivity
  have hWr' : Wr ^ (1 / q) = (2 / (q * κ)) ^ (1 / q) * (X / 2 ^ κ) := by
    rw [hWr, show 2 * (u ^ (q * κ) / (q * κ)) = (2 / (q * κ)) * u ^ (q * κ) by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu0.le, ← huκ]
    congr 2
    field_simp
  set A : ℝ := J.toReal ^ ((q - 1) / q) with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hmain : v (s, x) - v (t, x) - kin ≤ m ^ (1 / q - 1) * Wr ^ (1 / q) * A := by
    by_cases hD : v (s, x) - v (t, x) - kin ≤ 0
    · have : 0 ≤ m ^ (1 / q - 1) * Wr ^ (1 / q) * A := by positivity
      linarith
    · replace hD := not_le.1 hD
      have h4 : μ S * ENNReal.ofReal (v (s, x) - v (t, x) - kin) ≤
          ∫⁻ σ in S, ∫⁻ τ in Ioo s t, ENNReal.ofReal |α (τ, x + tentH ϖ s t τ • σ)|
            ∂volume ∂μ := by
        calc μ S * ENNReal.ofReal (v (s, x) - v (t, x) - kin)
            = ∫⁻ σ in S, ENNReal.ofReal (v (s, x) - v (t, x) - kin) ∂μ := by
              rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
          _ ≤ _ := lintegral_mono_ae ((ae_restrict_iff' hS).2 (Eventually.of_forall h2))
      have hqP : 0 ≤ 1 / (q / (q - 1)) := by
        have : 0 < q - 1 := by linarith
        positivity
      have h5 := h4.trans h3
      have hfin : μ S ^ (1 / q) * ENNReal.ofReal Wr ^ (1 / q) * J ^ (1 / (q / (q - 1))) ≠ ⊤ := by
        refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_
        · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hSfin
        · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
        · exact ENNReal.rpow_ne_top_of_nonneg hqP hJ
      have h6 := ENNReal.toReal_mono hfin h5
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hD.le,
        ENNReal.toReal_ofReal hWr0, one_div_div, ← hm] at h6
      rw [Real.rpow_sub_one hm0.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hm0]
      linarith [h6, mul_comm m (v (s, x) - v (t, x) - kin)]
  -- the constants
  have hts' : t - s ≤ T ^ (1 - κ) * X := by
    have e : t - s = (t - s) ^ (1 - κ) * X := by
      rw [hX, ← Real.rpow_add hts]; simp
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hts.le hT (by linarith)) hX0.le
  have h2u : 2 * (u ^ κ / κ) = 2 / (2 ^ κ * κ) * X := by
    rw [huκ]; field_simp
  have hkinb : kin ≤ K * (T ^ (1 - κ) + (ϖ * R) ^ ρ * (2 / (2 ^ κ * κ))) * X := by
    rw [hkin, h2u]
    calc K * ((t - s) + (ϖ * R) ^ ρ * (2 / (2 ^ κ * κ) * X))
        ≤ K * (T ^ (1 - κ) * X + (ϖ * R) ^ ρ * (2 / (2 ^ κ * κ) * X)) := by gcongr
      _ = _ := by ring
  show v (s, x) ≤ v (t, x) + (K * (T ^ (1 - κ) + (ϖ * R) ^ ρ * (2 / (2 ^ κ * κ))) +
      m ^ (1 / q - 1) * (2 / (q * κ)) ^ (1 / q) / 2 ^ κ) * X * (A + 1)
  have hcK : 0 ≤ K * (T ^ (1 - κ) + (ϖ * R) ^ ρ * (2 / (2 ^ κ * κ))) := by positivity
  have hcA : 0 ≤ m ^ (1 / q - 1) * (2 / (q * κ)) ^ (1 / q) / 2 ^ κ := by positivity
  have hid : m ^ (1 / q - 1) * Wr ^ (1 / q) * A =
      m ^ (1 / q - 1) * (2 / (q * κ)) ^ (1 / q) / 2 ^ κ * X * A := by
    rw [hWr']; ring
  have p1 := mul_nonneg (mul_nonneg hcK hX0.le) hA0
  have p2 := mul_nonneg hcA hX0.le
  rw [hid] at hmain
  nlinarith [p1, p2, hmain, hkinb]

end Main

end PDEBase.HamiltonJacobi

end
