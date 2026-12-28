/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalInitial
import Papers.GomesUcer2026.StrongFull
import Papers.GomesUcer2026.BasicYoung
import Papers.GomesUcer2026.BasicLift
import Papers.GomesUcer2026.StrongIsWeak

/-!
# The third and fourth bounds of `prop:uinitial.and.m.bound:mfgsolution`

Gomes and Üçer, `main.tex` 2906-2948: for `u ∈ 𝒰(m)`, `∫ m₀ u⁻(0) ≤ C` and `∫ m |Du|^α ≤ C`, with
`C` independent of `u`.

The proof is the paper's. The energy inequality of the definition, the Hamilton-Jacobi equation
on `{m > 0}` and the lower bound `dphdotp-minus-h.lower.bound` (`lagrangian_pointwise`) give
`(1/C₂) ∫ m |Du|^α + ∫ m₀ u⁻(0) ≤ ∫ m₀ u⁺(0) + C ∫ m |Du|^{α-1} + C`, where the middle term
comes from `m D_pH(Du,m) · Du_T`. It is absorbed by `W3_young` with a small parameter
`θ = 1 / (2 C₂ (K C + 1))` (`K = ‖Du_T‖_∞`); this is the "Young's inequality" of the paper.
`∫ m₀ u⁺(0)` is bounded by the pointwise bound `u(0) ≤ u_T + ∫_0^T C (m^{β-1} + V)` of
`initial_sub_terminal_le`.

* `energy_pointwise_le`: the pointwise inequality, as a statement about `H`, `G`.
* `uminus_initial_and_mDu_bound`: the two bounds, for a fixed `m ∈ L^β`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Bounds34

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D in
/-- The pointwise form of the absorption in `main.tex` 2933-2948. There are constants `C₂ > 0`,
`c > 0` (depending on `K` only through the Young parameter) such that for almost every `z`, for the
data `(M, p)` with `M ≥ 0`, if the Hamilton-Jacobi value is `h` (`M h = M τ^ac`) then
`M (h - ⟨G, p⟩) + M ⟨G, q⟩ ≤ -(1/(2 C₂)) M |p|^α + C₂ M V + K C c (V^{β'} + 1)` for `|q| ≤ K`. -/
theorem energy_pointwise_le {K : ℝ} (hK0 : 0 ≤ K) :
    ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧ ∀ᵐ z ∂cylinderMeasure d T, ∀ (M h : ℝ) (p q : E d),
      0 ≤ M → (0 < M → h = D.H z p (Real.toNNReal M)) → ‖q‖ ≤ K →
      M * (h - inner ℝ (D.G z p (Real.toNNReal M)) p) +
          inner ℝ (M • D.G z p (Real.toNNReal M)) q ≤
        -(1 / (2 * C₂)) * (M * ‖p‖ ^ α) + C₂ * (M * D.V z) +
          K * D.C * c * (D.V z ^ bp β + 1) := by
  have hα := D.hα
  have hβ := D.hβ
  have hC := D.hC
  obtain ⟨C₂, hC₂, hLag⟩ := lagrangian_pointwise D
  set q₀ : ℝ := K * D.C with hq₀
  have hq0 : 0 ≤ q₀ := mul_nonneg hK0 hC.le
  set θ : ℝ := 1 / (2 * C₂ * (q₀ + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨c, hc, hY⟩ := W3_young hα hβ hθ0
  refine ⟨C₂, c, hC₂, hc, ?_⟩
  have hqθ : q₀ * θ ≤ 1 / (2 * C₂) := by
    rw [hθ, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  filter_upwards [hLag, D.growth, D.potential_one] with z hz hgr hV M h p q hM hh hq
  rcases hM.eq_or_lt with hM0 | hMpos
  · subst hM0
    simp only [zero_mul, zero_smul, inner_zero_left, mul_zero, add_zero, zero_add]
    have hV0 : 0 ≤ D.V z ^ bp β := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ K * D.C * c * (D.V z ^ bp β + 1) := by positivity
    linarith
  · have hMc : ((Real.toNNReal M : ℝ≥0) : ℝ) = M := Real.coe_toNNReal _ hM
    have hlag := hz (p) (Real.toNNReal M) (by simpa using hMpos)
    rw [hMc] at hlag
    have hhH := hh hMpos
    rw [← hhH] at hlag
    have hG := (hgr p (Real.toNNReal M)).2.1
    rw [hMc] at hG
    -- the Young step
    have hV0 : 0 ≤ D.V z := by linarith
    have hyoung := hY M ‖p‖ (D.V z) hM (norm_nonneg _) hV
    have hbp : bp β = β / (β - 1) := bp_eq hβ
    rw [← hbp] at hyoung
    have hinner : inner ℝ (M • D.G z p (Real.toNNReal M)) q ≤
        M * (‖D.G z p (Real.toNNReal M)‖ * K) := by
      rw [inner_smul_left]
      simp only [conj_trivial]
      refine mul_le_mul_of_nonneg_left ?_ hM
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
    have hGK : M * (‖D.G z p (Real.toNNReal M)‖ * K) ≤
        q₀ * (M * (‖p‖ ^ (α - 1) + M ^ ((α - 1) / α * (β - 1)) + D.V z ^ ((α - 1) / α))) := by
      have := mul_le_mul_of_nonneg_left hG hK0
      have h2 := mul_le_mul_of_nonneg_left this hM
      calc M * (‖D.G z p (Real.toNNReal M)‖ * K) = M * (K * ‖D.G z p (Real.toNNReal M)‖) := by ring
        _ ≤ M * (K * (D.C * (‖p‖ ^ (α - 1) + M ^ ((α - 1) / α * (β - 1)) +
            D.V z ^ ((α - 1) / α)))) := h2
        _ = _ := by rw [hq₀]; ring
    have hMb : M * M ^ (β - 1) = M ^ β := by
      rw [mul_rpow_self hM (by linarith)]; congr 1; ring
    have hn := Real.rpow_nonneg (norm_nonneg p) α
    have hMβ : 0 ≤ M ^ β := Real.rpow_nonneg hM _
    have hVb : 0 ≤ D.V z ^ bp β := Real.rpow_nonneg hV0 _
    have hX : 0 ≤ M * ‖p‖ ^ α := mul_nonneg hM hn
    have hmlag : M * (inner ℝ (D.G z p (Real.toNNReal M)) p - h) ≥
        M * (‖p‖ ^ α / C₂ + M ^ (β - 1) / C₂ - C₂ * D.V z) :=
      mul_le_mul_of_nonneg_left hlag hM
    have e1 : M * (‖p‖ ^ α / C₂ + M ^ (β - 1) / C₂ - C₂ * D.V z) =
        (M * ‖p‖ ^ α + M ^ β) / C₂ - C₂ * (M * D.V z) := by
      rw [← hMb]; field_simp
    have e2 : q₀ * (θ * (M * ‖p‖ ^ α + M ^ β)) ≤ 1 / (2 * C₂) * (M * ‖p‖ ^ α + M ^ β) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hqθ (by positivity)
    have e3 := mul_le_mul_of_nonneg_left hyoung hq0
    have e4 : (M * ‖p‖ ^ α + M ^ β) / C₂ - 1 / (2 * C₂) * (M * ‖p‖ ^ α + M ^ β) ≥
        1 / (2 * C₂) * (M * ‖p‖ ^ α) := by
      have : (M * ‖p‖ ^ α + M ^ β) / C₂ = 2 * (1 / (2 * C₂)) * (M * ‖p‖ ^ α + M ^ β) := by
        field_simp
      rw [this]
      have : 0 ≤ 1 / (2 * C₂) * M ^ β := by positivity
      nlinarith
    have : M * (h - inner ℝ (D.G z p (Real.toNNReal M)) p) =
        -(M * (inner ℝ (D.G z p (Real.toNNReal M)) p - h)) := by ring
    rw [this]
    have hcc : 0 ≤ q₀ * c := mul_nonneg hq0 hc.le
    linarith [hinner, hGK, hmlag, e1, e2, e3, e4]

end Bounds34

section Main34

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

theorem continuous_terminalValue : Continuous (terminalValue D) :=
  (continuous_toCylinder D.uT).comp (continuous_const.prodMk continuous_id)

include D in
/-- **`uminus-initial-m0:mfgsolution` and `mDualpha-basic:mfgsolution`** (`main.tex` 2933-2948).
For `m ∈ L^β` there is a constant `C`, depending on the data and on `m` but not on `u`, such that
every MFG-solution `(m, u)` with `m |Du|^α ∈ L¹` (the first shift bound of `FourBounds`, at
`s = 0`, `y = 0`) satisfies `∫ m₀ u⁻(0) ≤ C` and `∫ m |Du|^α ≤ C`. -/
theorem uminus_initial_and_mDu_bound
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    ∃ C : ℝ, ∀ (u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT →
      Integrable (fun z => m z * ‖gr z‖ ^ α) (cylinderMeasure d T) →
      (∫ x, D.m₀ x * max (-(a x)) 0 ∂torusMeasure d) ≤ C ∧
      (∫ z, m z * ‖gr z‖ ^ α ∂cylinderMeasure d T) ≤ C := by
  have hβ := D.hβ
  have hT := D.hT
  obtain ⟨Ku, hKu0, hKu⟩ := exists_bound_uT D
  obtain ⟨M₀, hM₀0, hM₀⟩ := exists_bound_m₀ D
  obtain ⟨K, hK0, hKg⟩ : ∃ K : ℝ, 0 ≤ K ∧
      ∀ᵐ z ∂cylinderMeasure d T, ‖testGradient D.uT z‖ ≤ K := by
    obtain ⟨K, hK0, hK⟩ := exists_test_bound (T := T) (ρ := fun _ => (0 : ℝ))
      continuousOn_const D.uT
    exact ⟨K, hK0, by
      filter_upwards [ae_mem_closedQ (d := d) (T := T)] with z hz
      exact (hK z hz).2.2⟩
  obtain ⟨C₂, c, hC₂, hc, hpt⟩ := energy_pointwise_le D hK0
  haveI hcjb : (ENNReal.ofReal β).HolderConjugate (ENNReal.ofReal (bp β)) := holder_bp hβ
  have hVm : Integrable (fun z => m z * D.V z) (cylinderMeasure d T) :=
    hm.integrable_mul D.potential
  have hVb : Integrable (fun z => D.V z ^ bp β) (cylinderMeasure d T) := by
    refine (integrable_V_pow D).congr ?_
    filter_upwards [D.potential_one] with z hz
    rw [Real.norm_of_nonneg (by linarith)]
  set W : UnitAddTorus (Fin d) → ℝ := fun x =>
    ∫ t in Ioo 0 T, D.C * (‖m (t, x)‖ ^ (β - 1) + D.V (t, x)) with hW
  set C₁ : ℝ := C₂ * (∫ z, m z * D.V z ∂cylinderMeasure d T) +
    K * D.C * c * ((∫ z, D.V z ^ bp β ∂cylinderMeasure d T) +
      (cylinderMeasure d T).real univ) + M₀ * Ku +
    M₀ * (Ku + ∫ x, max (W x) 0 ∂torusMeasure d) with hC₁
  refine ⟨|C₁| * (1 + 2 * C₂), ?_⟩
  intro u gr τ a bT hsol hmg
  have hm0 := hsol.density_nonneg
  obtain ⟨hWint, hab⟩ := initial_sub_terminal_le D hsol hm
  have hWp : Integrable (fun x => max (W x) 0) (torusMeasure d) := hWint.pos_part
  have hai : Integrable a (torusMeasure d) := hsol.traces.2.2.1
  have hν1 : (torusMeasure d).real univ = 1 := by simp [Measure.real]
  -- the positive part of the initial value
  have hapos : (∫ x, max (a x) 0 ∂torusMeasure d) ≤ Ku + ∫ x, max (W x) 0 ∂torusMeasure d := by
    have hint : Integrable (fun x => Ku + max (W x) 0) (torusMeasure d) :=
      (integrable_const _).add hWp
    have h1 : (∫ x, max (a x) 0 ∂torusMeasure d) ≤ ∫ x, (Ku + max (W x) 0) ∂torusMeasure d := by
      refine integral_mono_ae hai.pos_part hint ?_
      filter_upwards [hab, hsol.terminal_le] with x h1 h2
      have h3 := (le_abs_self (terminalValue D x)).trans (hKu x)
      have h4 := le_max_left (W x) 0
      have h5 := le_max_right (W x) 0
      refine max_le ?_ (by linarith)
      linarith
    rw [integral_add (integrable_const _) hWp, integral_const, hν1] at h1
    simpa using h1
  -- the bound on `m₀ u⁻(0)` from the energy inequality
  have hF : Integrable (fun z => m z * (τ.rnDeriv (cylinderMeasure d T) z +
      inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (testGradient D.uT z - gr z)))
      (cylinderMeasure d T) := by
    have h2 := integrable_inner_bdd hsol.flux_integrable (aesm_testGradient D.uT) hKg
    refine (hsol.energy_integrable.add h2).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, inner_sub_right, inner_smul_left, conj_trivial]
    ring
  set Ψ : Q d → ℝ := fun z => -(1 / (2 * C₂)) * (m z * ‖gr z‖ ^ α) + C₂ * (m z * D.V z) +
    K * D.C * c * (D.V z ^ bp β + 1) with hΨ
  have hΨi : Integrable Ψ (cylinderMeasure d T) :=
    ((hmg.const_mul _).add (hVm.const_mul _)).add ((hVb.add (integrable_const 1)).const_mul _)
  have hFΨ : (∫ z, m z * (τ.rnDeriv (cylinderMeasure d T) z +
      inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (testGradient D.uT z - gr z))
        ∂cylinderMeasure d T) ≤ ∫ z, Ψ z ∂cylinderMeasure d T := by
    refine integral_mono_ae hF hΨi ?_
    filter_upwards [hpt, hKg, hm0, hsol.hj_eq] with z hz hK hmz hhj
    have h := hz (m z) (τ.rnDeriv (cylinderMeasure d T) z) (gr z) (testGradient D.uT z) hmz
      (fun hpos => by have := hhj hpos; linarith) hK
    have e : m z * (τ.rnDeriv (cylinderMeasure d T) z +
        inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (testGradient D.uT z - gr z)) =
        m z * (τ.rnDeriv (cylinderMeasure d T) z -
          inner ℝ (D.G z (gr z) (Real.toNNReal (m z))) (gr z)) +
        inner ℝ (m z • D.G z (gr z) (Real.toNNReal (m z))) (testGradient D.uT z) := by
      simp only [inner_sub_right, inner_smul_left, conj_trivial]
      ring
    rw [e]
    exact h
  have hIΨ : (∫ z, Ψ z ∂cylinderMeasure d T) =
      -(1 / (2 * C₂)) * (∫ z, m z * ‖gr z‖ ^ α ∂cylinderMeasure d T) +
      C₂ * (∫ z, m z * D.V z ∂cylinderMeasure d T) +
      K * D.C * c * ((∫ z, D.V z ^ bp β ∂cylinderMeasure d T) +
        (cylinderMeasure d T).real univ) := by
    have i1 : Integrable (fun z => -(1 / (2 * C₂)) * (m z * ‖gr z‖ ^ α))
        (cylinderMeasure d T) := hmg.const_mul _
    have i2 : Integrable (fun z => C₂ * (m z * D.V z)) (cylinderMeasure d T) :=
      hVm.const_mul _
    have i4 : Integrable (fun z => D.V z ^ bp β + 1) (cylinderMeasure d T) :=
      hVb.add (integrable_const 1)
    have i3 : Integrable (fun z => K * D.C * c * (D.V z ^ bp β + 1)) (cylinderMeasure d T) :=
      i4.const_mul _
    have i12 : Integrable (fun z => -(1 / (2 * C₂)) * (m z * ‖gr z‖ ^ α) +
        C₂ * (m z * D.V z)) (cylinderMeasure d T) := i1.add i2
    simp only [hΨ]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_add hVb (integrable_const 1), integral_const]
    simp
  -- the torus side
  have huTi : Integrable (terminalValue D) (torusMeasure d) :=
    Integrable.of_bound (continuous_terminalValue D).aestronglyMeasurable Ku
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hKu x)
  have hm₀m : AEStronglyMeasurable D.m₀ (torusMeasure d) := D.m₀_continuous.aestronglyMeasurable
  have hm₀b : ∀ᵐ x ∂torusMeasure d, ‖D.m₀ x‖ ≤ M₀ :=
    Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM₀ x
  have hLi : Integrable (fun x => D.m₀ x * (terminalValue D x - a x)) (torusMeasure d) :=
    (huTi.sub hai).bdd_mul hm₀m hm₀b
  have hnegi : Integrable (fun x => D.m₀ x * max (-(a x)) 0) (torusMeasure d) :=
    hai.neg_part.bdd_mul hm₀m hm₀b
  have hGi : Integrable (fun x => -(M₀ * Ku) - M₀ * max (a x) 0 + D.m₀ x * max (-(a x)) 0)
      (torusMeasure d) :=
    ((integrable_const _).sub (hai.pos_part.const_mul _)).add hnegi
  have hGL : (∫ x, (-(M₀ * Ku) - M₀ * max (a x) 0 + D.m₀ x * max (-(a x)) 0) ∂torusMeasure d) ≤
      ∫ x, D.m₀ x * (terminalValue D x - a x) ∂torusMeasure d := by
    refine integral_mono_ae hGi hLi (Eventually.of_forall fun x => ?_)
    have h0 := D.m₀_nonnegative x
    have h1 := hM₀ x
    rw [abs_of_nonneg h0] at h1
    have h2 := (abs_le.mp (hKu x))
    have h3 : a x = max (a x) 0 - max (-(a x)) 0 := by
      rcases le_total (a x) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have h4 := le_max_right (a x) 0
    have h5 := le_max_right (-(a x)) 0
    have h6 : D.m₀ x * terminalValue D x ≥ -(M₀ * Ku) := by
      nlinarith [h2.1, h2.2]
    have h7 : D.m₀ x * max (a x) 0 ≤ M₀ * max (a x) 0 := mul_le_mul_of_nonneg_right h1 h4
    have : D.m₀ x * (terminalValue D x - a x) =
        D.m₀ x * terminalValue D x - D.m₀ x * max (a x) 0 + D.m₀ x * max (-(a x)) 0 := by
      conv_lhs => rw [h3]
      ring
    linarith
  have hGint : (∫ x, (-(M₀ * Ku) - M₀ * max (a x) 0 + D.m₀ x * max (-(a x)) 0)
      ∂torusMeasure d) = -(M₀ * Ku) - M₀ * (∫ x, max (a x) 0 ∂torusMeasure d) +
      ∫ x, D.m₀ x * max (-(a x)) 0 ∂torusMeasure d := by
    have j1 : Integrable (fun x => M₀ * max (a x) 0) (torusMeasure d) := hai.pos_part.const_mul _
    have j2 : Integrable (fun x => -(M₀ * Ku) - M₀ * max (a x) 0) (torusMeasure d) :=
      (integrable_const _).sub j1
    rw [integral_add j2 hnegi, integral_sub (integrable_const _) j1, integral_const_mul,
      integral_const, hν1]
    simp
  have hnn1 : 0 ≤ ∫ x, D.m₀ x * max (-(a x)) 0 ∂torusMeasure d :=
    integral_nonneg fun x => mul_nonneg (D.m₀_nonnegative x) (le_max_right _ _)
  have hnn2 : 0 ≤ ∫ z, m z * ‖gr z‖ ^ α ∂cylinderMeasure d T :=
    integral_nonneg_of_ae (by
      filter_upwards [hm0] with z hz
      exact mul_nonneg hz (Real.rpow_nonneg (norm_nonneg _) _))
  have hen := hsol.energy_ineq
  have key : (∫ x, D.m₀ x * max (-(a x)) 0 ∂torusMeasure d) +
      (1 / (2 * C₂)) * (∫ z, m z * ‖gr z‖ ^ α ∂cylinderMeasure d T) ≤ C₁ := by
    have := mul_le_mul_of_nonneg_left hapos hM₀0
    rw [hIΨ] at hFΨ
    simp only [hC₁]
    linarith
  have hC₂' : 0 < 1 / (2 * C₂) := by positivity
  have hle : C₁ ≤ |C₁| := le_abs_self _
  have hab0 : 0 ≤ |C₁| := abs_nonneg _
  constructor
  · nlinarith [mul_nonneg hab0 hC₂.le, mul_nonneg hnn2 hC₂'.le]
  · have h1 : (∫ z, m z * ‖gr z‖ ^ α ∂cylinderMeasure d T) ≤ 2 * C₂ * C₁ := by
      have : (1 / (2 * C₂)) * (∫ z, m z * ‖gr z‖ ^ α ∂cylinderMeasure d T) ≤ C₁ := by linarith
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at this
      linarith
    nlinarith [mul_nonneg hab0 hC₂.le]

end Main34

end

end Papers.GomesUcer2026
