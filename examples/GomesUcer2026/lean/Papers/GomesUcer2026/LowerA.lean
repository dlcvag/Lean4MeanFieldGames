/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.LowerAAux

/-!
# `prop:uepsi-lower-bound-A` (`main.tex` 1722–1830)

The paper tests the transport equation with `φ⁻`, `φ = u_ε + c(T - t) + ‖u_T‖_∞`, where
`H(·,0,0) ≤ c`. The integrand of `transport-epsi-on.one.side` is estimated pointwise
(`slack_pointwise`: `integrand-on-the-negative-part-of-test-function-also-negative-blue` and
`remove-u-epsi-by-increasing-function-trick-blue`), the integral identity shows that the slack has
vanishing integral, and therefore `(φ⁻)_t = 0`, so that `φ⁻ = 0` on every slice by the
zero-terminal Poincaré inequality.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGreen
open AnalysisBase.Sobolev.CylinderNegativePart

namespace Papers.GomesUcer2026

noncomputable section

theorem c1_val {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (g : ℝ≥0∞) [Fact (1 ≤ g)] (ψ : C1PeriodicTest d) :
    ((c1SobolevGraph hT g ψ).1 none : Q d → ℝ) =ᵐ[cylinderMeasure d T] ψ.toCylinder :=
  MemLp.coeFn_toLp ((ψ.toCylinder_memLp_top T).mono_exponent le_top)

theorem c1_time {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (g : ℝ≥0∞) [Fact (1 ≤ g)] (ψ : C1PeriodicTest d) :
    ((c1SobolevGraph hT g ψ).1 (some none) : Q d → ℝ) =ᵐ[cylinderMeasure d T] ψ.timeDeriv :=
  MemLp.coeFn_toLp ((ψ.timeDeriv_memLp_top T).mono_exponent le_top)

theorem c1_space {d : ℕ} {T : ℝ} (hT : 0 ≤ T) (g : ℝ≥0∞) [Fact (1 ≤ g)] (ψ : C1PeriodicTest d)
    (i : Fin d) :
    ((c1SobolevGraph hT g ψ).1 (some (some i)) : Q d → ℝ) =ᵐ[cylinderMeasure d T]
      ψ.spaceDeriv i :=
  MemLp.coeFn_toLp ((ψ.spaceDeriv_memLp_top T i).mono_exponent le_top)

/-- The pointwise estimate of `integrand-on-the-negative-part-of-test-function-also-negative-blue`
and of the monotone trick, on `{φ < 0}`. -/
theorem slack_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ c ε M τ H H0 : ℝ} {p g : E} (hγ : 1 < γ) (hc : 0 < c) (hε : 0 < ε) (hM : 0 ≤ M)
    (hcontact : M * τ = M * H) (hconv : 0 < M → -H0 ≤ inner ℝ g p - H) (hH0 : 0 < M → H0 ≤ c) :
    ε * ((c ^ (γ - 1) - |τ| ^ (γ - 2) * τ) * (c - τ)) ≤
      ε * c ^ (γ - 1) * (c - τ) - M * (-(c - τ) + inner ℝ g (-p)) -
        ε * (inner ℝ (‖p‖ ^ (γ - 2) • p) (-p) + |τ| ^ (γ - 2) * τ * (c - τ)) := by
  have hγ0 : 0 < γ := by linarith
  have h1 : M * (-(c - τ) + inner ℝ g (-p)) ≤ 0 := by
    rcases hM.eq_or_lt with h | h
    · rw [← h]; simp
    · have := hconv h
      have := hH0 h
      have e : M * (-(c - τ) + inner ℝ g (-p)) = M * (H - c - inner ℝ g p) := by
        rw [inner_neg_right]; linarith
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos hM (by linarith)
  have h2 : inner ℝ (‖p‖ ^ (γ - 2) • p) (-p) = -‖p‖ ^ γ := by
    rw [inner_neg_right, inner_rpow_self p hγ0]
  have h3 : 0 ≤ ‖p‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  rw [h2]
  nlinarith [mul_nonneg hε.le h3]

section Main

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- `prop:uepsi-lower-bound-A`: `sup_s ess sup_x u⁻(s,x) ≤ C` when `H(·,0,0) ≤ c`. -/
theorem lower_bound_A (hA : ∃ c : ℝ, ∀ᵐ z ∂cylinderMeasure d T, D.H z 0 0 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        ∀ s : ℝ, ∀ hs : s ∈ Icc 0 T,
          ∀ᵐ x ∂torusMeasure d, max (-(sliceTrace D.hT g hs u x)) 0 ≤ C := by
  obtain ⟨c0, hc0⟩ := hA
  obtain ⟨K, hK0, hK⟩ := exists_bound_uT D
  set c : ℝ := max c0 0 + 1 with hcdef
  have hc : 0 < c := by positivity
  have hHc : ∀ᵐ z ∂cylinderMeasure d T, D.H z 0 0 ≤ c := by
    filter_upwards [hc0] with z hz
    have := le_max_left c0 0
    linarith
  have hT := D.hT
  have hγ := D.gamma_gt_one
  refine ⟨c * T + K + 1, by positivity, fun ε hε hε1 m u h s hs => ?_⟩
  set ψ := affineTime d c T K with hψ
  set L : SobolevGraph d T g := c1SobolevGraph hT.le g ψ with hL
  set φ : SobolevGraph d T g := u + L with hφ
  set w : SobolevGraph d T g := negPart φ with hw
  have hmz : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ m z := (Lp.coeFn_nonneg m).2 h.1
  -- traces of `L`
  have hLs : ∀ {t : ℝ} (ht : t ∈ Icc 0 T), ∀ᵐ x ∂torusMeasure d,
      sliceTrace D.hT g ht L x = c * (T - t) + K := by
    intro t ht
    have h1 := sliceTrace_c1 D.hT g ht ψ
    change (sliceTrace D.hT g ht (c1SobolevGraph D.hT.le g ψ) : _ → ℝ) =ᵐ[_] _
    rw [h1]
    filter_upwards [MemLp.coeFn_toLp ((ψ.slice_memLp_top t).mono_exponent le_top)] with x hx
    rw [hx]; rfl
  have hTT : T ∈ Icc 0 T := right_mem_Icc.2 hT.le
  have hφT : ∀ᵐ x ∂torusMeasure d, 0 ≤ terminalTrace D.hT g φ x := by
    filter_upwards [Lp.coeFn_add (terminalTrace D.hT g u) (terminalTrace D.hT g L),
      h.2.1, hLs hTT] with x h1 h2 h3
    have e : terminalTrace D.hT g φ = terminalTrace D.hT g u + terminalTrace D.hT g L :=
      map_add _ _ _
    rw [e, h1, Pi.add_apply, h2]
    have h4 : terminalTrace D.hT g L x = K := by
      have e1 : terminalTrace D.hT g L x = sliceTrace D.hT g hTT L x := rfl
      rw [e1, h3]
      ring
    rw [h4]
    have := (abs_le.1 (hK x)).1
    linarith
  have hw0 : terminalTrace D.hT g w = 0 := terminalTrace_negPart_eq_zero D.hT φ hφT
  have hwmem : w.1 ∈ terminalWeakGraph d T g :=
    (mem_terminalWeakGraph_iff_terminalTrace_eq_zero D.hT w).2 hw0
  -- jets
  have hjets : ∀ᵐ z ∂cylinderMeasure d T, dt φ z = dt u z - c ∧ dx φ z = dx u z ∧
      dt w z = (if φ.1 none z < 0 then -dt φ z else 0) ∧
      dx w z = (if φ.1 none z < 0 then -dx φ z else 0) := by
    have hx := ae_all_iff.2 fun i : Fin d => c1_space hT.le g ψ i
    have hxw := ae_all_iff.2 fun i : Fin d => negPart_some φ (some i)
    have hxa := ae_all_iff.2 fun i : Fin d =>
      Lp.coeFn_add (u.1 (some (some i))) (L.1 (some (some i)))
    filter_upwards [c1_time hT.le g ψ, Lp.coeFn_add (u.1 (some none)) (L.1 (some none)), hx, hxw,
      hxa, negPart_some φ none] with z h1 h2 h3 h4 h5 h6
    refine ⟨?_, ?_, h6, ?_⟩
    · have e : φ.1 (some none) z = u.1 (some none) z + L.1 (some none) z := h2
      have : L.1 (some none) z = ψ.timeDeriv z := h1
      show φ.1 (some none) z = _
      rw [e, this, affineTime_timeDeriv]; unfold dt; ring
    · ext i
      have e1 : L.1 (some (some i)) z = ψ.spaceDeriv i z := h3 i
      have e : φ.1 (some (some i)) z = u.1 (some (some i)) z + L.1 (some (some i)) z := h5 i
      show φ.1 (some (some i)) z = _
      rw [e, e1, affineTime_spaceDeriv, add_zero]; rfl
    · ext i
      have := h4 i
      by_cases hneg : φ.1 none z < 0
      · simp only [hneg, ite_true] at this ⊢
        simpa [dx] using this
      · simp only [hneg, ite_false] at this ⊢
        simpa [dx] using this
  have hval : ∀ᵐ z ∂cylinderMeasure d T,
      φ.1 none z = val u z + c * (T - z.1) + K := by
    filter_upwards [Lp.coeFn_add (u.1 none) (L.1 none), c1_val hT.le g ψ] with z h1 h2
    have e : φ.1 none z = u.1 none z + L.1 none z := h1
    have : L.1 none z = ψ.toCylinder z := h2
    rw [e, this, affineTime_toCylinder]; unfold val; ring
  -- convexity and monotonicity of the data
  have hconvz : ∀ᵐ z ∂cylinderMeasure d T, ∀ (p : E d) (mn : ℝ≥0), 0 < mn →
      -D.H z 0 mn ≤ inner ℝ (D.G z p mn) p - D.H z p mn ∧ D.H z 0 mn ≤ D.H z 0 0 := by
    filter_upwards [D.continuous_HG, D.gradient_H, D.monotone_HG] with z hcont hgrad hmon p mn hmn
    have hm0 : (0 : ℝ) < mn := by exact_mod_cast hmn
    refine ⟨?_, ?_⟩
    · refine convex_ray_ineq (f := fun q => D.H z q mn) (G := fun q => D.G z q mn)
        (fun q => hgrad q mn) (hcont.2.comp (continuous_id.prodMk continuous_const)) ?_ p
      intro p₁ p₂
      have h := hmon p₁ p₂ mn mn
      rw [sub_self, mul_zero, zero_add, ← smul_sub, inner_smul_left] at h
      simp only [conj_trivial] at h
      exact nonneg_of_mul_nonneg_right h hm0
    · have h := hmon 0 0 mn 0
      simp only [sub_self, inner_zero_right, add_zero, NNReal.coe_zero, sub_zero] at h
      have : 0 ≤ (-D.H z 0 mn + D.H z 0 0) := nonneg_of_mul_nonneg_left h hm0
      linarith
  -- the slack
  set Tl : Q d → ℝ := fun z => if φ.1 none z < 0 then
    (c ^ (gamma α β - 1) - |dt u z| ^ (gamma α β - 2) * dt u z) * (c - dt u z) else 0 with hTl
  set S : Q d → ℝ := fun z => ε * c ^ (gamma α β - 1) * dt w z - transport D m u w z -
    ε * regularizer (gamma α β) u w z with hS
  have hpt : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ ε * Tl z ∧ ε * Tl z ≤ S z ∧
      (Tl z = 0 → dt w z = 0) := by
    filter_upwards [hj_complementarity D h, hmz, hjets, hconvz, hHc] with z hjz hmz' hj hcv hHcz
    obtain ⟨hdφ, hxφ, hdw, hxw⟩ := hj
    by_cases hneg : φ.1 none z < 0
    · simp only [hneg, ite_true] at hdw hxw
      have hTl' : Tl z = (c ^ (gamma α β - 1) - |dt u z| ^ (gamma α β - 2) * dt u z) *
          (c - dt u z) := by simp [hTl, hneg]
      have hpow := power_trick hγ hc (dt u z)
      have hdw' : dt w z = c - dt u z := by rw [hdw, hdφ]; ring
      have hxw' : dx w z = -dx u z := by rw [hxw, hxφ]
      refine ⟨?_, ?_, ?_⟩
      · rw [hTl']; exact mul_nonneg hε.le hpow.1
      · have hM : ((Real.toNNReal (m z) : ℝ≥0) : ℝ) = m z := Real.coe_toNNReal _ hmz'
        have hcont : m z * dt u z = m z * D.H z (dx u z) (Real.toNNReal (m z)) := by
          have := hjz.2.1
          unfold hj at this
          linarith [mul_sub (m z) (dt u z) (D.H z (dx u z) (Real.toNNReal (m z)))]
        have key := slack_pointwise (E := E d) (γ := gamma α β) (c := c) (ε := ε) (M := m z)
          (τ := dt u z) (H := D.H z (dx u z) (Real.toNNReal (m z)))
          (H0 := D.H z 0 (Real.toNNReal (m z))) (p := dx u z)
          (g := D.G z (dx u z) (Real.toNNReal (m z))) hγ hc hε hmz' hcont
          (fun hpos => (hcv _ _ (Real.toNNReal_pos.2 hpos)).1)
          (fun hpos => (hcv (dx u z) _ (Real.toNNReal_pos.2 hpos)).2.trans hHcz)
        rw [hTl']
        simp only [hS]
        unfold transport regularizer
        rw [hdw', hxw']
        exact key
      · intro h0
        rw [hTl'] at h0
        rw [hdw']
        have := (hpow.2 (by rw [h0])).symm
        linarith
    · simp only [hneg, ite_false] at hdw hxw
      have hTl' : Tl z = 0 := by simp [hTl, hneg]
      refine ⟨by simp [hTl'], ?_, fun _ => hdw⟩
      simp only [hS]
      unfold transport regularizer
      rw [hdw, hxw, hTl']
      simp
  -- the integral identity
  have hint := h.2.2.1 0 w
  have hdti : Integrable (dt w) (cylinderMeasure d T) := integrable_dt D w
  have hSint : Integrable S (cylinderMeasure d T) :=
    ((hdti.const_mul (ε * c ^ (gamma α β - 1))).sub hint.2.1).sub (hint.2.2.1.const_mul ε)
  have hSnn : 0 ≤ᵐ[cylinderMeasure d T] S := by
    filter_upwards [hpt] with z hz
    exact (mul_nonneg hε.le (by
      simp only [hTl]; split_ifs with hn
      · exact (power_trick hγ hc _).1
      · exact le_rfl)).trans hz.2.1
  have hs0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have htr0 : ∀ᵐ x ∂torusMeasure d, 0 ≤ initialTrace D.hT g w x := by
    filter_upwards [sliceTrace_negPart D.hT φ hs0] with x hx
    have : initialTrace D.hT g w x = max (-(sliceTrace D.hT g hs0 φ x)) 0 := hx
    rw [this]; exact le_max_right _ _
  have hdtw : ∫ z, dt w z ∂cylinderMeasure d T = -∫ x, initialTrace D.hT g w x ∂torusMeasure d := by
    rw [integral_dt_general D w, integral_sub (by
      exact (Lp.memLp (terminalTrace D.hT g w)).integrable (Fact.out : 1 ≤ g))
      (integrable_sliceTrace D hs0 w)]
    have : (∫ x, terminalTrace D.hT g w x ∂torusMeasure d) = 0 := by
      rw [hw0]
      rw [integral_congr_ae (Lp.coeFn_zero ℝ g (torusMeasure d))]
      simp
    rw [this]; ring
  have hbd : 0 ≤ boundary D w := integral_nonneg_of_ae (by
    filter_upwards [htr0] with x hx using mul_nonneg (D.m₀_nonnegative x) hx)
  have hI0 : 0 ≤ ∫ x, initialTrace D.hT g w x ∂torusMeasure d := integral_nonneg_of_ae htr0
  have hSle : ∫ z, S z ∂cylinderMeasure d T ≤ 0 := by
    have e : ∫ z, S z ∂cylinderMeasure d T =
        ε * c ^ (gamma α β - 1) * (∫ z, dt w z ∂cylinderMeasure d T) -
          (∫ z, transport D m u w z ∂cylinderMeasure d T) -
          ε * ∫ z, regularizer (gamma α β) u w z ∂cylinderMeasure d T := by
      simp only [hS]
      have hA : Integrable (fun z => ε * c ^ (gamma α β - 1) * dt w z) (cylinderMeasure d T) :=
        hdti.const_mul _
      have hAB : Integrable (fun z => ε * c ^ (gamma α β - 1) * dt w z - transport D m u w z)
          (cylinderMeasure d T) := hA.sub hint.2.1
      have hC : Integrable (fun z => ε * regularizer (gamma α β) u w z) (cylinderMeasure d T) :=
        hint.2.2.1.const_mul ε
      have i1 := integral_sub hAB hC
      have i2 := integral_sub hA hint.2.1
      rw [i1, i2, integral_const_mul, integral_const_mul]
    have hT2 := regularized_transport D h w hw0
    rw [e, hdtw]
    have : 0 ≤ ε * c ^ (gamma α β - 1) * ∫ x, initialTrace D.hT g w x ∂torusMeasure d :=
      mul_nonneg (mul_nonneg hε.le (Real.rpow_nonneg hc.le _)) hI0
    nlinarith
  have hS0 : S =ᵐ[cylinderMeasure d T] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hSnn hSint).1 (le_antisymm hSle (integral_nonneg_of_ae hSnn))
  have hdt0 : ∀ᵐ z ∂cylinderMeasure d T, dt w z = 0 := by
    filter_upwards [hS0, hpt] with z h0 hz
    have h1 : S z = 0 := h0
    have h2 : ε * Tl z = 0 := le_antisymm (h1 ▸ hz.2.1) hz.1
    exact hz.2.2 ((mul_eq_zero.1 h2).resolve_left hε.ne')
  have hwt : w.1 (some none) = 0 := Lp.ext (by
    filter_upwards [hdt0, Lp.coeFn_zero ℝ g (cylinderMeasure d T)] with z h1 h2
    rw [h2]; exact h1)
  have hnorm := norm_sliceTrace_le_of_mem_terminalWeakGraph D.hT hs w hwmem
  rw [hwt, norm_zero, mul_zero] at hnorm
  have hsw : sliceTrace D.hT g hs w = 0 := norm_le_zero_iff.1 hnorm
  have hsφ : ∀ᵐ x ∂torusMeasure d, 0 ≤ sliceTrace D.hT g hs φ x := by
    filter_upwards [sliceTrace_negPart D.hT φ hs, Lp.coeFn_zero ℝ g (torusMeasure d)] with x h1 h2
    have h3 : sliceTrace D.hT g hs w x = max (-(sliceTrace D.hT g hs φ x)) 0 := h1
    rw [hsw, h2] at h3
    have := le_max_left (-(sliceTrace D.hT g hs φ x)) 0
    simp only [Pi.zero_apply] at h3
    linarith
  filter_upwards [hsφ, Lp.coeFn_add (sliceTrace D.hT g hs u) (sliceTrace D.hT g hs L), hLs hs]
    with x h1 h2 h3
  have e : sliceTrace D.hT g hs φ = sliceTrace D.hT g hs u + sliceTrace D.hT g hs L :=
    map_add _ _ _
  rw [e, h2, Pi.add_apply, h3] at h1
  refine max_le ?_ (by positivity)
  have : 0 ≤ c * s := mul_nonneg hc.le hs.1
  nlinarith [h1]

end Main

end

end Papers.GomesUcer2026
