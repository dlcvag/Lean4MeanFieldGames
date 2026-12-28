/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.Normalization
import Papers.GomesRicciardi2026.ConjugateFacts

/-!
# The shift does not change the weak solutions (paper 644–646)

Record: `docs/proposals/GR-P1.md`. `isWeakSolution_shift`: for `H̃ = H + c`,
`f̃ = f + c` (same `H_p`), `(u,m)` is a weak solution with the witnesses `g, τ, u0, uEnd, uLat` for
`(H,f)` iff it is for `(H̃,f̃)`. The only non-trivial points are that the shift moves both sides of
the Hamilton–Jacobi inequality by the integrable `c φ`, and that `H^*` shifts by `-c`
(`Hstar_shift`), which needs the supremum to be bounded: this is `Hstar_bddAbove` under
`Hypothesis`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r : ℝ} {u m : SpaceTime N → ℝ}
  {g : SpaceTime N → Point N} {τ : SignedMeasure (SpaceTime N)} {u0 uEnd : Point N → ℝ}
  {uLat : SpaceTime N → ℝ}

/-- Almost every point of the cylinder has `x` in the open box. -/
theorem ae_cylMeasure_mem_box (a b : Point N) (T : ℝ) :
    ∀ᵐ z ∂(cylMeasure a b T), z.2 ∈ boxOpen a b := by
  have : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T := ae_restrict_mem (by
    exact measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
  filter_upwards [this] with z hz using hz.2

/-- A test function of the class `TestTimeC1` is integrable on the cylinder. -/
theorem TestTimeC1.integrable (φ : TestTimeC1 N) (a b : Point N) (T : ℝ) :
    Integrable φ.toFun (cylMeasure a b T) := by
  have hcpt : IsCompact (closedCylinder a b T) := by
    unfold closedCylinder boxClosed
    exact isCompact_Icc.prod (isCompact_univ_pi fun i => isCompact_Icc)
  have hsub : cylinder a b T ⊆ closedCylinder a b T := by
    unfold cylinder closedCylinder boxOpen boxClosed
    exact Set.prod_mono Ioo_subset_Icc_self (Set.pi_mono fun i _ => Ioo_subset_Icc_self)
  have : IntegrableOn φ.toFun (closedCylinder a b T) :=
    φ.continuous.continuousOn.integrableOn_compact hcpt
  exact this.mono_set hsub

/-- `u φ_t` is integrable on the cylinder for `u` integrable and `φ ∈ TestTimeC1`. -/
theorem TestTimeC1.integrable_mul_dt (φ : TestTimeC1 N) (a b : Point N) (T : ℝ)
    (hu : Integrable u (cylMeasure a b T)) :
    Integrable (fun z => u z * φ.dt z) (cylMeasure a b T) := by
  have hcpt : IsCompact (closedCylinder a b T) := by
    unfold closedCylinder boxClosed
    exact isCompact_Icc.prod (isCompact_univ_pi fun i => isCompact_Icc)
  have hsub : cylinder a b T ⊆ closedCylinder a b T := by
    unfold cylinder closedCylinder boxOpen boxClosed
    exact Set.prod_mono Ioo_subset_Icc_self (Set.pi_mono fun i _ => Ioo_subset_Icc_self)
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn φ.continuous_dt.continuousOn
  refine hu.mul_bdd (c := B) φ.continuous_dt.aestronglyMeasurable ?_
  have : ∀ᵐ z ∂(cylMeasure a b T), z ∈ cylinder a b T := ae_restrict_mem (by
    exact measurableSet_Ioo.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
  filter_upwards [this] with z hz using hB z (hsub hz)

/-- One direction of the invariance under the shift: a weak solution for `(H,f)` is one for
`(H + c, f + c)` (paper 645), when the suprema defining `H^*` are bounded. -/
theorem isWeakSolution_shift_mp
    (hb : ∀ x ∈ boxOpen a b, ∀ p : Point N, BddAbove (range fun y : Point N => y ⬝ p - H x y))
    (c : ℝ) (h : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat) :
    IsWeakSolution a b T (shiftH c H) Hp (shiftF c f) m0 j uT q r u m g τ u0 uEnd uLat where
  value_bv := h.value_bv
  density_lq := h.density_lq
  density_nonneg := h.density_nonneg
  weighted_gradient := h.weighted_gradient
  terminal_trace := h.terminal_trace
  transport := h.transport
  hj_sub := by
    intro φ hφ
    obtain ⟨hi1, hi2, hle⟩ := h.hj_sub φ hφ
    have hφi : Integrable φ.toFun (cylMeasure a b T) := φ.integrable a b T
    have hcφ : Integrable (fun z => c * φ.toFun z) (cylMeasure a b T) := hφi.const_mul c
    have hui : Integrable (fun z => u z * φ.dt z) (cylMeasure a b T) :=
      φ.integrable_mul_dt a b T h.value_bv.integrable_u
    have hXi : Integrable (fun z => u z * φ.dt z + H z.2 (g z) * φ.toFun z)
        (cylMeasure a b T) := hui.add hi1
    have e1 : (fun z => shiftH c H z.2 (g z) * φ.toFun z) =
        fun z => H z.2 (g z) * φ.toFun z + c * φ.toFun z := by
      funext z; simp only [shiftH]; ring
    have e2 : (fun z => shiftF c f z.1 z.2 (m z) * φ.toFun z) =
        fun z => f z.1 z.2 (m z) * φ.toFun z + c * φ.toFun z := by
      funext z; simp only [shiftF]; ring
    have e3 : (fun z => u z * φ.dt z + shiftH c H z.2 (g z) * φ.toFun z) =
        fun z => (u z * φ.dt z + H z.2 (g z) * φ.toFun z) + c * φ.toFun z := by
      funext z; simp only [shiftH]; ring
    refine ⟨by rw [e1]; exact hi1.add hcφ, by rw [e2]; exact hi2.add hcφ, ?_⟩
    rw [e3, e2, integral_add hXi hcφ, integral_add hi2 hcφ]
    linarith
  hj_eq := by
    filter_upwards [h.hj_eq] with z hz hm
    have := hz hm
    simp only [shiftH, shiftF]
    linarith
  energy_integrable := by
    refine h.energy_integrable.congr ?_
    filter_upwards [ae_cylMeasure_mem_box a b T] with z hz
    simp only [Hstar_shift H c z.2 _ (hb z.2 hz _), shiftF]
    ring_nf
  energy_eq := by
    have hae : (fun z => m z * (Hstar H z.2 (Hp z.2 (g z)) + f z.1 z.2 (m z))) =ᵐ[cylMeasure a b T]
        fun z => m z * (Hstar (shiftH c H) z.2 (Hp z.2 (g z)) + shiftF c f z.1 z.2 (m z)) := by
      filter_upwards [ae_cylMeasure_mem_box a b T] with z hz
      simp only [Hstar_shift H c z.2 _ (hb z.2 hz _), shiftF]
      ring_nf
    rw [← integral_congr_ae hae]
    exact h.energy_eq

/-- **The shift of `H` and `f` by a constant does not change the weak solutions** (paper 644–646).
Under `Hypothesis`, `(u,m)` with witnesses is a weak solution for `(H,f)` iff for `(H+c,f+c)`. -/
theorem isWeakSolution_shift {C : ℝ} (hp : Hypothesis a b T H Hp f m0 j uT q r C) (c : ℝ) :
    IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat ↔
      IsWeakSolution a b T (shiftH c H) Hp (shiftF c f) m0 j uT q r u m g τ u0 uEnd uLat := by
  have hb : ∀ x ∈ boxOpen a b, ∀ p : Point N, BddAbove (range fun y : Point N => y ⬝ p - H x y) :=
    fun x hx p => Hstar_bddAbove hp hx p
  refine ⟨isWeakSolution_shift_mp hb c, fun h => ?_⟩
  have hb' : ∀ x ∈ boxOpen a b, ∀ p : Point N,
      BddAbove (range fun y : Point N => y ⬝ p - shiftH c H x y) := by
    intro x hx p
    obtain ⟨B, hB⟩ := hb x hx p
    refine ⟨B - c, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := hB ⟨y, rfl⟩
    simp only [shiftH]
    linarith
  have h2 := isWeakSolution_shift_mp hb' (-c) h
  have e1 : shiftH (-c) (shiftH c H) = H := by
    funext x p; simp [shiftH]
  have e2 : shiftF (-c) (shiftF c f) = f := by
    funext t x s; simp [shiftF]
  rw [e1, e2] at h2
  exact h2

end GomesRicciardiChallenge
