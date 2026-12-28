/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LocalEnergyLateral
import Papers.GomesRicciardi2026.ExistenceMFGFlux
import Papers.GomesRicciardi2026.MassSlicesSlices
import Papers.GomesRicciardi2026.MassSlicesProps
import Papers.GomesRicciardi2026.PointwiseDual
import Papers.GomesRicciardi2026.DualityMain
import Papers.GomesRicciardi2026.RelaxedExistenceMain

/-!
# The localized energy identity along a recovery sequence (packet P15, paper 2192–2225)

Record: `docs/proposals/GR-UNIQUENESS.md`. No new definition.

`lem81` and `gen_dual_eq`. For a minimizer `d` of `𝒦`, with the minimizer `(m,w)` of `𝓜`, the real
cost `ℓ = m L(x,w/m)` and the energy identity `dual_eq` at time `T`, and a recovery sequence
`(v_k, S_k)` of `d` whose time slices pair with `m(t)` to the slice of the limit, one has for a.e.
`t`

`∫ u0 m₀ + ∫_{(0,t)×∂Ω} j u_Lat = ∫_Ω u(t) m(t) dx + ∫_{Q_t} (ℓ + m α)`.

The proof is the paper's: `generalformula` for `ξ = v_k` (`generalformula`, on `[0,t]` and on
`[0,T]`; subtracting gives the identity on `[t,T]`), the pointwise Fenchel bound
`-(m ∂_t v_k + w ⬝ ∇v_k) ≤ ℓ + m S_k` (the Hamiltonian defect is nonnegative), the identification
of the slices of `m` with the pairing (`slice_identification_countable`), the limit `k → ∞`, and
`dual_eq` to turn the two inequalities into an equality. The convergence of the slice pairings is
the hypothesis `hslice` (it is the content of Simon's compactness in the paper; see
`LocalEnergySlice`). The endpoint of the second inequality is the terminal pairing at `T`
(`GR-LOCAL-ENDPOINT`: the paper prints `∫ u_T m(t,x)`).

* `integral_split_time`: `∫_{Q_T} F = ∫_{Q_t} F + ∫_{t ≤ s ≤ T} F`.
* `pairing_defect_bound`: the pointwise bound `-(m ∂_t v + w ⬝ ∇v) ≤ ℓ + m S`.
* `pairing_formula`: `generalformula` for a `C¹` pair.
* `local_energy_of_slice`: the localized energy identity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

section Core

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ}
  {q r C Cd : ℝ}

/-- Splitting the integral over `Q_T` at time `t`. -/
theorem integral_split_time {F : SpaceTime (n + 1) → ℝ}
    (hF : Integrable F (cylMeasure a b T)) {t : ℝ} (htT : t ≤ T) :
    ∫ z, F z ∂(cylMeasure a b T) =
      (∫ z, F z ∂(cylMeasure a b t)) +
        ∫ z in {z : SpaceTime (n + 1) | z.1 < t}ᶜ, F z ∂(cylMeasure a b T) := by
  have hs : MeasurableSet {z : SpaceTime (n + 1) | z.1 < t} :=
    measurableSet_lt measurable_fst measurable_const
  rw [← integral_add_compl hs hF, cylMeasure_restrict_lt a b htT]

/-- **The pointwise bound** (2205–2207): `-(m ∂_t v + w ⬝ ∇v) ≤ ℓ + m S` a.e. in `Q_T`, for a
`C¹` function with `-v_t + H(x,∇v) ≤ S`. It is the nonnegativity of the Hamiltonian defect
`ℓ + w ⬝ ∇v + m H(x,∇v)`. -/
theorem pairing_defect_bound (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd)
    {m : SpaceTime (n + 1) → ℝ} {w : SpaceTime (n + 1) → Point (n + 1)} (hmm : Measurable m)
    (hwm : Measurable w) (hadm : IsAdmissible a b T m0 j m w)
    (hmq : MemLp m (ENNReal.ofReal q) (cylMeasure a b T))
    {ℓ : SpaceTime (n + 1) → ℝ} (hℓI : Integrable ℓ (cylMeasure a b T))
    (hℓ : (fun z => perspective (LagE H z.2) (m z, toE (w z))) =ᵐ[cylMeasure a b T]
      fun z => ((ℓ z : ℝ) : EReal))
    {v : C1Cyl a b T} (hv : v ∈ termSet a b T uT) {S : SpaceTime (n + 1) → ℝ}
    (hS : MemLp S (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hHJ : ∀ z ∈ cylinder a b T, -(v.dt z) + H z.2 (v.grad z) ≤ S z) :
    ∀ᵐ z ∂(cylMeasure a b T),
      -(m z * v.dt z + w z ⬝ v.grad z) ≤ ℓ z + m z * S z := by
  have hnn := (ham_defect_bound hp hpos hmm hwm hadm hmq hℓI hℓ hv hS hHJ).1
  filter_upwards [hnn, hadm.nonneg_m, ae_restrict_mem (measurableSet_cylinder a b T)]
    with z h1 hmz hz
  have h3 := mul_nonneg hmz (sub_nonneg.mpr (hHJ z hz))
  nlinarith

/-- **`generalformula` for a `C¹` pair**, on `Q_t`, `0 ≤ t ≤ T`. -/
theorem pairing_formula (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd)
    {m : SpaceTime (n + 1) → ℝ} {w : SpaceTime (n + 1) → Point (n + 1)}
    (hadm : IsAdmissible a b T m0 j m w) (v : C1Cyl a b T) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (∫ z, (m z * v.dt z + w z ⬝ v.grad z) ∂(cylMeasure a b t))
      + (∫ x, v.val (0, x) * m0 x ∂(boxMeasure a b))
      + ∫ z, j z * v.val z ∂(lateralMeasure a b t)
      = slicePairing a b m0 j w t (fun x => v.val (t, x)) := by
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  have h := generalformula hT hab (integrable_m0 hp hpos) (integrable_j hp hpos) hadm
    (ξ := v.val) (v.lipschitzOn hT hab) ht0 htT
  have e : (∫ z, (m z * v.dt z + w z ⬝ v.grad z) ∂(cylMeasure a b t)) =
      ∫ z, (m z * fderiv ℝ v.val z (1, 0) +
        w z ⬝ (fun i => fderiv ℝ v.val z (0, Pi.single i 1))) ∂(cylMeasure a b t) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_cylinder a b t)] with z hz
    have hz' : z ∈ cylinder a b T := cylinder_mono a b htT hz
    have e1 : fderiv ℝ v.val z (1, 0) = v.dt z := by
      simp only [C1Cyl.dt, v.fderiv_val hz']
    have e2 : (fun i => fderiv ℝ v.val z (0, Pi.single i 1)) = v.grad z := by
      funext i
      simp only [C1Cyl.grad, v.fderiv_val hz']
    rw [e1, e2]
  rw [e]
  exact h

/-- `∫_{Q_t} m S_k → ∫_{Q_t} m α` for `S_k → α` in `L^{q'}(Q_T)`. -/
theorem tendsto_cyl_mul_source (hq : 1 < q) {m α : SpaceTime (n + 1) → ℝ}
    (hmq : MemLp m (ENNReal.ofReal q) (cylMeasure a b T))
    (hα : MemLp α (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    {S : ℕ → SpaceTime (n + 1) → ℝ}
    (hSmem : ∀ k, MemLp (S k) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hS1 : Tendsto (fun k => eLpNorm (fun z => S k z - α z) (ENNReal.ofReal (conjExp q))
      (cylMeasure a b T)) atTop (𝓝 0)) {t : ℝ} (htT : t ≤ T) :
    Tendsto (fun k => ∫ z, m z * S k z ∂(cylMeasure a b t)) atTop
      (𝓝 (∫ z, m z * α z ∂(cylMeasure a b t))) := by
  have hmono : cylMeasure a b t ≤ cylMeasure a b T := cylMeasure_mono a b htT
  have hq' : 1 ≤ conjExp q := (one_lt_conjExp hq).le
  have h1 : Tendsto (fun k => eLpNorm (fun z => S k z - α z) (ENNReal.ofReal (conjExp q))
      (cylMeasure a b t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS1 (fun k => bot_le)
      (fun k => eLpNorm_mono_measure _ hmono)
  have h2 := tendsto_integral_norm_rpow_of_eLpNorm hq'
    (fun k => (((hSmem k).sub hα).mono_measure hmono).aestronglyMeasurable) h1
  exact tendsto_integral_mul_of_Lp hq (hmq.mono_measure hmono) (hα.mono_measure hmono)
    (fun k => (hSmem k).mono_measure hmono) h2

/-- **The localized energy identity** (`lem81`, `gen_dual_eq`, 2192–2225): see the file header. -/
theorem local_energy_of_slice (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd)
    {d : RelaxedData (n + 1)} (hd : d.IsAdmissible a b T H uT q r)
    {m : SpaceTime (n + 1) → ℝ} {w : SpaceTime (n + 1) → Point (n + 1)} (hmm : Measurable m)
    (hwm : Measurable w) (hadm : IsAdmissible a b T m0 j m w)
    (hmq : MemLp m (ENNReal.ofReal q) (cylMeasure a b T))
    {ℓ : SpaceTime (n + 1) → ℝ} (hℓI : Integrable ℓ (cylMeasure a b T))
    (hℓ : (fun z => perspective (LagE H z.2) (m z, toE (w z))) =ᵐ[cylMeasure a b T]
      fun z => ((ℓ z : ℝ) : EReal))
    (hE : (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
          ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) =
        terminalPairing a b T m0 j uT w + (∫ z, m z * d.α z ∂(cylMeasure a b T))
          + ∫ z, ℓ z ∂(cylMeasure a b T))
    {v : ℕ → C1Cyl a b T} {S : ℕ → SpaceTime (n + 1) → ℝ}
    (hvT : ∀ k, v k ∈ termSet a b T uT)
    (hHJ : ∀ k, ∀ z ∈ cylinder a b T, -((v k).dt z) + H z.2 ((v k).grad z) ≤ S k z)
    (hSmem : ∀ k, MemLp (S k) (ENNReal.ofReal (conjExp q)) (cylMeasure a b T))
    (hS1 : Tendsto (fun k => eLpNorm (fun z => S k z - d.α z) (ENNReal.ofReal (conjExp q))
      (cylMeasure a b T)) atTop (𝓝 0))
    (hv1 : Tendsto (fun k => eLpNorm (fun z => (v k).val z - d.v z) 1 (cylMeasure a b T))
      atTop (𝓝 0))
    (hvr : ∀ i, Tendsto (fun k => eLpNorm (fun z => (v k).grad z i - d.g z i)
      (ENNReal.ofReal r) (cylMeasure a b T)) atTop (𝓝 0))
    (hI : Tendsto (fun k => ∫ x, (v k).val (0, x) * m0 x ∂(boxMeasure a b)) atTop
      (𝓝 (∫ x, d.u0 x * m0 x ∂(boxMeasure a b))))
    (hslice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Tendsto (fun k => ∫ x, m (t, x) * (v k).val (t, x) ∂(boxMeasure a b)) atTop
        (𝓝 (∫ x, m (t, x) * d.v (t, x) ∂(boxMeasure a b)))) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
          ∫ z, j z * d.uLat z ∂(lateralMeasure a b t) =
        (∫ x, m (t, x) * d.v (t, x) ∂(boxMeasure a b)) +
          ∫ z, (ℓ z + m z * d.α z) ∂(cylMeasure a b t) := by
  classical
  have hab := hp.box_nondeg
  have hT := hp.time_pos
  have hq := hp.q_gt
  have hr1 : 1 ≤ r := hp.r_gt.le
  set μ := cylMeasure a b T with hμ
  have hm0 := integrable_m0 hp hpos
  have hjI := integrable_j hp hpos
  have hmI := hadm.integrable_m
  have hwI := hadm.integrable_w
  -- the weight `j`
  have hjm : AEStronglyMeasurable j (lateralMeasure a b T) :=
    (memLp_top_lateral hp hpos).aestronglyMeasurable
  have hjC : ∀ᵐ z ∂(lateralMeasure a b T), |j z| ≤ Cd := by
    filter_upwards [ae_lateralSet a b T (fun i => (hab i).le)] with z hz
    have h := hpos.j_bounds z hz
    have hc := hpos.C_pos
    exact abs_le.2 ⟨by linarith [inv_pos.2 hc, h.1], h.2⟩
  -- the identification of the slices, for all `k` at once
  have hid := slice_identification_countable hT hab hm0 hjI hadm
    (ξ := fun k => (v k).val) (fun k => (v k).lipschitzOn hT hab)
  filter_upwards [hid, hslice, ae_restrict_mem measurableSet_Ioo] with t hidt hslt ht
  have ht0 : 0 ≤ t := ht.1.le
  have htT : t ≤ T := ht.2.le
  -- notation
  set I0k : ℕ → ℝ := fun k => ∫ x, (v k).val (0, x) * m0 x ∂(boxMeasure a b) with hI0k
  set Ck : ℝ → ℕ → ℝ := fun s k =>
    ∫ z, (m z * (v k).dt z + w z ⬝ (v k).grad z) ∂(cylMeasure a b s) with hCk
  set Jk : ℝ → ℕ → ℝ := fun s k => ∫ z, j z * (v k).val z ∂(lateralMeasure a b s) with hJk
  set Lk : ℝ → ℕ → ℝ := fun s k => ∫ z, (ℓ z + m z * S k z) ∂(cylMeasure a b s) with hLk
  set Pk : ℕ → ℝ := fun k => ∫ x, m (t, x) * (v k).val (t, x) ∂(boxMeasure a b) with hPk
  -- the formula at `t` and at `T`
  have hgf : ∀ k, Ck t k + I0k k + Jk t k = Pk k := fun k => by
    exact (pairing_formula hp hpos hadm (v k) ht0 htT).trans (hidt k).2.symm
  have hgfT : ∀ k, Ck T k + I0k k + Jk T k = terminalPairing a b T m0 j uT w := fun k => by
    have := pairing_formula hp hpos hadm (v k) hT.le le_rfl
    rw [this, ← slicePairing_top (m0 := m0) (j := j)]
    exact slicePairing_congr (fun i => (hab i).le) (fun x hx => hvT k x hx) T
  -- the pointwise bounds, integrated
  have hbd : ∀ k, ∀ᵐ z ∂μ, -(m z * (v k).dt z + w z ⬝ (v k).grad z) ≤ ℓ z + m z * S k z :=
    fun k => pairing_defect_bound hp hpos hmm hwm hadm hmq hℓI hℓ (hvT k) (hSmem k) (hHJ k)
  have hcI : ∀ k, Integrable (fun z => m z * (v k).dt z + w z ⬝ (v k).grad z) μ :=
    fun k => integrable_pairing hmI hwI (v k)
  have hmS : ∀ k, Integrable (fun z => m z * S k z) μ :=
    fun k => integrable_mul_of_Lq hq hmq (hSmem k)
  have hLI : ∀ k, Integrable (fun z => ℓ z + m z * S k z) μ := fun k => hℓI.add (hmS k)
  have hmono : cylMeasure a b t ≤ μ := cylMeasure_mono a b htT
  -- (a) `C_k(t) ≥ -Λ_k(t)`
  have ha : ∀ k, -Lk t k ≤ Ck t k := fun k => by
    have h1 : (∫ z, -(m z * (v k).dt z + w z ⬝ (v k).grad z) ∂(cylMeasure a b t)) ≤
        ∫ z, (ℓ z + m z * S k z) ∂(cylMeasure a b t) :=
      integral_mono_ae ((hcI k).mono_measure hmono).neg ((hLI k).mono_measure hmono)
        ((Measure.absolutelyContinuous_of_le hmono).ae_le (hbd k))
    rw [integral_neg] at h1
    simp only [hCk, hLk]
    linarith
  -- (b) `C_k(T) - C_k(t) ≥ -(Λ_k(T) - Λ_k(t))`
  have hb : ∀ k, -(Lk T k - Lk t k) ≤ Ck T k - Ck t k := fun k => by
    have s1 := integral_split_time (a := a) (b := b) (hcI k) htT
    have s2 := integral_split_time (a := a) (b := b) (hLI k) htT
    have h1 : (∫ z in {z : SpaceTime (n + 1) | z.1 < t}ᶜ,
        -(m z * (v k).dt z + w z ⬝ (v k).grad z) ∂μ) ≤
        ∫ z in {z : SpaceTime (n + 1) | z.1 < t}ᶜ, (ℓ z + m z * S k z) ∂μ :=
      integral_mono_ae ((hcI k).neg.integrableOn) ((hLI k).integrableOn)
        (ae_restrict_of_ae (hbd k))
    rw [integral_neg] at h1
    simp only [hCk, hLk]
    linarith
  -- the limits
  have hq1 : 1 ≤ conjExp q := (one_lt_conjExp hq).le
  have hAk : ∀ s, s ≤ T → Tendsto (fun k => I0k k + Jk s k) atTop
      (𝓝 ((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
        ∫ z, j z * d.uLat z ∂(lateralMeasure a b s))) := fun s hs =>
    hI.add (lateral_tendsto hr1 hab hT hjm hjC hpos.C_pos.le hd.bv hv1 hvr hs)
  have hmα : Integrable (fun z => m z * d.α z) μ := integrable_mul_of_Lq hq hmq hd.alpha_mem
  have hLk : ∀ s, s ≤ T → Tendsto (fun k => Lk s k) atTop
      (𝓝 (∫ z, (ℓ z + m z * d.α z) ∂(cylMeasure a b s))) := by
    intro s hs
    have hmono' : cylMeasure a b s ≤ μ := cylMeasure_mono a b hs
    have h1 := tendsto_cyl_mul_source hq hmq hd.alpha_mem hSmem hS1 hs
    have e : ∀ k, Lk s k = (∫ z, ℓ z ∂(cylMeasure a b s)) +
        ∫ z, m z * S k z ∂(cylMeasure a b s) := fun k =>
      integral_add (hℓI.mono_measure hmono') ((hmS k).mono_measure hmono')
    have e2 : (∫ z, (ℓ z + m z * d.α z) ∂(cylMeasure a b s)) =
        (∫ z, ℓ z ∂(cylMeasure a b s)) + ∫ z, m z * d.α z ∂(cylMeasure a b s) :=
      integral_add (hℓI.mono_measure hmono') (hmα.mono_measure hmono')
    rw [e2]
    exact (tendsto_const_nhds.add h1).congr fun k => (e k).symm
  have hAt := hAk t htT
  have hAT := hAk T le_rfl
  have hLt := hLk t htT
  have hLT := hLk T le_rfl
  have hEeq : (∫ z, (ℓ z + m z * d.α z) ∂μ) = (∫ z, ℓ z ∂μ) + ∫ z, m z * d.α z ∂μ :=
    integral_add hℓI hmα
  -- first inequality
  have hle : (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
        ∫ z, j z * d.uLat z ∂(lateralMeasure a b t) ≤
      (∫ x, m (t, x) * d.v (t, x) ∂(boxMeasure a b)) +
        ∫ z, (ℓ z + m z * d.α z) ∂(cylMeasure a b t) :=
    le_of_tendsto_of_tendsto' hAt (hslt.add hLt) fun k => by
      have := hgf k; have := ha k; simp only [hCk] at *; linarith
  -- second inequality
  have hge : (∫ x, m (t, x) * d.v (t, x) ∂(boxMeasure a b)) -
        terminalPairing a b T m0 j uT w +
      ((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
        ∫ z, j z * d.uLat z ∂(lateralMeasure a b T)) -
      (∫ z, (ℓ z + m z * d.α z) ∂μ) +
        (∫ z, (ℓ z + m z * d.α z) ∂(cylMeasure a b t)) ≤
      (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
        ∫ z, j z * d.uLat z ∂(lateralMeasure a b t) :=
    le_of_tendsto_of_tendsto' ((((hslt.sub tendsto_const_nhds).add hAT).sub hLT).add hLt) hAt
      fun k => by
        have h1 := hgf k; have h2 := hgfT k; have h3 := hb k
        simp only [hCk, hJk, hI0k, hPk] at *
        linarith
  refine le_antisymm hle ?_
  linarith [hE, hEeq, hge]

end Core

end GomesRicciardiChallenge
end
