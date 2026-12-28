/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.ExistenceMFGMain

/-!
# `teo:ex_mfg`: assembling the weak solution (packet P12, 2040–2178)

Record: `docs/proposals/GR-EXISTENCE-MFG.md`.

`exists_weak_solution_of_minimizer`: from the minimizer `(m,w)` of `𝓜` and the minimizer `d`
of `𝒦` (clipped at `f(·,0)`, which changes neither the value nor the minimality), the energy
package (`energy_package`), the coupling (`coupling_eq_of_ge`), the flux identity
(`flux_identity_ae`) and the Hamilton–Jacobi contact (`hj_contact`) give every field of
`IsWeakSolution`; the hypothesis `hTd` is that the given minimizer attains `u_T` (supplied by the
barrier argument of `TerminalBarrierMin.lean`, `exists_relaxed_minimizer_terminal_eq`), and
`hBH : BoundaryHolder` is supplied by `boundaryHolder`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026
open scoped ContDiff

namespace GomesRicciardiChallenge

section Assemble

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **Existence of a weak solution** (`teo:ex_mfg`) from a minimizer `d₀` of `𝒦` whose terminal
trace is `u_T` (`hTd`), and `BoundaryHolder` (`hBH`, proved by `boundaryHolder`). -/
theorem exists_weak_solution_of_minimizer
    (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
    (hHe : HypothesisEven a b H) (hHold : HypothesisHolder a b H q r)
    (hBH : BoundaryHolder a b T H uT q r) {d₀ : RelaxedData N}
    (hd₀ : d₀.IsAdmissible a b T H uT q r)
    (hmin₀ : relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d₀ : ℝ) : EReal))
    (hTd : ∀ᵐ x ∂(boxMeasure a b), d₀.uEnd x = uT x) :
    ∃ (u m : SpaceTime N → ℝ) (g : SpaceTime N → Point N) (τ : SignedMeasure (SpaceTime N))
      (u0 uEnd : Point N → ℝ) (uLat : SpaceTime N → ℝ),
      IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat := by
  classical
  set μ := cylMeasure a b T with hμ
  have hT := hp.time_pos
  have hq := hp.q_gt
  have hab := hp.box_nondeg
  have hcyl : ∀ᵐ z ∂μ, z ∈ cylinder a b T := ae_restrict_mem (measurableSet_cylinder a b T)
  -- the data `uT` is integrable
  have huT : Integrable uT (boxMeasure a b) := by
    have h1 : IntegrableOn uT (boxClosed a b) volume :=
      (hp.uT_c1.continuousOn).integrableOn_compact (isCompact_boxClosed a b)
    exact h1.mono_set (boxOpen_subset a b)
  -- the minimizer `(m,w)` of the density-flux problem, measurable representatives
  obtain ⟨m₀, w₀, hadm₀, hfin₀, -, -, -, hval₀, -⟩ :=
    thm_duality_of_boundaryHolder hp hpos hHe hHold hBH
  have hmm₀ := hadm₀.integrable_m.aestronglyMeasurable
  have hwm₀ : AEMeasurable w₀ μ :=
    aemeasurable_pi_iff.mpr fun i => (hadm₀.integrable_w i).aemeasurable
  set m := hmm₀.mk m₀ with hmdef
  set w := hwm₀.mk w₀ with hwdef
  have hmmeas : Measurable m := hmm₀.stronglyMeasurable_mk.measurable
  have hwmeas : Measurable w := hwm₀.measurable_mk
  have hadm : IsAdmissible a b T m0 j m w :=
    isAdmissible_congr hadm₀ hmm₀.ae_eq_mk hwm₀.ae_eq_mk
  have hcongr := actionM_congr (f := f) (H := H) (m0 := m0) (j := j) (uT := uT)
    hmm₀.ae_eq_mk hwm₀.ae_eq_mk
  have hfin : actionM a b T f H m0 j uT m w < ⊤ := hcongr ▸ hfin₀
  have hval : relaxedValue a b T f H m0 j uT q r = -(actionM a b T f H m0 j uT m w) := by
    rw [← hcongr]; exact hval₀
  -- the minimizer `d` of `𝒦`, clipped at `f(·,0)`
  have hH₀ : Integrable (fun z => H z.2 (d₀.g z)) μ := H_integrable hp hd₀.grad_mem
  obtain ⟨-, hA₀⟩ := ae_form_of_hj hT hq hd₀ hH₀
  set d : RelaxedData N := d₀.withAlpha (fun z => max (d₀.α z) (f z.1 z.2 0)) with hd'
  have hdd : d.IsAdmissible a b T H uT q r :=
    withAlpha_admissible hT hq hd₀ hH₀ (memLp_max_f0 hp hd₀.alpha_mem)
      (hA₀.mono fun z h => h.trans (le_max_left _ _)) huT
  have hKd : relaxedK a b T f m0 j d = relaxedK a b T f m0 j d₀ := by
    have : (∫ z, Fstar f z.1 z.2 (d.α z) ∂μ) = ∫ z, Fstar f z.1 z.2 (d₀.α z) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hcyl] with z hz
      exact Fstar_max_eq hp (Ioo_subset_Icc_self hz.1) hz.2 _
    simp only [relaxedK, hd', RelaxedData.withAlpha] at this ⊢
    rw [this]
  have hmin : relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d : ℝ) : EReal) := by
    rw [hKd]; exact hmin₀
  have hge : ∀ᵐ z ∂μ, f z.1 z.2 0 ≤ d.α z := Eventually.of_forall fun z => le_max_right _ _
  -- the energy package, the coupling, the flux, the contact
  have hD := dualInequalityHolds_of_boundaryHolder hp hpos hHe hHold hBH
  obtain ⟨hmq, ℓ, hℓI, hℓ, hdefI, hdef0, hE⟩ :=
    energy_package hp hD hdd hmmeas hwmeas hadm hfin hval hmin
  have hcoup : ∀ᵐ z ∂μ, d.α z = f z.1 z.2 (m z) :=
    coupling_eq_of_ge hp hadm.nonneg_m hdefI hdef0 hge
  have hflux := flux_identity_ae hp hpos hHe hHold hBH hD hdd hmmeas hwmeas hadm hfin hval hmin
  have hcont := hj_contact hp hdd hmin hge huT (hcoup.mono fun z h _ => h)
  -- consequences
  have hαI : Integrable d.α μ := hdd.integrable_alpha hq
  have hmα : Integrable (fun z => m z * d.α z) μ := integrable_mul_of_Lq hq hmq hdd.alpha_mem
  have hmI := hadm.integrable_m
  have hℓeq : ∀ᵐ z ∂μ, ℓ z = m z * Hstar H z.2 (Hp z.2 (d.g z)) := by
    filter_upwards [hℓ, hflux, hadm.nonneg_m] with z h1 h2 h3
    rcases eq_or_lt_of_le h3 with h0 | hpos'
    · rw [← h0] at h1 h2 ⊢
      have hw0 : w z = 0 := by simpa using h2
      rw [hw0] at h1
      rw [lag_eq_zero_vac (x := z.2) h1.symm]
      simp
    · exact lag_eq_of_flux hpos' h1.symm h2
  -- the gradient bound `(1+m)|∇u|^r ∈ L¹`
  obtain ⟨cg, K₀, hcg, hK₀', hHg⟩ := Hstar_Hp_ge hp
  have hVI := integrable_vnorm_rpow (a := a) (b := b) (T := T) hdd.grad_mem hp.r_gt
  have hmVm : AEStronglyMeasurable (fun z => m z * vnorm (d.g z) ^ r) μ := by
    have hgm : MemLp d.g (ENNReal.ofReal r) μ := memLp_pi_iff.mpr hdd.grad_mem
    exact hmmeas.aestronglyMeasurable.mul
      ((continuous_vnorm'.measurable.comp_aemeasurable
        hgm.aestronglyMeasurable.aemeasurable).pow_const r).aestronglyMeasurable
  have hmV : Integrable (fun z => m z * vnorm (d.g z) ^ r) μ := by
    have hb : Integrable (fun z => cg⁻¹ * (ℓ z + K₀ * m z)) μ :=
      (hℓI.add (hmI.const_mul K₀)).const_mul _
    refine hb.mono' hmVm ?_
    filter_upwards [hℓeq, hadm.nonneg_m, hcyl] with z h1 h2 hz
    have h3 := hHg z.2 hz.2 (d.g z)
    have h4 := mul_le_mul_of_nonneg_left h3 h2
    rw [Real.norm_of_nonneg (mul_nonneg h2 (Real.rpow_nonneg (vnorm_nonneg _) _)), h1]
    have h5 : cg * (m z * vnorm (d.g z) ^ r) ≤
        m z * Hstar H z.2 (Hp z.2 (d.g z)) + K₀ * m z := by nlinarith
    calc m z * vnorm (d.g z) ^ r = cg⁻¹ * (cg * (m z * vnorm (d.g z) ^ r)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hcg.ne', one_mul]
      _ ≤ cg⁻¹ * (m z * Hstar H z.2 (Hp z.2 (d.g z)) + K₀ * m z) :=
          mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hcg.le)
  have hweighted : Integrable (fun z => (1 + m z) * vnorm (d.g z) ^ r) μ := by
    refine (hVI.add hmV).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply]; ring
  -- the energy
  have henergy_int : Integrable
      (fun z => m z * (Hstar H z.2 (Hp z.2 (d.g z)) + f z.1 z.2 (m z))) μ := by
    refine (hℓI.add hmα).congr ?_
    filter_upwards [hℓeq, hcoup] with z h1 h2
    simp only [Pi.add_apply]; rw [h1, h2]; ring
  have hcg' : ∀ᵐ z ∂μ, (-(m z) • Hp z.2 (d.g z)) = w z := by
    filter_upwards [hflux] with z hz; rw [hz, neg_smul]
  -- the transport equation
  have htransport : ∀ ξ : TestLip N a b T,
      Integrable (fun z => m z * ξ.timeDeriv z) μ ∧
      Integrable (fun z => (-(m z) • Hp z.2 (d.g z)) ⬝ ξ.spaceGrad z) μ ∧
      ((∫ z, (m z * ξ.timeDeriv z + (-(m z) • Hp z.2 (d.g z)) ⬝ ξ.spaceGrad z) ∂μ)
        + (∫ x, ξ.toFun (0, x) * m0 x ∂(boxMeasure a b))
        + ∫ z, j z * ξ.toFun z ∂(lateralMeasure a b T) = 0) := by
    intro ξ
    obtain ⟨K, hK⟩ := ξ.deriv_bound
    have hKt : ∀ᵐ z ∂μ, ‖ξ.timeDeriv z‖ ≤ K := by
      filter_upwards [hcyl] with z hz
      simpa [Real.norm_eq_abs] using (hK z hz).1
    have hmt : AEStronglyMeasurable ξ.timeDeriv μ :=
      ((measurable_fderiv ℝ ξ.toFun).apply_continuousLinearMap (1, 0)).aestronglyMeasurable
    have hI1 : Integrable (fun z => m z * ξ.timeDeriv z) μ := hmI.mul_bdd hmt hKt
    have hI2 : Integrable (fun z => w z ⬝ ξ.spaceGrad z) μ := by
      unfold dotProduct
      refine integrable_finsetSum _ fun i _ => ?_
      refine (hadm.integrable_w i).mul_bdd (c := K) ?_ ?_
      · exact ((measurable_fderiv ℝ ξ.toFun).apply_continuousLinearMap
          (0, Pi.single i 1)).aestronglyMeasurable
      · filter_upwards [hcyl] with z hz
        simpa [Real.norm_eq_abs, TestLip.spaceGrad] using (hK z hz).2 i
    have hI2' : Integrable (fun z => (-(m z) • Hp z.2 (d.g z)) ⬝ ξ.spaceGrad z) μ :=
      hI2.congr (hcg'.mono fun z hz => by
        change w z ⬝ ξ.spaceGrad z = (-(m z) • Hp z.2 (d.g z)) ⬝ ξ.spaceGrad z
        rw [hz])
    refine ⟨hI1, hI2', ?_⟩
    have e := hadm.equation ξ
    have : (∫ z, (m z * ξ.timeDeriv z + (-(m z) • Hp z.2 (d.g z)) ⬝ ξ.spaceGrad z) ∂μ) =
        ∫ z, (m z * ξ.timeDeriv z + w z ⬝ ξ.spaceGrad z) ∂μ :=
      integral_congr_ae (by filter_upwards [hcg'] with z hz; rw [hz])
    rw [this]; exact e
  -- the Hamilton-Jacobi inequality
  have hhj : ∀ φ : TestTimeC1 N, (∀ z, 0 ≤ φ.toFun z) →
      Integrable (fun z => H z.2 (d.g z) * φ.toFun z) μ ∧
      Integrable (fun z => f z.1 z.2 (m z) * φ.toFun z) μ ∧
      (∫ z, (d.v z * φ.dt z + H z.2 (d.g z) * φ.toFun z) ∂μ) ≤
        (∫ z, f z.1 z.2 (m z) * φ.toFun z ∂μ) + ∫ x, uT x * φ.toFun (T, x) ∂(boxMeasure a b) := by
    intro φ hφ0
    obtain ⟨h1, h2⟩ := hdd.hj φ hφ0
    have hαφ : Integrable (fun z => d.α z * φ.toFun z) μ := integrable_mul_toFun hαI φ
    have e : (fun z => f z.1 z.2 (m z) * φ.toFun z) =ᵐ[μ] fun z => d.α z * φ.toFun z := by
      filter_upwards [hcoup] with z hz; rw [hz]
    refine ⟨h1, hαφ.congr e.symm, ?_⟩
    rw [integral_congr_ae e]; exact h2
  -- the energy equality
  have henergy : (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
        ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) =
      terminalPairing a b T m0 j uT (fun z => -(m z) • Hp z.2 (d.g z)) +
        ∫ z, m z * (Hstar H z.2 (Hp z.2 (d.g z)) + f z.1 z.2 (m z)) ∂μ := by
    have e1 : terminalPairing a b T m0 j uT w =
        terminalPairing a b T m0 j uT (fun z => -(m z) • Hp z.2 (d.g z)) :=
      terminalPairing_congr (hcg'.mono fun z hz => hz.symm)
    have e2 : (∫ z, m z * (Hstar H z.2 (Hp z.2 (d.g z)) + f z.1 z.2 (m z)) ∂μ) =
        ∫ z, (ℓ z + m z * d.α z) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hℓeq, hcoup] with z h1 h2
      rw [h1, h2]; ring
    rw [e2, integral_add hℓI hmα, ← e1]
    linarith
  exact ⟨d.v, m, d.g, d.τ, d.u0, d.uEnd, d.uLat,
    { value_bv := hdd.bv
      density_lq := hmq
      density_nonneg := hadm.nonneg_m
      weighted_gradient := hweighted
      hj_sub := hhj
      terminal_trace := hTd
      hj_eq := hcont
      transport := htransport
      energy_integrable := henergy_int
      energy_eq := henergy }⟩

end Assemble

end GomesRicciardiChallenge
end
