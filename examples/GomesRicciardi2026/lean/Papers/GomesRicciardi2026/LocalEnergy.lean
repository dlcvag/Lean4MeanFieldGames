/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.LocalEnergySimonMain
import Papers.GomesRicciardi2026.ExistenceMFGFluxMain

/-!
# Lemma `lem81`: the localized energy identity for a minimizer (packet P15, paper 2192–2225)

Record: `docs/proposals/GR-UNIQUENESS.md`. No new definition.

`local_energy`: for a minimizer `d` of `𝒦`, with the minimizer `(m,w)` of `𝓜`, for almost every
`t ∈ (0,T)`
`∫ u0 m₀ + ∫_{(0,t)×∂Ω} j u_Lat = ∫_Ω u(t,x) m(t,x) dx + ∫_{Q_t} (ℓ + m α)`,
with `ℓ = m L(x,w/m)` (`gen_dual_eq`, 2192–2225). The ingredients are all built:
`strong_recovery` (the recovery sequence of the minimizer), `energy_package` (the energy equality at
`T` and `ℓ`), `slice_converge_simon` (the slices, by Simon's compactness theorem as in the
paper; `hp4` enters here), `local_energy_of_slice`.

The hypothesis `BoundaryHolder` (proved by `boundaryHolder`) is used through `strong_recovery`,
`energy_package` and `dualInequalityHolds_of_boundaryHolder`. `LateralHolder` is not used.
The `hp4` assumption is used only in `slice_converge_simon`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section LocalEnergy

variable {n : ℕ} {a b : Point (n + 1)} {T : ℝ} {H : Point (n + 1) → Point (n + 1) → ℝ}
  {Hp : Point (n + 1) → Point (n + 1) → Point (n + 1)} {f : ℝ → Point (n + 1) → ℝ → ℝ}
  {m0 : Point (n + 1) → ℝ} {j : SpaceTime (n + 1) → ℝ} {uT : Point (n + 1) → ℝ}
  {q r C Cd : ℝ}

/-- **Lemma `lem81`** (`gen_dual_eq`, 2192–2225): see the file header. -/
theorem local_energy (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) (hBH : BoundaryHolder a b T H uT q r)
    (hp4 : HypothesisUniqueness (n + 1) q r)
    {d : RelaxedData (n + 1)} (hd : d.IsAdmissible a b T H uT q r)
    {m : SpaceTime (n + 1) → ℝ} {w : SpaceTime (n + 1) → Point (n + 1)} (hmm : Measurable m)
    (hwm : Measurable w) (hadm : IsAdmissible a b T m0 j m w)
    (hfin : actionM a b T f H m0 j uT m w < ⊤)
    (hval : relaxedValue a b T f H m0 j uT q r = -(actionM a b T f H m0 j uT m w))
    (hmin : relaxedValue a b T f H m0 j uT q r = ((relaxedK a b T f m0 j d : ℝ) : EReal)) :
    ∃ ℓ : SpaceTime (n + 1) → ℝ, Integrable ℓ (cylMeasure a b T) ∧
      (fun z => perspective (LagE H z.2) (m z, toE (w z))) =ᵐ[cylMeasure a b T]
        (fun z => ((ℓ z : ℝ) : EReal)) ∧
      ((∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
          ∫ z, j z * d.uLat z ∂(lateralMeasure a b T) =
        terminalPairing a b T m0 j uT w + (∫ z, m z * d.α z ∂(cylMeasure a b T))
          + ∫ z, ℓ z ∂(cylMeasure a b T)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        Integrable (fun x => m (t, x) * d.v (t, x)) (boxMeasure a b)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        (∫ x, d.u0 x * m0 x ∂(boxMeasure a b)) +
            ∫ z, j z * d.uLat z ∂(lateralMeasure a b t) =
          (∫ x, m (t, x) * d.v (t, x) ∂(boxMeasure a b)) +
            ∫ z, (ℓ z + m z * d.α z) ∂(cylMeasure a b t) := by
  classical
  have hD := dualInequalityHolds_of_boundaryHolder hp hpos hHe hHold hBH
  obtain ⟨hmq, ℓ, hℓI, hℓ, -, -, hE⟩ := energy_package hp hD hd hmm hwm hadm hfin hval hmin
  obtain ⟨v, S, hvT, hHJ, hSmem, hS1, hv1, hvr, -, hI, -⟩ :=
    strong_recovery hp hpos hHe hHold hBH hd hmin
  obtain ⟨ψ, hψ, hsl⟩ := slice_converge_simon hp hpos hp4 hd hvT hHJ hSmem hS1 hv1 hvr hI hmq
  have hlim := hψ.tendsto_atTop
  refine ⟨ℓ, hℓI, hℓ, hE, ?_, ?_⟩
  · filter_upwards [hsl] with t ht
    exact ht.1
  · exact local_energy_of_slice hp hpos hd hmm hwm hadm hmq hℓI hℓ hE
      (v := fun k => v (ψ k)) (S := fun k => S (ψ k)) (fun k => hvT (ψ k)) (fun k => hHJ (ψ k))
      (fun k => hSmem (ψ k)) (hS1.comp hlim) (hv1.comp hlim) (fun i => (hvr i).comp hlim)
      (hI.comp hlim) (hsl.mono fun t ht => ht.2)

end LocalEnergy

end GomesRicciardiChallenge
end
