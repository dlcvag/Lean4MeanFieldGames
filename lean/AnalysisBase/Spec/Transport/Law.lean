/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Laws of square-integrable random variables in the Wasserstein space: definitions

The definitions used to state the stability of laws in `𝒫₂`, kept here so that statements and
challenges can use them. Throughout, `E` and `F` are normed spaces with their Borel
`σ`-algebras, and `TauCeti.WassersteinSpace 2 E` is `𝒫₂(E)`, the probability measures on `E`
with finite second moment.

* `lawOfFun P X hX`: the law `ℒ(X) = P ∘ X⁻¹` of an `L²(P)` random variable `X`, as a point of
  `𝒫₂(E)`.
* `lawOfLp P θ`: the law of an element `θ ∈ L²(P; E)`.
* `pairLaw P X Y hX hY`: the joint law `ℒ(X, Y)` in `𝒫₂(E × F)`, where the product carries the
  Euclidean (`L²`) norm `‖(x, y)‖² = ‖x‖² + ‖y‖²`, that is `WithLp 2 (E × F)`.
* `marginalFst`, `marginalSnd`: the two marginal maps `𝒫₂(E × F) → 𝒫₂(E)`, `𝒫₂(F)`, which
  push a law forward by a coordinate projection.
* `safeLaw P X` and `safePairLaw P X Y`: total versions of the above, equal to the Dirac mass at
  `0` where an argument is not in `L²(P)`.
-/

open MeasureTheory TauCeti
open scoped ENNReal NNReal

namespace AnalysisBase.Transport

noncomputable section

section Laws

variable {Ω E F : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] in
/-- Pairing two `L²(P)` random variables gives an `L²(P)` map into `WithLp 2 (E × F)`. -/
theorem memLp_toLp_pair {P : Measure Ω} {X : Ω → E} {Y : Ω → F}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 (X ω, Y ω)) 2 P := by
  have haesm : AEStronglyMeasurable (fun ω ↦ WithLp.toLp 2 (X ω, Y ω)) P :=
    (WithLp.prod_continuous_toLp 2 E F).comp_aestronglyMeasurable
      (hX.aestronglyMeasurable.prodMk hY.aestronglyMeasurable)
  have hsq : Integrable (fun ω ↦ ‖WithLp.toLp 2 (X ω, Y ω)‖ ^ 2) P := by
    have heq : (fun ω ↦ ‖WithLp.toLp 2 (X ω, Y ω)‖ ^ 2) =
        fun ω ↦ ‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2 := by
      ext ω
      rw [WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [heq]
    exact hX.norm.integrable_sq.add hY.norm.integrable_sq
  have hnorm_lp : MemLp (fun ω ↦ ‖WithLp.toLp 2 (X ω, Y ω)‖) 2 P :=
    (memLp_two_iff_integrable_sq haesm.norm).mpr (by
      simpa only [Real.norm_eq_abs, sq_abs] using hsq)
  exact hnorm_lp.of_le haesm (.of_forall fun ω ↦ by simp)

/-- The law `ℒ(X)` of an `L²(P)` random variable, as a point of `𝒫₂(E)`: its underlying
probability measure is the pushforward `P.map X` (`lawOfFun_toMeasure`). -/
def lawOfFun (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : MemLp X 2 P) :
    WassersteinSpace 2 E :=
  Classical.choose
    (exists_coe_eq_map_of_memLp (p := 2) (ν := (⟨P, inferInstance⟩ : ProbabilityMeasure Ω)) hX)

/-- The law `ℒ(θ)` of an element `θ ∈ L²(P; E)`, that of any representative of `θ`. -/
def lawOfLp (P : Measure Ω) [IsProbabilityMeasure P] (θ : Lp E 2 P) : WassersteinSpace 2 E :=
  lawOfFun P θ (Lp.memLp θ)

/-- The joint law `ℒ(X, Y)` of two `L²(P)` random variables, in `𝒫₂(E × F)` where the product
carries the Euclidean norm `‖(x, y)‖² = ‖x‖² + ‖y‖²`. -/
def pairLaw (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (Y : Ω → F)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) : WassersteinSpace 2 (WithLp 2 (E × F)) :=
  lawOfFun P (fun ω ↦ WithLp.toLp 2 (X ω, Y ω)) (memLp_toLp_pair hX hY)

/-- The Dirac mass at `0` as a point of `𝒫₂(E)`, the value of the total laws off `L²`. -/
def diracZeroLaw (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] :
    WassersteinSpace 2 E :=
  WassersteinSpace.mk (diracProba (0 : E)) (hasFiniteMoment_dirac 2 (0 : E))

open Classical in
/-- The total law of `X`: `ℒ(X)` if `X ∈ L²(P)`, and the Dirac mass at `0` otherwise. -/
def safeLaw (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) : WassersteinSpace 2 E :=
  if h : MemLp X 2 P then lawOfFun P X h else diracZeroLaw E

open Classical in
/-- The total joint law of `(X, Y)`: `ℒ(X, Y)` if both are in `L²(P)`, and the Dirac mass at `0`
otherwise. -/
def safePairLaw (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (Y : Ω → F) :
    WassersteinSpace 2 (WithLp 2 (E × F)) :=
  if h : MemLp X 2 P ∧ MemLp Y 2 P then pairLaw P X Y h.1 h.2 else diracZeroLaw _

end Laws

section Marginals

variable {E F : Type*}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  [CompleteSpace E] [CompleteSpace F]

instance fact_one_le_two : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F] in
/-- The first coordinate of `WithLp 2 (E × F)` is `1`-Lipschitz. -/
theorem lipschitzWith_ofLp_fst :
    LipschitzWith 1 (fun z : WithLp 2 (E × F) ↦ (WithLp.ofLp z).1) :=
  (LipschitzWith.prod_fst.comp (WithLp.prod_lipschitzWith_ofLp 2 E F)).weaken (by norm_num)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F] in
/-- The second coordinate of `WithLp 2 (E × F)` is `1`-Lipschitz. -/
theorem lipschitzWith_ofLp_snd :
    LipschitzWith 1 (fun z : WithLp 2 (E × F) ↦ (WithLp.ofLp z).2) :=
  (LipschitzWith.prod_snd.comp (WithLp.prod_lipschitzWith_ofLp 2 E F)).weaken (by norm_num)

/-- The first marginal `𝒫₂(E × F) → 𝒫₂(E)`: the pushforward by the first coordinate. -/
def marginalFst : WassersteinSpace 2 (WithLp 2 (E × F)) → WassersteinSpace 2 E :=
  WassersteinSpace.map (fun z : WithLp 2 (E × F) ↦ (WithLp.ofLp z).1)
    (fun _ ↦ measurable_edist_right)
    (measurable_fst.comp (WithLp.measurable_ofLp 2 (E × F))) lipschitzWith_ofLp_fst

/-- The second marginal `𝒫₂(E × F) → 𝒫₂(F)`: the pushforward by the second coordinate. -/
def marginalSnd : WassersteinSpace 2 (WithLp 2 (E × F)) → WassersteinSpace 2 F :=
  WassersteinSpace.map (fun z : WithLp 2 (E × F) ↦ (WithLp.ofLp z).2)
    (fun _ ↦ measurable_edist_right)
    (measurable_snd.comp (WithLp.measurable_ofLp 2 (E × F))) lipschitzWith_ofLp_snd

end Marginals

end

end AnalysisBase.Transport
