# Report for `CARATHEODORY-FUNCTIONS`

## Summary of Work

1. **Source Verification:**
   - Inspected Ekeland and Temam, *Convex Analysis and Variational Problems* (`Ekeland`), Chapter
     VIII, §1.3–1.4, printed pp. 234–237 (PDF pp. 249–252):
     - Proposition 1.1 (p. 234): joint measurability of Carathéodory integrands.
     - Scorza–Dragoni Theorem (p. 235): Lusin-type continuity on $K \times \mathbb{R}^m$ for
       Carathéodory integrands on finite-measure sets $\Omega \subseteq \mathbb{R}^n$, proved by
       viewing $x \mapsto f(x, \cdot)$ as a measurable map into $C(\mathbb{R}^m, \mathbb{R})$ with
       the compact-open topology.
     - Theorem 1.2 (p. 236): measurability of the marginal infimum over a nonempty compact set and
       existence of a measurable argmin selection.
   - Inspected Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.
     (`evansgariepy2015`), §1.2, Theorem 1.14 (Lusin's theorem), printed pp. 21–22 (PDF pp. 37–38).

2. **Proposal Document (`docs/proposals/CARATHEODORY-FUNCTIONS.md`):**
   - Wrote proposals for `Caratheodory-Jointly-Measurable`
     (`AnalysisBase.Lp.caratheodory_jointly_measurable`), `Scorza-Dragoni`
     (`AnalysisBase.Lp.scorza_dragoni`), and `Caratheodory-Infimum-Measurable`
     (`AnalysisBase.Lp.caratheodory_infimum_measurable`), citing `Ekeland` and `evansgariepy2015`,
     with exact Lean signatures matching the implementation character for character.
   - No new public definitions in `Spec/` were required.

3. **Proofs (`lean/AnalysisBase/Lp/CaratheodoryFunctions.lean`, 382 lines):**
   - `caratheodory_jointly_measurable`: proved directly from Mathlib's
     `measurable_uncurry_of_continuous_of_measurable` composed with `measurable_swap`.
   - `scorza_dragoni`: first proved a private Lusin theorem
     (`exists_isCompact_continuousOn_of_measurable`) for measurable maps from a finite-measure
     subset $\Omega \subseteq \mathbb{R}^n$ into any second-countable topological space $\beta$
     with open-measurable Borel sets, using `TopologicalSpace.isBasis_countableBasis`,
     `IsTopologicalBasis.continuousOn_iff`, and inner regularity of Lebesgue measure
     (`MeasurableSet.exists_isCompact_isClosed_sdiff_lt`). Applying this private Lusin theorem to
     $\Phi : \mathbb{R}^n \to C(\mathbb{R}^m, \mathbb{R})$, $\Phi(x) = f(x, \cdot)$ (measurable by
     `ContinuousMap.measurable_iff_eval`, with second-countable codomain by
     `ContinuousMap.instSecondCountableTopology`), and composing with `continuous_eval` yields
     `ContinuousOn f (K ×ˢ univ)`.
   - `caratheodory_infimum_measurable`: proved measurability of $x \mapsto \inf_{y \in A} f(x, y)$
     for any subset $A \subseteq \mathbb{R}^m$ (`measurable_ciInf_caratheodory`) via a countable
     dense subset (`TopologicalSpace.exists_countable_dense`, `Dense.ciInf'`, `Measurable.iInf`).
     Constructed the measurable argmin selection $u : X \to \mathbb{R}^m$ on a nonempty compact
     set $C \subseteq \mathbb{R}^m$ by recursively narrowing dyadic closed balls around a dense
     sequence `TopologicalSpace.denseSeq C` via `measurable_find`, obtaining a geometrically
     Cauchy sequence of measurable approximations (`cauchySeq_of_le_geometric`) whose pointwise
     limit (`measurable_of_tendsto_metrizable`) lies in $C$ and attains the infimum.

## Verification

- `lake build AnalysisBase.Lp.CaratheodoryFunctions check_axioms` succeeded with zero warnings.
- `lake exe check_axioms AnalysisBase.Lp.CaratheodoryFunctions` confirmed only standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- `python3 tools/mfg.py check` passed all gates.

## Uncertainties and Surprises

- Mathlib already provides both `ContinuousMap.instSecondCountableTopology` and
  `ContinuousMap.measurable_iff_eval` for $C(\mathbb{R}^m, \mathbb{R})$ with the compact-open
  topology (`Mathlib/MeasureTheory/Constructions/BorelSpace/ContinuousMap.lean`), allowing
  Ekeland–Temam's functional-space proof of Scorza–Dragoni (p. 235) to be formalized directly in
  a few lines on top of a second-countable Lusin theorem.
