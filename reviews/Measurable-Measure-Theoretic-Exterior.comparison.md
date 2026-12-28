# Fidelity comparison — Measurable-Measure-Theoretic-Exterior

Auditor: codex (OpenAI). Date: 2026-11-28.

## Source premises recorded before Lean inspection

EvansGariepy2015.pdf, printed p. 250, §5.11 (not §5.8), Definition 5.13 and Lemma 5.9(i): E⊆R^n is Lebesgue measurable. Its exterior O consists of x for which Lebesgue measure of B(x,r)∩E divided by r^n tends to zero as r decreases to zero. O is Borel measurable; similarly I and the measure-theoretic boundary. The source assumes measurable E, positive finite dimension convention, and uses outer measure elsewhere for arbitrary subsets. Any extension beyond measurable E needs an independent argument.

Verdict: PASS

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| n : ℕ | ruled | plan.md section 14: concrete Euclidean measure theory; zero-dimensional case checked below |
| s : Set (EuclideanSpace ℝ (Fin n)) | ruled | plan.md section 14: arbitrary-set outer-measure generalization; proof below |
| measureTheoreticExterior: x : ℝⁿ | source | Points classified by density zero |
| measureTheoreticExterior: r : ℝ tending to 0 from above | source | Positive shrinking radii |
| volume and canonical Borel measurable structure | standing | Lebesgue outer measure and Borel measurability on Euclidean space |

## Comparison and adversarial checks

The actual statement at `lean/AnalysisBase/BoundedVariation/MeasureTheoreticBoundary.lean:236` agrees with the note. No challenge was supplied. The local source confirms Lemma 5.9(i) and Definition 5.13 on printed p. 250; the note’s §5.8 is a locator typo: that page is §5.11. The note explicitly discloses both generalizations, to arbitrary subsets and to n=0. These do not change the ambient concrete Euclidean setting.

I expanded `measureTheoreticExterior` in `lean/AnalysisBase/Spec/BoundedVariation/MeasureTheoreticBoundary.lean`: it is exactly {x : volume(closedBall x r ∩ s)/volume(closedBall x r)→0 as r→0+}. There are no hidden fields or hypotheses. The source uses open balls and denominator r^n. Their boundaries have zero Lebesgue measure for every r>0, and ball volume is a fixed positive finite dimensional constant times r^n. Thus both normalizations and open/closed balls give the same zero-density set. At n=0 every positive-radius ball is the singleton with volume one, so the exterior is exactly the complement of s and is Borel.

Independent proof of arbitrary-set generalization, as required by plan.md section 14: choose a Borel measurable envelope C of s with μ(C∩B)=μ*(s∩B) for every Borel B, available for sigma-finite Lebesgue measure by taking envelopes on a countable bounded partition. For each fixed r>0, x↦μ(C∩closedBall(x,r)) is Borel by parameter integration of the Borel indicator. Divide by the positive constant ball volume. The set on which this ratio at radii 2^(-j) tends to zero is Borel, expressed with countable intersections/unions of measurable sublevel sets. Monotonicity of the numerator and the ratio of neighboring ball volumes (2^n) imply equivalence between convergence on these radii and the full r→0+ limit. This proves the theorem for every s. The measurable envelope is proof machinery only, not a definition of the exterior. The current implementation follows precisely this strategy.

Definition sub-verdicts: body PASS; carrier/type PASS (a set of Euclidean points); representative independence PASS (outer measures of intersections are invariant under null symmetric difference); characterization PASS (actual zero outer density, agreeing with the source on its measurable sets); arbitrary-choice independence PASS (the body contains no choice). Although values at r≤0 may involve degenerate denominators, the positive-side filter never uses them. For all relevant radii the denominator is strictly positive and finite, and the numerator is at most it. There is no junk quotient or Bochner integral. s=∅ gives the whole space and s=univ gives the empty exterior. No constants or witnesses occur in the conclusion. Borel `MeasurableSet` here is not merely measurability in a completed sigma algebra. No weak target or listed support/duality/compactness trap arises.

The note’s explanation for no challenge is stale: the exterior definition is now in Spec/. This and the section-number typo are nonblocking metadata issues.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 986 notes and 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a fixed-Prop warning. No warning for this statement was printed. No argument-free project Prop occurs in its statement closure. This was a fidelity inspection, not a rebuild or a new proof-check certification. No other system’s comparison was read.
