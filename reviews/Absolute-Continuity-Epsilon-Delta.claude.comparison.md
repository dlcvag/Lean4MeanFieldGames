# Absolute-Continuity-Epsilon-Delta: Claude fidelity audit

Verdict: PASS. Both declarations state Friedman's Theorem 2.12.2 faithfully: the measure version is equivalent to Friedman's signed-measure theorem through his Lemma 2.12.1, and the finite signed-measure version uses Friedman's own Definition 2.12.1 of absolute continuity. No hypothesis is excess, no junk value enters, and δ depends only on μ, ν and ε, as in the source.

Auditor: Claude (Anthropic seat). Declarations: `AnalysisBase.Lp.exists_delta_of_absolutelyContinuous` (the one assigned) and `AnalysisBase.Lp.exists_delta_totalVariation_of_absolutelyContinuous` (also listed by the note, checked too). Challenge: `Challenges.AnalysisBase.Lp.MeasureComplements`.

## Premises from the source

Source: Friedman, *Foundations of Modern Analysis*, `literature/books/foundations/Friedman1982.pdf` (scanned; read as images, printed pp. 67–68, PDF pages 37–38).

- Standing setting (Section 2.12, p. 67): a measure space (X, 𝒜, μ). Signed measures are Friedman's: countably additive, extended real valued, taking at most one of ±∞, so |μ| and |ν| may be infinite measures.
- Definition 2.12.1 (p. 67): ν ≪ μ means ν(E) = 0 for every measurable E with |μ|(E) = 0.
- Lemma 2.12.1 (p. 68): for signed μ, ν, ν ≪ μ ⇔ ν⁺ ≪ μ and ν⁻ ≪ μ ⇔ |ν| ≪ μ.
- Theorem 2.12.2 (p. 68): let μ, ν be signed measures with |ν|(E) < ∞ for every measurable E with |μ|(E) < ∞, and suppose ν ≪ μ. Then for every ε > 0 there is δ > 0 with |ν|(E) < ε for every measurable E with |μ|(E) < δ.
- Quantifiers: ∀ μ ν (hypotheses) ∀ ε > 0 ∃ δ > 0 ∀ E measurable. δ depends on μ, ν, ε only.

## Source against note

Part 1 states the theorem for (positive) measures. This loses nothing: given Friedman's signed μ, ν, apply part 1 to the measures |μ|, |ν|. Its finiteness hypothesis is Friedman's verbatim, and ν ≪ μ in Friedman's sense is |ν| ≪ |μ| by Lemma 2.12.1 and Definition 2.12.1, so part 1 yields exactly Friedman's conclusion. Conversely a measure is a signed measure with |μ| = μ. So part 1 is equivalent to Theorem 2.12.2. Part 2 is the specialization to finite signed measures, using Definition 2.12.1 directly (`μ.totalVariation E = 0 → ν E = 0`). There the finiteness hypothesis is automatic. The Fidelity section explains both points correctly. The counterexample it gives for dropping `hfin` (dν = x⁻¹dx on (0,1)) is correct: ν ≪ λ, but ν((0,δ)) = ∞ for every δ.

## Note against Lean

Lean (`lean/AnalysisBase/Lp/MeasureComplements.lean:503` and `:562`) and the challenge (`Challenges/AnalysisBase/Lp/MeasureComplements.lean:80`, `:90`) have identical signatures.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `α`, `[MeasurableSpace α]` | standing | Friedman's measurable space (X, 𝒜) |
| `μ ν : Measure α` (part 1) | source | Measures are signed measures in Friedman. Equivalence with the signed case is shown above |
| `hfin : ∀ E, MeasurableSet E → μ E < ∞ → ν E < ∞` | source | "|ν|(E) < ∞ for any measurable set E for which |μ|(E) < ∞" |
| `hac : ν ≪ μ` | source | Friedman's ν ≪ μ. Mathlib's version quantifies over all sets, which for measures is equivalent to the measurable-set version (every null set lies in a measurable null set) |
| `ε : ℝ`, `hε : 0 < ε` | source | "for any ε > 0" |
| `μ ν : SignedMeasure α` (part 2) | source | Finite signed measures are a case of Friedman's signed measures |
| `hac : ∀ E, MeasurableSet E → μ.totalVariation E = 0 → ν E = 0` (part 2) | source | Definition 2.12.1 verbatim |

Conclusion: `∃ δ : ℝ, 0 < δ ∧ ∀ E, MeasurableSet E → μ E < ofReal δ → ν E < ofReal ε`. Since δ, ε > 0, `ENNReal.ofReal` is no truncation. Part 2 has the same shape, with total variations. Quantifier order matches the source.

## Vacuity, junk values, readability

- Hypotheses are satisfiable: ν = μ = a finite measure, or ν = 0.
- No integrals, derivatives or divisions. `ENNReal.ofReal` is applied to positive reals only.
- The Statement reads as standard mathematics, and is true as written for possibly infinite measures.

## Constants and witnesses

δ depends on (μ, ν, ε), as in the source. Nothing is uniform beyond what Friedman claims.

## Mechanical warnings

There is no `Prop`-valued definition without arguments in the statement.
