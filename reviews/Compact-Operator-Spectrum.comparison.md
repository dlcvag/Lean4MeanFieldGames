# Fidelity comparison: Compact-Operator-Spectrum

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Theorem 6.8, printed p. 164 (PDF p. 179; printed 164 visible on the page, so printed = PDF − 15), with the definitions on printed pp. 162–163 (PDF 177–178). Setting: E is a real Banach space (Chapter 6); T is in K(E), the compact operators: bounded linear maps sending the unit ball to a relatively compact set; dim E = ∞. Definitions from p. 162: the resolvent set is ρ(T) = {λ in R : T − λI is bijective E → E}; the spectrum σ(T) is its complement in R; EV(T) is the set of real eigenvalues (those λ with N(T − λI) ≠ {0}). Conclusions: (a) 0 ∈ σ(T); (b) σ(T)∖{0} = EV(T)∖{0}; (c) one of: σ(T) = {0}, or σ(T)∖{0} is finite, or σ(T)∖{0} is a sequence converging to 0 (the proof orders its infinitely many distinct points as a sequence tending to 0, so the sequence is an enumeration without repetition). Everything is over R.

## Binder and hypothesis table

Declaration: `AnalysisBase.FunctionalAnalysis.compact_operator_spectrum` (challenge `Challenges.AnalysisBase.FunctionalAnalysis.CompactOperators`; compared with the note's signature: identical).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | typing | Carrier. |
| `[NormedAddCommGroup E]` | standing | Banach space E. |
| `[NormedSpace ℝ E]` | standing | Real scalars, as in the book. |
| `[CompleteSpace E]` | source | Banach; also what makes Mathlib's `spectrum ℝ T` (non-unit in the algebra `E →L[ℝ] E`) equal to Brezis's "not bijective" (bounded inverse theorem). |
| `hE : ¬ FiniteDimensional ℝ E` | source | dim E = ∞. |
| `T : E →L[ℝ] E` | source | T in L(E); bounded, as the source. |
| `hT : IsCompactOperator T` | source | T in K(E). |
| conclusion `0 ∈ spectrum ℝ T` | source | (a). |
| conclusion `spectrum ℝ T \ {0} = {μ ∣ HasEigenvalue T μ} \ {0}` | source | (b). |
| conclusion `(spectrum ℝ T \ {0}).Finite ∨ ∃ u : ℕ → ℝ, Injective u ∧ range u = spectrum ℝ T \ {0} ∧ Tendsto u atTop (𝓝 0)` | source | (c): the first two source cases (σ = {0}, σ∖{0} finite) are both "σ∖{0} finite"; the third is an injective sequence enumerating σ∖{0} and tending to 0. |

## Constants and witnesses

The only witness is the sequence u in the third alternative; it depends on T. The source gives an ordering of the points of σ(T)∖{0} as a sequence converging to 0, which is the same.

## Traps

- Spectrum over the wrong field: the Lean uses `spectrum ℝ T` with T in `E →L[ℝ] E`, matching Brezis's real spectrum {λ in R}. The complex spectrum of the complexification would differ (rotation-type operators have non-real spectrum), but Lean does not use it. I checked that with `[CompleteSpace E]` the Mathlib condition "algebraMap μ − T is not a unit in `E →L[ℝ] E`" is equivalent to "T − μ is not bijective" (a bijective bounded operator on a Banach space has bounded inverse). This does not arise as a defect.
- Junk values: `FiniteDimensional ℝ E` is a property (not a `finrank`), so the infinite-dimensionality hypothesis does not rely on `finrank = 0`. `HasEigenvalue` is existence of a nonzero eigenvector. No division or integrals. Does not arise.
- Vacuity: hypotheses are satisfiable (T = 0 on ℓ²; the compact diagonal operators on ℓ² give each of the cases). The empty-σ∖{0} case lies in the Finite alternative, so nothing is lost.
- Restriction of the source's class: none. T is a bounded operator, exactly Brezis's K(E) ⊂ L(E); E is an arbitrary infinite-dimensional real Banach space.
- Compactness: `IsCompactOperator` for a continuous linear map is equivalent to "unit ball has relatively compact image" (Mathlib definition: some neighbourhood of 0 has relatively compact image; equivalent for linear maps by scaling).
- Standalone Statement: it uses σ(T) and "eigenvalue" without defining them. The text says μ ranges over R, which signals the real spectrum, but σ(T) as a real spectrum (set of real λ with T − λI not bijective) is not stated. This is a finding: add one sentence defining σ(T) and eigenvalue; not a FAIL since the standard meaning over a real space is the one intended and the Lean matches Brezis's definition.
- Mathlib: part (b) is exactly Mathlib's `IsCompactOperator.hasEigenvalue_iff_mem_spectrum` (`FredholmAlternative.lean`, line 222), but (a) and (c) are not; the whole theorem is not a restatement. No `restates_mathlib`.

Verdict: PASS

All binders are source, standing or typing; the real spectrum matches Brezis's definition on pp. 162–163; the three conclusions are Theorem 6.8(a)–(c) with the finite cases merged.
