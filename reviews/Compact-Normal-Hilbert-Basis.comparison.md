# Fidelity comparison: Compact-Normal-Hilbert-Basis

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Proposition 11.36, printed p. 369 (PDF p. 384; printed number 369 visible on that page, so printed = PDF − 15). Setting: Section 11.4, Banach and Hilbert spaces over C. Hypotheses: H is a separable Hilbert space over C; T is in L(H) (bounded linear), compact, and normal, meaning T*∘T = T∘T* (the definition printed on the same page just before Proposition 11.35). Conclusion: H has a Hilbert basis (an orthonormal family whose span is dense) consisting of eigenvectors of T; the eigenvalues need not be real. The proof applies the argument of Theorem 6.11 with Proposition 11.35 in place of Corollary 6.10, and uses that the field is C. Separability is what makes the basis countable.

## Binder and hypothesis table

Declaration: `AnalysisBase.FunctionalAnalysis.exists_countable_hilbertBasis_eigenvectors` (challenge `Challenges.AnalysisBase.FunctionalAnalysis.CompactNormal`; challenge text agrees with the note's signature, with `ContinuousLinearMap.adjoint` opened).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{H : Type u}` | typing | Carrier, universe u so that the index type can live in the same universe. |
| `[NormedAddCommGroup H]` | standing | Hilbert space: norm. |
| `[InnerProductSpace ℂ H]` | source | Hilbert space over C: the field is essential (the book says the result fails for real spaces). |
| `[CompleteSpace H]` | source | Hilbert (complete). |
| `[TopologicalSpace.SeparableSpace H]` | source | "separable Hilbert space". |
| `{T : H →L[ℂ] H}` | source | T in L(H): bounded C-linear operator. |
| `hT : IsCompactOperator T` | source | T compact (Brezis K(H): T maps the unit ball to a relatively compact set; for bounded T this is Mathlib's `IsCompactOperator`). |
| `hn : adjoint T * T = T * adjoint T` | source | Normality, as defined before Prop 11.35. |
| conclusion `∃ ι : Type u, ∃ _ : Countable ι, ∃ b : HilbertBasis ι ℂ H` | source | A Hilbert basis of H, countable (as separability implies). |
| conclusion `∀ i, ∃ μ : ℂ, T (b i) = μ • b i` | source | Every basis vector is an eigenvector; b i has norm 1 (orthonormal family) so μ is a genuine eigenvalue and the zero vector is not used as a fake eigenvector. |

## Constants and witnesses

The index type ι and the basis b are witnesses and depend on T (and H). The eigenvalue μ depends on i. The source likewise provides a basis depending on T. No uniformity beyond that is claimed or needed.

## Traps

- Junk values: none; no division, finrank, integral or spectrum is used. The eigenvalue condition is stated as T (b i) = μ • b i, and `HilbertBasis` members are unit vectors, so it is not trivially satisfied by 0.
- Wrong field: H is over C (`InnerProductSpace ℂ H`, `T : H →L[ℂ] H`), as the source requires. This does not arise as a defect.
- Vacuity: hypotheses are satisfiable (T = 0, or T diagonal with entries tending to 0 on ℓ² over C). For H = 0 the empty index type works, which agrees with the source (the zero space has the empty basis).
- Restriction of the source's class: none. The source's hypotheses are T bounded, compact, normal on a separable complex Hilbert space, and the Lean has exactly those. (The note's Fidelity section mentions a second module-level theorem that drops separability; it is not the audited declaration.)
- Generalization: none in the audited declaration.
- Standalone Statement: it defines normal (T*T = TT*) and the adjoint, and states the basis and eigenvector conditions explicitly. "Hilbert basis" is not defined but is standard (complete orthonormal family); not a defect.
- Is it a Mathlib restatement? No: I grepped Mathlib for a spectral theorem for compact normal operators and found none; the proof (about 250 lines in `CompactNormal.lean`) uses Mathlib's `hasEigenvalue_iff_mem_spectrum` for compact operators but the decomposition itself is project work. No `restates_mathlib`.

Verdict: PASS

The Lean statement reproduces Brezis Proposition 11.36 hypothesis for hypothesis (separable complex Hilbert space, compact, normal) and conclusion for conclusion; every row is classified source, standing, typing or ruled.
