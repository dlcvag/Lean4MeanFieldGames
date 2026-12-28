# Fidelity comparison: Coordinate-Signed-Integral-Exists

Auditor: claude (Anthropic family), 2026-11-27. Re-audit of the note as corrected in commit e58bc535.

Verdict: PASS. A project lemma, tagged `project-lemma`, whose Fidelity section says plainly that no source prints it; the Statement is true as ordinary mathematics (sketch below), the Lean and the challenge state it exactly, and the vector-measure integral is never evaluated at a junk value because every continuous coordinate on compact K is integrable against the finite variation.

## Source premises, written before reading the Lean

Source checked: Brezis (2011), Section 4.3, printed pp. 115-116 (`literature/books/foundations/Brezis2011.pdf`). Setting: Ω a bounded open set of ℝ^N, E = C(Ω̄) with the sup norm, M(Ω) = E* the Radon measures. Theorem 4.31 (Riesz representation): for every μ in M(Ω) there is a unique signed Borel measure ν on Ω̄ with ⟨μ,u⟩ = ∫ u dν for every u in C(Ω̄). Quantifiers: for all μ, there exists a unique ν. It is scalar, on Ω̄ only, and it is the direction functional to measure. It prints neither the converse direction (a tuple of signed measures defines a continuous functional), nor any vector-valued C(K, ℝ^n) version, nor a general compact metric K. So no source prints the note's statement; the context of use is Gomes–Ricciardi `final_version.tex` lines 1196-1211 (checked: E* is identified with vector Radon measures, and C(Q_T; ℝ^N)* with signed Radon measures).

## Note against source and Lean

Statement: K compact metric with the Borel σ-algebra, n in ℕ, ν_1..ν_n finite signed Borel measures; there is a unique continuous real linear ℓ on C(K, ℝ^n), sup norm from the Euclidean norm, with ℓ(u) = Σ_i ∫ u_i dν_i for all u. Lean (`AnalysisBase.FunctionalAnalysis.coordinate_signed_integral_exists`) and the challenge (`Challenges/AnalysisBase/FunctionalAnalysis/SignedRiesz.lean`) agree binder by binder: `[MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (n : ℕ) (ν : Fin n → SignedMeasure K)`, conclusion `∃! ℓ : StrongDual ℝ C(K, EuclideanSpace ℝ (Fin n)), ∀ u, ℓ u = ∑ i, ∫ᵛ x, u x i ∂•(ν i)`. `StrongDual` is continuous linear, so "continuous real linear functional" is right. `SignedMeasure` in Mathlib is finite-valued, matching "finite signed".

Fidelity section: says plainly that this is a project lemma and that Brezis is cited for context only; that is accurate (I read Theorem 4.31 and it does not state this). The tag `project-lemma` is present.

## Own proof sketch (project lemma)

Fix i. For u in C(K, ℝ^n) the coordinate u_i is continuous, hence Borel measurable and bounded by ‖u‖ on compact K. The variation of ν_i is a finite measure, so u_i is integrable and the Mathlib vector-measure integral `∫ᵛ x, u_i x ∂•ν_i` (defined by `setToFun` on the variation; 0 only for non-integrable functions) equals ∫ u_i dν_i⁺ − ∫ u_i dν_i⁻. It is linear in u, and its absolute value is at most ‖u‖ times the total variation mass of ν_i. So ℓ(u) = Σ_i ∫ u_i dν_i is linear with ‖ℓ(u)‖ ≤ (Σ_i total variation of ν_i) ‖u‖, hence continuous: existence. Uniqueness: two functionals with the prescribed value at every u are equal pointwise. Empty K or n = 0: C(K, ℝ^n) is the zero space, ℓ = 0 exists and is unique. True.

## Table of binders

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| K : Type | typing | Carrier of the compact space |
| MetricSpace K, CompactSpace K | ruled | Project lemma, plan.md section 7 restricted-statements and project-lemma ruling decided 22 November 2026; compact metric K generalizes Brezis's closure of a bounded open set (also plan.md section 14 setting generalization); own proof sketch above shows it true |
| MeasurableSpace K, BorelSpace K | standing | Borel σ-algebra, as in Brezis Theorem 4.31 ("signed Borel measure") |
| n : ℕ | ruled | Number of coordinates; project lemma, plan.md section 7 ruling decided 22 November 2026; sketch above |
| ν : Fin n → SignedMeasure K | ruled | Tuple of finite signed Borel measures; project lemma, plan.md section 7 ruling decided 22 November 2026; sketch above |
| conclusion: unique ℓ in StrongDual with the coordinate-integral formula | ruled | Project lemma, plan.md section 7 ruling decided 22 November 2026; true by the sketch above |

## Constants and witnesses

The witness ℓ depends only on ν (and n, K). No constants. Uniqueness is genuine.

## Traps and checks

- Junk values: `∫ᵛ` is 0 on non-integrable functions; never reached, as shown. No division, no `fderiv`.
- Vacuity: none; every tuple ν is allowed (e.g. ν = 0 or Dirac masses).
- Scalar duality (L^∞)* = L¹ trap: not relevant.
- Readability: fine. Minor: the Fidelity paragraph about cylinder applications and the statement that "Independent fidelity review is pending" are process notes, not mathematics; harmless.
