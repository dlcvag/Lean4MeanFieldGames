# Fidelity comparison: Signed-Riesz-Norm

Auditor: claude (Anthropic family), 2026-11-27. Re-audit of the note as corrected in commit e58bc535.

Verdict: PASS. A project lemma, tagged `project-lemma`, whose Fidelity section says plainly that no source prints it (correct: Brezis Theorem 4.31 gives existence and uniqueness of the representing measure, not the norm identity); the Statement ‖ℓ‖ = total variation of ν on K is true (sketch below), and the Lean and challenge state it exactly, with no junk integral.

## Source premises, written before reading the Lean

Source checked: Brezis (2011), Section 4.3, printed pp. 115-116. Ω ⊂ ℝ^N bounded open, E = C(Ω̄) with the sup norm, M(Ω) = E*. Theorem 4.31: for each μ in M(Ω) there is a unique signed Borel measure ν on Ω̄ with ⟨μ,u⟩ = ∫ u dν for all u in C(Ω̄). Before the theorem Brezis notes only that the embedding of L¹ into M(Ω) is an isometry, ‖T_f‖ = ‖f‖_1 (Exercise 4.26). No statement that ‖μ‖_{E*} equals the total variation of ν appears. So the note's identity is not printed in the cited source.

## Note against Lean

Statement: K compact metric, Borel; ℓ continuous linear on C(K, ℝ) with the uniform norm; ν finite signed Borel with ℓ(u) = ∫ u dν for every continuous u. Then ‖ℓ‖ equals the total variation measure of ν evaluated on K. Lean `AnalysisBase.FunctionalAnalysis.signed_riesz_norm` and the challenge in `Challenges/AnalysisBase/FunctionalAnalysis/SignedRiesz.lean`: `(ℓ : StrongDual ℝ C(K, ℝ)) (ν : SignedMeasure K) (hν : ∀ u, ℓ u = ∫ᵛ x, u x ∂•ν) : ‖ℓ‖ = ν.totalVariation.real univ`. Identical. `totalVariation` is Mathlib's ν⁺ + ν⁻ from the Jordan decomposition, a finite measure, so `.real univ` is its finite mass, not a truncated infinity.

## Own proof sketch (project lemma)

Upper bound: for continuous u, ∫ u dν is bounded in absolute value by ∫ abs(u) d(total variation) ≤ ‖u‖ times the mass, so ‖ℓ‖ ≤ mass. Lower bound: Hahn decomposition K = P ∪ N; s = 1_P − 1_N has ∫ s dν = mass. The total variation measure λ is a finite Borel measure on a compact metric space, hence regular, so continuous functions are dense in L¹(λ); truncating to [−1, 1] keeps ‖u_k‖ ≤ 1 and u_k → s in L¹(λ). Then ℓ(u_k) = ∫ u_k dν → ∫ s dν = mass, and abs(ℓ(u_k)) ≤ ‖ℓ‖, giving mass ≤ ‖ℓ‖. Empty K: both sides 0. Zero measure: both 0. True. The hypothesis hν uses the vector-measure integral; for continuous u on compact K it is integrable against the variation, so the integral is the honest signed integral.

## Table of binders

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| K : Type | typing | Carrier |
| MetricSpace K, CompactSpace K | ruled | Project lemma, plan.md section 7 restricted-statements and project-lemma ruling decided 22 November 2026; generalizes Brezis's closure of a bounded open set (plan.md section 14 setting); own proof sketch above |
| MeasurableSpace K, BorelSpace K | standing | Borel σ-algebra, as in Brezis Theorem 4.31 |
| ℓ : StrongDual ℝ C(K, ℝ) | source | Brezis's μ in M(Ω) = C(Ω̄)* |
| ν : SignedMeasure K | source | Brezis's representing signed Borel measure |
| hν : ℓ u = ∫ u dν for every continuous u | source | Representation identity of Theorem 4.31 |
| conclusion ‖ℓ‖ = total variation mass | ruled | Not printed; project lemma, plan.md section 7 ruling decided 22 November 2026; true by the sketch above |

## Constants and witnesses

None; an exact identity.

## Traps and checks

- Junk values: `∫ᵛ` only at integrable functions; `.real` of a finite measure. No division.
- Vacuity: hypotheses satisfiable (ν = Dirac mass, ℓ = evaluation).
- Readability: good. The Fidelity process text ("Independent fidelity review is pending") is stale but not mathematical.
