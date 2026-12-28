# Fidelity comparison: Cylinder-Sobolev-Complete

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Lean

Source read: Brezis (2011), §9.1, definition of W^{1,p}(Ω) and its norm, printed pp. 263-264, and Proposition 9.1, printed p. 264 (PDF pp. 278-279, `pdftotext`).

Setting: Ω ⊆ ℝ^N open, 1 ≤ p ≤ ∞. W^{1,p}(Ω) = {u ∈ L^p(Ω) : there are g_1..g_N ∈ L^p(Ω) with ∫ u ∂φ/∂x_i = −∫ g_i φ for all φ ∈ C_c^∞(Ω), i = 1..N}, with norm ‖u‖_p + Σ ‖∂u/∂x_i‖_p (or the equivalent (‖u‖_p^p + Σ‖∂_i u‖_p^p)^{1/p} for p < ∞). Proposition 9.1: W^{1,p}(Ω) is a Banach space for every 1 ≤ p ≤ ∞ (also reflexive for 1 < p < ∞, separable for p < ∞); proof: "adapt the proof of Proposition 8.1 using Tu = [u, ∇u]", i.e. the graph is a closed subspace of a finite product of L^p spaces.

The note's statement concerns not W^{1,p}(Ω) on an open Ω ⊆ ℝ^N, but the project's cylinder Sobolev graph SobolevGraph(d, T, p) on (0,T) × 𝕋^d, with its inherited maximum norm. It is NOT the printed space; it is a periodic-cylinder analogue of it, with a different test class (periodic C^1 tests, tests for the time derivative vanishing at both time faces, spatial tests free), and an equivalent maximum norm instead of the sum norm. The note's Fidelity section says "Brezis, Proposition 9.1, printed p. 264, is the source argument, adapted to the periodic cylinder and to the equivalent maximum norm."

## Definitions the statement uses (read in the project, not guessed)

From `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`: `Jet d T p := Option (Option (Fin d)) → CylinderLp d T p` (value, time derivative, d spatial derivatives, each an `Lp ℝ p (cylinderMeasure d T)` class; the Pi type has the sup norm, so the norm is max(‖u‖_p, ‖g_t‖_p, max_i ‖g_i‖_p)); `weakGraph d T p` is the infimum over all admissible tests (`i : Option (Fin d)` with a `C1PeriodicTest` φ, and `φ.InteriorTime T` required when i = none, the time case) of the kernel of the continuous functional (g_i, φ) ↦ ⟨pair φ, g_i⟩ + ⟨pair(∂_iφ), u⟩; here `pair ψ : Lp p →L[ℝ] ℝ` is the L^p–L^q pairing with ψ ∈ L^∞ ⊂ L^q (q the conjugate exponent; the cylinder measure is finite, so ψ ∈ L^q). This encodes: g_t is the weak time derivative of u against periodic C^1 tests vanishing at t = 0, T, and g_i the weak spatial derivative against all periodic C^1 tests. `SobolevGraph d T p := ↥(weakGraph d T p)` with the inherited Pi norm.

- Body of `weakGraph`: correct as the intersection of kernels of the weak-equation residuals, with the signs matching ∫ u ∂φ = −∫ gφ.
- Carrier: closed subspace of the finite product `Jet`; a vector space.
- Representatives: the jet entries are `Lp` classes, so the definition is independent of representatives.
- Characterization: it characterizes the cylinder analogue of W^{1,p} (weak derivatives in L^p), and the decision D3 (pending_decisions.md line 13) records the closed graph as the approved cylinder space.
- Arbitrary choices: none beyond the test class and the max norm (both decided in D3 and in the note).

## Setting ruling and proof sketch for the adapted statement

The change of setting (open Ω ⊆ ℝ^N to the torus cylinder) is allowed by plan.md section 14 "The setting": "Sobolev spaces live on open Ω ⊆ ℝ^d, on ℝ^d, on the torus and on space-time cylinders"; "Torus trial": "Cylinders use restricted Lebesgue measure in time times that spatial measure" (adopted 3 November 2026); and the recorded decision D3, pending_decisions.md line 13 ("The cylinder space is approved now: the carrier (0,T) × 𝕋^d with `cylinderMeasure`, periodic C^1 tests, the weak time and space derivatives, and the closed graph space"). My own proof that the adapted statement is true: for 1 ≤ p ≤ ∞ the space L^p(μ) is complete (Riesz-Fischer; true for p = ∞ too); a finite product with the sup norm is complete. For each admissible test φ and index i, the residual (g, u) ↦ ∫ g_i φ + ∫ u ∂_iφ is a continuous linear functional on the product because φ and its derivatives are essentially bounded on the finite cylinder (a C^1 periodic function is bounded on [0,T] × [0,1]^d), so Hölder bounds |∫ gφ| ≤ ‖g‖_p ‖φ‖_q ≤ ‖g‖_p ‖φ‖_∞ μ(cylinder)^{1/q}; at p = ∞ the pairing is with the L^1 function φ, again bounded. Each kernel is closed, so the intersection is closed, and a closed subspace of a complete space is complete. The identical argument is Brezis' ("adapt Proposition 8.1"), with no use of Ω ⊆ ℝ^N. For T ≤ 0 the measure is 0, every L^p space is {0} and the claim holds trivially.

## Statement against Lean

Statement: d ∈ ℕ, T ∈ ℝ, 1 ≤ p ≤ ∞: SobolevGraph(d,T,p) is a complete metric space in its inherited norm max(‖u‖_p, ‖u_t‖_p, max_i ‖u_i‖_p), hence a real Banach space.

Lean (`sobolevGraph_complete`): `(d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (SobolevGraph d T p)`; the Fidelity section says it is an `instance` restating the challenge's instance with the same type. `Fact (1 ≤ p)` is the condition 1 ≤ p ≤ ∞ in ℝ≥0∞ (so p = ∞ included). The Statement's "complete metric space ... hence a real Banach space" is the same, the second clause being the standard consequence for a normed space.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | ruled | Torus dimension; plan.md section 14 and D3 (pending_decisions.md line 13). |
| T : ℝ | ruled | Cylinder (0,T) × 𝕋^d, all real T (zero space if T ≤ 0); plan.md section 14 (The setting) and D3 (pending_decisions.md line 13), as in the row above. |
| p : ℝ≥0∞, [Fact (1 ≤ p)] | source | Brezis' standing range 1 ≤ p ≤ ∞ (printed pp. 263-264, Prop. 9.1: "Banach space for every 1 ≤ p ≤ ∞"). |
| conclusion: CompleteSpace (SobolevGraph d T p) | ruled | Completeness of the adapted space, the content of Prop. 9.1's "Banach space" for the project's cylinder Sobolev graph with its max norm; plan.md section 14 (The setting) and D3 (pending_decisions.md line 13), as above, with the sketch above. |

Fields of project-defined structures used by the statement: the structure `C1PeriodicTest d` occurs inside `weakGraph`; its fields `toFun`, `contDiff : ContDiff ℝ 1 toFun` and `periodic` are the admissible-test class of D3 and are definitional (they define which space is considered, not hypotheses of the theorem), covered by the same ruling. `InteriorTime T` (zero at both time faces) is likewise part of the definition of the space.

No `excess` row.

## Traps of step 4

- Junk values: none in the statement. Completeness is a property of the metric, no totalized integral enters the statement; inside the definition the pairing is a bounded linear functional, not an integral that could be junk.
- Vacuity: SobolevGraph is nonempty (0, and for T ≥ 0 every classical test gives a jet, `c1SobolevGraph`); for T > 0 it contains the constants, so completeness is a nontrivial statement about a nontrivial space.
- Restriction of the source's class: Prop. 9.1 says Banach for every 1 ≤ p ≤ ∞ on every open Ω; the Lean statement covers 1 ≤ p ≤ ∞ on the periodic cylinder for every T ∈ ℝ, d ∈ ℕ. The other claims of Prop. 9.1 (reflexive for 1 < p < ∞, separable for p < ∞, H^1 a Hilbert space) are not part of this note, and the note does not claim them (reflexivity is a separate theorem, `sobolevGraph_reflexive`). This note covers only the "Banach space" clause, which is its title.
- Norm: the max norm is equivalent but not equal to Brezis' sum norm; the note says so. Completeness is invariant under equivalent norms, so the printed statement in the sum norm is equivalent.
- Statement stands alone: the space SobolevGraph(d,T,p) is defined by the linked note [[Cylinder-Sobolev-Space]] (and [[Cylinder-Measure]]); the norm is spelled out in the Statement. Acceptable.
- Mathlib restatement: the proof is `(weakGraph_isClosed d T p).completeSpace_coe`, i.e. the Mathlib lemma `IsClosed.completeSpace_coe` applied to the project lemma `weakGraph_isClosed` (whose proof is `Submodule.coe_iInf`, `isClosed_iInter` and `ContinuousLinearMap.isClosed_ker` on the project's residual functionals). The substantive content is that the project's residuals are continuous, which is project work; I would not tag the note `restates_mathlib`, but its proof is short.
- Fidelity-section accuracy: Proposition 9.1 on printed p. 264 and the definition on p. 263: confirmed. "In Lean this is an `instance`": confirmed in `Cylinder.lean` line 158.

Verdict: PASS

Reasons: the Statement is true (own closed-subspace-of-a-product argument), it matches the Lean, the definitions it depends on were read and mean what they say, and the change from open Ω ⊆ ℝ^N to the periodic cylinder is covered by plan.md section 14 and the recorded decision D3, with the adapted proof sketched above. The note correctly says the norm is the maximum norm and that this is not the printed sum norm.
