# Fidelity comparison: Lagrangian-Primal-Optimal-Iff-Saddle-Point

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Checked source: local Ekeland–Témam scan, Chapter III §3, printed pp. 55–58. Standing setting: real locally convex spaces in duality; extended-real Φ on V×Y and L(u,p*)=inf_p(Φ(u,p)−⟨p*,p⟩)=−(Φ(u,·))* (p*). Proposition III.3.2, pp. 57–58, additionally assumes stability: h(0) is finite and h(p)=inf_uΦ(u,p) has a continuous supporting functional at 0. For every ū, primal optimality is equivalent to existence of a dual p̄* making a saddle point. The multiplier may depend on the problem and ū, and must work for all competitors.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V | typing | Primal carrier. |
| Y | typing | Perturbation carrier. |
| NormedAddCommGroup V | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ V | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedAddCommGroup Y | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ Y | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| Φ | source | Φ∈Γ₀ in III.3.1–3.2. |
| hΦ | source | Φ∈Γ₀ in III.3.1–3.2. |
| hΦc | source | Φ∈Γ₀ in III.3.1–3.2. |
| hΦl | source | Φ∈Γ₀ in III.3.1–3.2. |
| IsProper: ∀z, Φz≠⊥ | source | Expanded project predicate: never bottom and finite somewhere. |
| IsProper: ∃z, Φz≠⊤ | source | Expanded project predicate: never bottom and finite somewhere. |
| h_stable | source | Stability and optimality in III.3.2. |
| ubar | source | Stability and optimality in III.3.2. |
| p in value function | source | Stability and optimality in III.3.2. |
| u in value infimum | source | Stability and optimality in III.3.2. |
| pstarbar in conclusion | source | Stability and optimality in III.3.2. |
| subdifferential: h(0)≠⊥ | source | Expanded project stability predicate, Definition III.2.2. |
| subdifferential: h(0)≠⊤ | source | Expanded project stability predicate, Definition III.2.2. |
| subdifferential: ∀p, h(0)+q(p−0)≤h(p) | source | Expanded project stability predicate, Definition III.2.2. |
| q witnessing nonempty subdifferential | source | Expanded project stability predicate, Definition III.2.2. |

## Comparison and checks

Verdict: PASS

The note discloses the normed restriction under plan.md section 7. The production signature agrees with the Statement; no independent challenge is attached. The project definition lagrangian is exactly −sup_p(p*(p)−Φ(u,p)); all pairings are finite, so no indeterminate infinity-minus-infinity term occurs. Definition body, carrier, representative independence, characterization, and arbitrary-choice checks all PASS. There are no project hypothesis bundles. Coherence printed no warning or failure for this note.

Stability supplies a finite h(0) and one continuous support q. Its support inequality identifies q as a dual optimizer with the same value. For any primal optimizer ubar, the preceding primal-dual equivalence then supplies a saddle pair (ubar,q); conversely a saddle gives primal optimality. The existential multiplier comes after ubar, matching the source, and works for all competitors; in fact one stable dual optimizer works for all primal optimizers. Φ(u,p)=u²+p² provides a nonvacuous example. Both the finite-domain use of toReal and the infimum are protected from junk values by properness and the finite-point subdifferential definition.
