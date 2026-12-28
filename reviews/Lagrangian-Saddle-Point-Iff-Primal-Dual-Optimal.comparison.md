# Fidelity comparison: Lagrangian-Saddle-Point-Iff-Primal-Dual-Optimal

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Checked source: local Ekeland–Témam scan, Chapter III §3, printed pp. 55–58. Standing setting: real locally convex spaces in duality; extended-real Φ on V×Y and L(u,p*)=inf_p(Φ(u,p)−⟨p*,p⟩)=−(Φ(u,·))* (p*). Proposition III.3.1 assumes Φ∈Γ₀(V×Y), i.e. proper, convex and lsc. For each pair (ū,p̄*), being a saddle point L(ū,p*)≤L(ū,p̄*)≤L(u,p̄*) for all u,p* is equivalent to primal and dual optimality plus equality of infimum and supremum. The identities Φ(u,0)=sup_p*L(u,p*) and −Φ*(0,p*)=inf_uL(u,p*) are the mechanism.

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
| ubar | source | All candidate points and all competitors in III.3.1. |
| pstarbar | source | All candidate points and all competitors in III.3.1. |
| u in primal infimum | source | All candidate points and all competitors in III.3.1. |
| pstar in dual supremum | source | All candidate points and all competitors in III.3.1. |
| u in saddle inequalities | source | All candidate points and all competitors in III.3.1. |
| pstar in saddle inequalities | source | All candidate points and all competitors in III.3.1. |

## Comparison and checks

Verdict: PASS

The note discloses the normed restriction under plan.md section 7. The production signature agrees with the Statement; no independent challenge is attached. The project definition lagrangian is exactly −sup_p(p*(p)−Φ(u,p)); all pairings are finite, so no indeterminate infinity-minus-infinity term occurs. Definition body, carrier, representative independence, characterization, and arbitrary-choice checks all PASS. There are no project hypothesis bundles. Coherence printed no warning or failure for this note.

Properness makes toReal valid on the effective domain. Fenchel–Moreau for each slice gives Φ(u,0)=sup_p*L(u,p*); this includes the identically +∞ slice. Direct rearrangement gives −Φ*(0,p*)=inf_uL(u,p*). With these identities the saddle inequalities are exactly primal optimality, dual optimality and equality of values. IsSaddlePointOn is the upstream pair of inequalities on both universal sets. Properness plus all three equalities force the attained value to be finite: a primal value cannot be −∞ and a dual value cannot be +∞. Equality of optimal values alone would not force finiteness, so the note’s vacuity sentence is read together with the two attainment clauses. Φ(u,p)=u²+p², ubar=pstarbar=0 witnesses the hypotheses and saddle conclusion. No new constant or witness is asserted.
