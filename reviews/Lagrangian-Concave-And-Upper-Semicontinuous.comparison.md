# Fidelity comparison: Lagrangian-Concave-And-Upper-Semicontinuous

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Checked source: local Ekeland–Témam scan, Chapter III §3, printed pp. 55–58. Standing setting: real locally convex spaces in duality; extended-real Φ on V×Y and L(u,p*)=inf_p(Φ(u,p)−⟨p*,p⟩)=−(Φ(u,·))* (p*). Lemma III.3.1 first part: for every fixed u and arbitrary Φ, L(u,·) is concave and upper semicontinuous on the dual. Concavity means −L is convex. Infinite values are allowed; no properness or convexity of Φ is required for this part.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V | typing | Primal carrier. |
| Y | typing | Perturbation carrier. |
| NormedAddCommGroup V | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ V | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedAddCommGroup Y | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ Y | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| Φ | source | Arbitrary perturbation, fixed primal point and dual variables in III.3.1. |
| u | source | Arbitrary perturbation, fixed primal point and dual variables in III.3.1. |
| q=(p*,t) in real epigraph | source | Arbitrary perturbation, fixed primal point and dual variables in III.3.1. |
| w : WeakDual ℝ Y | source | Arbitrary perturbation, fixed primal point and dual variables in III.3.1. |

## Comparison and checks

Verdict: PASS

The note discloses the normed restriction under plan.md section 7. The production signature agrees with the Statement; no independent challenge is attached. The project definition lagrangian is exactly −sup_p(p*(p)−Φ(u,p)); all pairings are finite, so no indeterminate infinity-minus-infinity term occurs. Definition body, carrier, representative independence, characterization, and arbitrary-choice checks all PASS. There are no project hypothesis bundles. Coherence printed no warning or failure for this note.

For each p, p*↦p*(p)−Φ(u,p) is continuous affine or a constant infinity. Its supremum is convex and weak-* lsc, so the negative is concave and weak-* usc; the stronger norm topology also gives usc. The real-epigraph formulation handles both infinities without toReal. Φ=0 gives L(u,0)=0 and L(u,p*)=−∞ for nonzero p*, a substantive example. No constants or existential witnesses occur, and no extra regularity of Φ has been imposed.
