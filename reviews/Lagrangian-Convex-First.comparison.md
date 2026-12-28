# Fidelity comparison: Lagrangian-Convex-First

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Checked source: local Ekeland–Témam scan, Chapter III §3, printed pp. 55–58. Standing setting: real locally convex spaces in duality; extended-real Φ on V×Y and L(u,p*)=inf_p(Φ(u,p)−⟨p*,p⟩)=−(Φ(u,·))* (p*). Lemma III.3.1 second part: if Φ is jointly convex, then for every fixed p*, L(·,p*) is convex. No lower semicontinuity conclusion is asserted, and no properness or finite-value assumption is imposed. The proof uses real epigraph approximations to the infimum, including infinite values.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V | typing | Primal carrier. |
| Y | typing | Perturbation carrier. |
| NormedAddCommGroup V | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ V | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedAddCommGroup Y | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ Y | ruled | Disclosed normed-space restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| Φ | source | III.3.1 second part. |
| hΦc | source | III.3.1 second part. |
| pstar | source | III.3.1 second part. |
| z in epigraph of Φ | source | III.3.1 second part. |
| q in epigraph of L | source | III.3.1 second part. |

## Comparison and checks

Verdict: PASS

The note discloses the normed restriction under plan.md section 7. The production signature agrees with the Statement; no independent challenge is attached. The project definition lagrangian is exactly −sup_p(p*(p)−Φ(u,p)); all pairings are finite, so no indeterminate infinity-minus-infinity term occurs. Definition body, carrier, representative independence, characterization, and arbitrary-choice checks all PASS. There are no project hypothesis bundles. Coherence printed no warning or failure for this note.

Fix p*. For two points with finite real upper bounds on L, approximate each infimum by values of Φ(u,p)−p*(p), use convexity of the joint real epigraph and linearity of p*, then let the approximation errors go to zero. A −∞ value is handled by arbitrarily negative real bounds; a +∞ endpoint supplies no point in the real epigraph. This proves exactly the source’s extended-real convexity, without false toReal convexity and without asserting lsc in u. Φ(u,p)=u²+p² on ℝ² is a nonvacuous example. No witnesses or constants are claimed.
