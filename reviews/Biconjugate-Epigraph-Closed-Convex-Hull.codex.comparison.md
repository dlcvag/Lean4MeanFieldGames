# Fidelity comparison: Biconjugate-Epigraph-Closed-Convex-Hull

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Source checked visually: Ekeland–Témam, printed p. 16, Proposition I.3.2, with the conjugate definition on pp. 16–17. For any extended-real F on a real locally convex Hausdorff space admitting a continuous affine minorant, its Γ-regularization G has real epigraph equal to the closed convex hull of epi F. Biconjugation identifies G with F** for the separating continuous dual. The minorant excludes −∞ values but permits F identically +∞. No convexity, lower semicontinuity or properness of F is assumed. The closure/duality topology must be accounted for in any normed-space specialization.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E | typing | Underlying carrier. |
| NormedAddCommGroup E | ruled | Explicit normed restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ E | ruled | Same recorded restriction; plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| F | source | Extended-real function in I.3.2. |
| ha | source | Existence of continuous affine minorant. |
| p in ha | source | Continuous dual functional witnessing the minorant. |
| c in ha | source | Finite real offset. |
| x in ha | source | The minorant holds at every point. |
| q : E×ℝ in each set | source | Real epigraph variables, not EReal heights. |

## Comparison and checks

Verdict: PASS

The note and both Lean signatures agree; the note discloses the normed restriction and the double-dual restriction along the canonical inclusion. Independent argument: F** is the supremum of continuous affine minorants, whose real epigraph is the closed convex envelope of epi F by separation. Weak and norm closures of a convex subset of E×ℝ coincide by Hahn–Banach, so norm closure is correct. The conjugate definition is exactly sup_x(p(x)−F(x)), over EReal; finite pairings avoid an undefined ∞−∞ term. A finite affine minorant prevents F from taking −∞. F≡+∞ is allowed: its epigraph is empty, F*=−∞, and F**=+∞, giving equality of empty sets rather than an accidental real-valued infimum. F=0 gives a nonempty example. Definition checks for conjugate: body PASS, carrier PASS, representative independence PASS (ordinary functions), characterization PASS (the supremum formula), arbitrary-choice check PASS (canonical complete-order supremum). No project structure fields are present and there are no restricted-dependence constants. Coherence printed no warning or failure for this note.


Citation follow-up: Proposition I.4.1 identifying the biconjugate with the Γ-regularization is on printed p. 18 (PDF p. 33), visually checked during final verification. This corrects the initial page attribution, without changing the source premises or the argument.
