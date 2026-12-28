# Fidelity comparison: Banach-Dieudonne-Krein-Smulian

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Statement or the Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Theorem 3.33 (Banach-Dieudonne-Krein-Smulian), printed p. 79 (PDF p. 94; offset PDF = printed + 15, confirmed at printed 6/PDF 21, 46/PDF 61, 86/PDF 101). Text layer used. Real scalars (Preface). It sits in the Comments on Chapter 3, and the proof is only referenced (Bourbaki, Holmes and others, and Problem 11).

Assumptions: E is a Banach space; C in E' is a convex subset (not assumed closed or nonempty). Hypothesis: for every integer n, the set C ∩ (n B_E') is closed for the weak-star topology sigma(E',E), where B_E' is the closed unit ball of E' in the dual norm. Conclusion: C is closed in sigma(E',E). Only this one direction is stated in the book. The converse (C weak-star closed implies each C ∩ nB weak-star closed) is not stated but is immediate, since closed balls of E' are weak-star closed (by hand: the ball is the intersection over x in E of the sets {f : abs(f(x)) <= r norm(x)}, each closed for sigma(E',E); also Mathlib's `WeakDual.isClosed_closedBall`, used in the project proof).

## Statement of the note against the source

The note states an equivalence of three conditions: C weak-star closed; for every real r, C ∩ closed ball of radius r is weak-star closed; for every natural n, the same. The book's content is: (n integers) implies (C closed). The additional claims are the trivial directions: closed implies each ball-intersection is closed, by the Alaoglu remark (an intersection of two weak-star closed sets), and the version for real r, which follows from the natural-number version (given r take integer n >= r; C ∩ B_r = (C ∩ B_n) ∩ B_r, both weak-star closed; for r < 0 the ball is empty). So the note proves slightly more than the book states, all trivially true; nothing is weaker. n = 0 included by Lean/note: C ∩ {0} is empty or a point, weak-star closed (Hausdorff), so including n = 0 in the hypothesis is harmless; Brezis's "every integer n" is read as n >= 1, and the two readings are equivalent. Standalone; LaTeX only.

## Lean (`banach_dieudonne_krein_smulian`)

`WeakDual.toStrongDual ⁻¹' S` is the set S viewed in `WeakDual ℝ E` (carrying the weak-star topology; `toStrongDual` is the linear equivalence from WeakDual to StrongDual), so `IsClosed (toStrongDual ⁻¹' S)` is weak-star closedness of S. `Metric.closedBall 0 r` in `StrongDual ℝ E` is the closed ball of the dual norm, and for r : ℝ it is empty when r < 0. The statement is `(closed ↔ ∀ r : ℝ, ...) ∧ (closed ↔ ∀ n : ℕ, ...)`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, [NormedAddCommGroup E] | typing | Banach space E |
| [NormedSpace ℝ E] | standing | real scalars |
| [CompleteSpace E] | source | E is a Banach space |
| C : Set (StrongDual ℝ E) | source | C a subset of E' |
| hC : Convex ℝ C | source | C convex |
| closed iff all real radii | source | the trivial direction plus the real-radius form, proved above to be implied by the source's statement |
| closed iff all natural radii | source | Theorem 3.33 and its converse |

## Constants and witnesses

None. The radii range over all reals or naturals; no witness.

## Traps

- Topology: the main trap. Weak-star closedness is expressed on `WeakDual ℝ E`, not as closedness in the norm topology of E' (which would make the theorem false-looking/trivial: balls are norm closed). The preimage under `toStrongDual` is the correct way. Both the main set C and the pieces C ∩ B are treated in the weak-star topology. OK.
- Convexity and completeness are hypotheses of the source theorem and are kept; I did not construct counterexamples without them and make no claim that they are necessary.
- Junk values: none. Vacuity: satisfiable (C = a weak-star closed convex set, or empty; empty set is convex and the statement reads true = true).
- Mathlib restatement: no; Mathlib has no Krein-Smulian; the proof (a long construction with separating functionals) is the project's own.
- Standalone: yes. The title says "Banach-Dieudonne-Krein-Smulian", the Fidelity section is accurate.

Verdict: PASS. The Lean statement contains Brezis's Theorem 3.33 (read with n >= 1 or n >= 0, equivalently) together with its immediate converse and the real-radius reformulation, all of which are true consequences; the weak-star topology is encoded correctly.
