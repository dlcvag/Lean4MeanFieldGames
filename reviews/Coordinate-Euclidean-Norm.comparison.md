# Fidelity comparison: Coordinate-Euclidean-Norm

Auditor: codex. Date: 2026-11-28.

## Source premises recorded before note body and Lean

No bibliography source is listed in this note's metadata, so there is no cited passage to reconstruct. Independent mathematical specification before opening the note body or Lean: for every finite dimension d and every v in R^d, the Euclidean norm is sqrt(sum_i v_i^2). The summands are nonnegative; the result is real and nonnegative, vanishes exactly on the zero vector, and is homogeneous and subadditive. The empty sum at d=0 yields zero on the unique vector. This is the standard coordinate definition, not a theorem attributed to an unchecked book.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason / scope |
|---|---|---|
| d : ℕ | standing | Finite coordinate dimension; the empty-dimensional case is well-defined. |
| p : Fin d → ℝ | source | A real coordinate vector. |
| k : Fin d in dotProduct | typing | Finite-sum index; there are no structure fields or extra hypotheses. |

## Comparison and checks

Source follow-up: after the metadata-only source inventory found no source entry, the note body identified Ern–Guermond (2021). Before inspecting the Lean definition, I checked `literature/books/foundations/ErnGuermond2021.pdf`, Chapter 1 opening conventions and Chapter 9 opening paragraph, which explicitly distinguish the Euclidean norm and Euclidean dot product. Chapter 8, section 8.1, uses this norm for cell diameter. The key `ernFiniteElementsApproximation2021` does exist in `bibliography/proposed.bib`; the note honestly identifies it as proposed, while its sources array remains empty. This is a metadata gap, not an incorrect mathematical citation.

Note → Lean: `lean/NumericsBase/Spec/FiniteElements/Mesh.lean:39` defines `Real.sqrt (dotProduct p p)`. Expanding the dot product yields the finite sum p_k*p_k, exactly the note's squares.

Definition verdicts: body PASS; carrier PASS; representative independence PASS (coordinates are actual vectors, not equivalence classes); characterization PASS; arbitrary-choice check PASS. Each summand is nonnegative, so Real.sqrt never uses its negative-input fallback. The square root is the unique nonnegative root. Sum p_k²=0 iff all coordinates vanish; homogeneity follows from squaring and sqrt(a²)=abs(a), and the triangle inequality follows from the finite-dimensional Cauchy–Schwarz inequality. This independently identifies the usual Euclidean norm.

At d=0 there is exactly one vector and the empty sum is zero. At p=(3,4) in dimension two the value is 5, whereas the ambient coordinate-space sup norm is 4. This checks the distinction that motivates the wrapper. There are no hidden Mesh fields: Mesh is defined later but this declaration takes no mesh. No derivative, integral, division, measurability, duality or compactness issue is involved; the definition is not a weaker replacement for a finite-element estimate.

## Mechanical warnings and scope

Ran `python3 tools/mfg.py coherence` without `--write`: no warning for this note or its named declarations, including no no-argument `Prop` warning. The command reported two unrelated stale built book editions, five unrelated open-task warnings and an aggregate upstream-note backlog. This is a source/statement audit, not a fresh build or proof receipt. No challenge was assigned. No other auditor's comparison or audit fixture was read.

Verdict: PASS — the finite sum and nonnegative square root give the coordinate Euclidean norm.
