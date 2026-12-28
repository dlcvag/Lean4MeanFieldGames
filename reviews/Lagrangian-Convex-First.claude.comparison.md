# Claude audit of Lagrangian-Convex-First

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Read on `main` at 46e0035d; statements unchanged at the time of recording (only generated status lines of five Lagrangian notes changed).

Rechecked on 4 December 2026; the statement is unchanged.

## Premises (source first)

Ekeland and Témam (1999), Chapter III, read in `literature/books/foundations/EkelandTemam1999.pdf` (PDF page = printed page + 15).

- Standing setting (§III.1, printed pp. 46-47): V, V* and Y, Y* Hausdorff topological vector spaces in duality; Φ : V × Y → R̄.
- Definition 3.1 (printed p. 54): -L(u, p*) = sup_p [⟨p*, p⟩ - Φ(u, p)].
- Lemma 3.1, second part, (3.4), printed p. 55: if Φ is convex, then for all p* ∈ Y*, L_{p*} : u ↦ L(u, p*) is convex from V into R̄. Convexity of an R̄-valued function is the book's Definition I.2.1, equivalent to convexity of the epigraph {(u, a) ∈ V × R : F(u) ≤ a} (Proposition I.2.1, printed p. 9).
- No constants or witnesses.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `V`, `Y` types with `NormedAddCommGroup`, `NormedSpace ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas", owner's decision of 22 November 2026: normed spaces with continuous duals in place of general dual pairs; named in the Statement and in the Fidelity "Scope" paragraph) |
| `Φ : V × Y → EReal` | source |
| `hΦc`: the real epigraph of Φ is convex in `(V × Y) × ℝ` | source (Φ convex, via Proposition I.2.1) |
| `pstar : StrongDual ℝ Y` | source (p* ∈ Y*) |
| conclusion: the real epigraph of u ↦ L(u, p*) is convex in `V × ℝ` | source ((3.4), via Proposition I.2.1) |

## Source against note, note against Lean

The note's Statement and the Lean agree with (3.4), with convexity read through epigraphs on both sides, as the book itself allows. The Fidelity section rightly explains why `toReal` convexity would be wrong when L takes -∞. The restriction to normed spaces is named. No hypothesis beyond the book's.

## Vacuity, junk values, traps

The hypothesis is satisfiable (Φ = 0). No `toReal`, no integrals, no division. No zero-argument `Prop` in the closure. Not a weak target: it is the second part of Lemma 3.1 in full.

Verdict: PASS
