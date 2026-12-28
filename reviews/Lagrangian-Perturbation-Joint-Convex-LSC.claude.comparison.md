# Claude audit of Lagrangian-Perturbation-Joint-Convex-LSC

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Read on `main` at 46e0035d; statements unchanged at the time of recording (only generated status lines of five Lagrangian notes changed).

## Premises (source first)

Ekeland and Témam (1999), Chapter VI, §4.1, printed p. 182 (PDF 197), read.

- Setting of §4.1 as for Lemma 4.1: L real-valued on A × B, A ⊂ V, B ⊂ Y*, locally convex spaces in duality; Φ by (4.1)-(4.2).
- Lemma 4.2: assume (4.3) A ⊂ V closed and convex; (4.4) "∀ p* ∈ E", u ↦ L(u, p*) convex and l.s.c. Then (4.5) (u, p) ↦ Φ(u, p) is convex and l.s.c. on V × Y.
- The "E" in (4.4) is a misprint for B: the proof says "With (4.4), (u, p) ↦ ⟨p, p*⟩ + L(u, p*) is convex and l.s.c. on A × Y, ∀ p* ∈ B". Since L(·, p*) is defined only on A, "convex and l.s.c." is read on A; with A closed, l.s.c. on A in the relative topology is the same as l.s.c. on V of its extension by +∞.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `V`, `Y` with `NormedAddCommGroup`, `NormedSpace ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas", owner's decision of 22 November 2026: normed spaces with continuous duals; named in the Statement and in the Fidelity "Scope" paragraph) |
| `A : Set V`, `B : Set (StrongDual ℝ Y)` | source |
| `L : V → StrongDual ℝ Y → ℝ` | typing (values off A × B are not read) |
| `hA_closed : IsClosed A` | source ((4.3)) |
| `hA_conv : Convex ℝ A` | source ((4.3)) |
| `hL_conv : ∀ p* ∈ B, ConvexOn ℝ A (L · p*)` | source ((4.4), with E read as B) |
| `hL_lsc : ∀ p* ∈ B, LowerSemicontinuousOn (L · p*) A` | source ((4.4), with E read as B, l.s.c. on A) |
| conclusion: real epigraph of Φ convex in `(V × Y) × ℝ`, Φ l.s.c. on `V × Y` | source ((4.5)) |

## Source against note, note against Lean

Match. The note's Fidelity section records the misprint and the reading used. Observation for the record keepers, not a fidelity defect: the misprint "∀ p* ∈ E" in (4.4) is not yet a row in `paper_registry/misprints/EkelandTemam1999.md` (which has only the "Proposition I.4.3" reference), although AGENTS.md asks for every misprint found to be listed.

## Vacuity, junk values, traps

Satisfiable (A = V, L = 0). No `toReal`; empty A or B handled by the epigraph form. No zero-argument `Prop` in the closure. Not a weak target.

Verdict: PASS
