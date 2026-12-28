# Claude audit of Lagrangian-Perturbation-Convex-LSC-Right

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Read on `main` at 46e0035d; statements unchanged at the time of recording (only generated status lines of five Lagrangian notes changed).

Rechecked on 4 December 2026; the statement is unchanged.

## Premises (source first)

Ekeland and Témam (1999), Chapter VI, §4.1, read in `literature/books/foundations/EkelandTemam1999.pdf` (printed p. 182 = PDF 197).

- Setting of §4.1: L(u, p*) is a Lagrangian function defined on A × B, A ⊂ V, B ⊂ Y*, with V, V* and Y, Y* two locally convex spaces in duality. Lagrangians of Chapter VI take real values on A × B (§VI.1, printed p. 166, where A and B are "merely two arbitrary sets").
- (4.1) Φ(u, p) = +∞ if u ∉ A; (4.2) Φ(u, p) = sup_{p* ∈ B} [⟨p, p*⟩ + L(u, p*)] for u ∈ A.
- Lemma 4.1: for all u ∈ V, p ↦ Φ(u, p) is convex and l.s.c. on Y. No hypotheses ("This lemma is obvious").

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `V : Type` with no structure | ruled (plan.md section 14, generality that costs nothing: V enters only as the index of the slice; own proof sketch below) |
| `Y` with `NormedAddCommGroup`, `NormedSpace ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas", owner's decision of 22 November 2026: normed Y with its continuous dual; named in the Fidelity "Scope" paragraph and the Statement says "real normed space") |
| `A : Set V`, `B : Set (StrongDual ℝ Y)` | source (arbitrary sets) |
| `L : V → StrongDual ℝ Y → ℝ` | typing (the book's real-valued L on A × B; values off A × B are never read by `lagrangianPerturbation`) |
| `u : V` | source |
| conclusion: real epigraph of Φ(u, ·) convex in `Y × ℝ`, and Φ(u, ·) l.s.c. on Y | source (Lemma 4.1; convexity via Proposition I.2.1) |

## Proof sketch for the generalization of V

If u ∉ A, Φ(u, ·) ≡ +∞: empty epigraph, constant, so convex and l.s.c. If u ∈ A, Φ(u, ·) is the supremum over p* ∈ B of the continuous affine maps p ↦ p*(p) + L(u, p*), so its epigraph is an intersection of closed half-spaces (all of Y × ℝ if B = ∅, where Φ ≡ -∞): closed and convex, hence convex and l.s.c. Nothing about V is used, so any type V works.

## Definitions

`lagrangianPerturbation A B L u p = if u ∈ A then ⨆ p* ∈ B, (p* p + L u p* : EReal) else ⊤` (`Spec/Convex/Lagrangian.lean`): exactly (4.1)-(4.2); the empty supremum is ⊥, the book's -∞. The `Classical` decision on `u ∈ A` is not an arbitrary choice of value.

## Source against note, note against Lean

Match. One small inconsistency in the note, not affecting fidelity: the Statement says "Let V be a type" while the Scope paragraph says V and Y are normed spaces. The Statement is the accurate one (more general).

## Vacuity, junk values, traps

No hypotheses. No `toReal`. No zero-argument `Prop` in the closure.

Verdict: PASS
