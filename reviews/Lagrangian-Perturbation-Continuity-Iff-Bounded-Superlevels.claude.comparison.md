# Claude audit of Lagrangian-Perturbation-Continuity-Iff-Bounded-Superlevels

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Read on `main` at 46e0035d; statements unchanged at the time of recording (only generated status lines of five Lagrangian notes changed).

Rechecked on 4 December 2026; the statement is unchanged. (A small remark: the note's Scope paragraph says V and Y are normed, while its Statement and the Lean take V a bare type; the Statement is the more general of the two and is covered by the proof sketch below, so this is a wording inconsistency, not a fidelity defect.)

## Premises (source first)

Ekeland and Témam (1999), Chapter VI, §1 (printed p. 168) and §4.1 (printed p. 183, PDF 198), read.

- Setting of §4.1: L real-valued on A × B, locally convex spaces in duality; Φ by (4.1)-(4.2). Standing (1.13)-(1.14): A and B non-empty (closed, convex).
- Lemma 4.3: under (4.10) (B closed, convex) and (4.11) (L(u, ·) concave u.s.c. on B for u ∈ A), the following are equivalent: (4.13) ∃ u0 ∈ V with p ↦ Φ(u0, p) continuous at 0; (4.14) ∃ u0 ∈ V with {p* ∈ Y* : L(u0, p*) ≥ ρ} bounded in Y* for all ρ ∈ R.
- Continuity of an R̄-valued convex function at a point means, in the book (Chapter I, §2), finite near it; so (4.13) includes finiteness of Φ(u0, 0). L(u0, ·) is defined only for u0 ∈ A and p* ∈ B, so (4.14) reads u0 ∈ A and the set {p* ∈ B : L(u0, p*) ≥ ρ}. Remark 4.1 measures the size of p* by ‖p*‖_{Y*}, so in the normed case "bounded in Y*" is norm-bounded.
- The proof cites "Proposition I.4.3", which does not exist (row 1 of `paper_registry/misprints/EkelandTemam1999.md`).

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `V : Type` with no structure | ruled (plan.md section 14, generality that costs nothing: V is only an index set here; own proof sketch below) |
| `Y` with `NormedAddCommGroup`, `NormedSpace ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas", owner's decision of 22 November 2026: normed Y with continuous dual, weak-* as pairing topology; named in the Statement and in the Fidelity "Scope" paragraph) |
| `A : Set V`, `B : Set (StrongDual ℝ Y)` | source |
| `L : V → StrongDual ℝ Y → ℝ` | typing (values off A × B are not read) |
| `hB_ne : B.Nonempty` | standing (Chapter VI, (1.14), printed p. 168) |
| `hB_closed`: B weak-* closed | source ((4.10)) |
| `hB_conv : Convex ℝ B` | source ((4.10)) |
| `hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (L u ·)` | source ((4.11)) |
| `hL_usc : ∀ u ∈ A`, weak-* u.s.c. on B | source ((4.11)) |
| left side: ∃ u0, Φ(u0, 0) < ⊤ and `ContinuousAt (Φ u0 ·) 0` | source ((4.13), with the book's finiteness in "continuous") |
| right side: ∃ u0 ∈ A, ∀ ρ, {p* ∈ B : ρ ≤ L(u0, p*)} norm-bounded | source ((4.14), read on A × B, norm-bounded as in Remark 4.1) |

## Proof sketch for the generalization of V

Both sides only use the slices Φ(u0, ·) and L(u0, ·) for a single u0; V carries no structure in either. The left side forces u0 ∈ A (else Φ(u0, ·) ≡ ⊤). The proof for a fixed u0 ∈ A is the note's: if Φ(u0, ·) ≤ M on a ball of radius r, then for p* ∈ B with L(u0, p*) ≥ ρ, p*(p) ≤ M - ρ for ‖p‖ < r, so ‖p*‖ ≤ (M - ρ)/r; conversely bounded superlevel sets of a concave weak-* u.s.c. function on a weak-* closed convex set give L(u0, p*) ≤ M - δ‖p*‖ on B, so Φ(u0, p) ≤ M for ‖p‖ ≤ δ, and a convex function bounded above near 0 and never -∞ (B non-empty) is continuous at 0. Nothing depends on V.

## Source against note, note against Lean

Match, with the readings above stated in the note's Fidelity section (finiteness, B non-empty, the missing Proposition I.4.3). Norm-boundedness and weak-* boundedness of subsets of Y* agree when Y is complete; for an incomplete normed Y the note's Statement says "norm-bounded", which is the reading Remark 4.1 uses, and the Lean is proved in that form.

## Vacuity, junk values, traps

Satisfiable: B = {0}, A = V, L = 0, both sides true. `ContinuousAt` in `EReal` alone would be satisfied by a function ≡ ⊤ near 0; the explicit `< ⊤` excludes that. No `toReal`. No zero-argument `Prop` in the closure.

Verdict: PASS
