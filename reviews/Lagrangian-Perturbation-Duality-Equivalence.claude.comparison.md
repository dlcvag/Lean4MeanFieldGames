# Claude audit of Lagrangian-Perturbation-Duality-Equivalence

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Read on `main` at 46e0035d; statements unchanged at the time of recording (only generated status lines of five Lagrangian notes changed).

Rechecked on 4 December 2026; the statement is unchanged.

## Premises (source first)

Ekeland and Témam (1999), Chapter VI, read: §1 (printed pp. 166-168, PDF 181-183) and §4.1 (printed pp. 182-183, PDF 197-198).

- Setting of §4.1: L real-valued on A × B, A ⊂ V, B ⊂ Y*, V, V* and Y, Y* locally convex spaces in duality; Φ by (4.1)-(4.2). Topologies on Y* are those of the pairing, so "closed" and "u.s.c." on B are for σ(Y*, Y) (for convex sets and concave functions any compatible topology gives the same).
- Chapter VI, (1.13)-(1.14) (printed p. 168): "we assume henceforth" that A and B are convex, closed and non-empty (stated there for reflexive Banach spaces).
- (4.6)/(4.7): inf_{u ∈ A} sup_{p* ∈ B} L = inf_{u ∈ V} Φ(u, 0). (4.8): sup_{p* ∈ B} inf_{u ∈ A} L. (4.9): sup_{p* ∈ Y*} [-Φ*(0, p*)].
- Proposition 4.1: assume (4.10) B ⊂ Y* closed and convex; (4.11) ∀ u ∈ A, p* ↦ L(u, p*) concave and u.s.c. on B. Then (4.8) and (4.9) are the same problems, and the two dualities coincide; (4.12): -Φ*(0, p*) = inf_{u ∈ A} L(u, p*) (for p* ∈ B; outside B the dual objective must be -∞ for the problems to coincide).
- Non-emptiness is needed: with A = B = ∅, (4.8) is -∞ while Φ ≡ +∞ makes (4.9) equal +∞. So the book relies on its standing (1.13).

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `V`, `Y` with `NormedAddCommGroup`, `NormedSpace ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas", owner's decision of 22 November 2026: normed spaces with continuous duals and weak-* as the pairing topology; named in the Statement and in the Fidelity "Scope" paragraph) |
| `A : Set V`, `B : Set (StrongDual ℝ Y)` | source |
| `L : V → StrongDual ℝ Y → ℝ` | typing (values off A × B are not read) |
| `hA_ne : A.Nonempty` | standing (Chapter VI, (1.13), printed p. 168; only non-emptiness is kept, weaker than the standing assumption) |
| `hB_closed`: B is weak-* closed (`IsClosed` of its preimage in `WeakDual ℝ Y`) | source ((4.10), in σ(Y*, Y)) |
| `hB_conv : Convex ℝ B` | source ((4.10)) |
| `hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (L u ·)` | source ((4.11)) |
| `hL_usc : ∀ u ∈ A`, weak-* u.s.c. of `L u` on B | source ((4.11), in σ(Y*, Y)) |
| conclusion 1: ⨅ u, Φ(u, 0) = ⨅ u ∈ A, ⨆ p* ∈ B, L | source ((4.6) = (4.7)) |
| conclusion 2: for p* ∈ B, -Φ*(0, p*) = ⨅ u ∈ A, L(u, p*) | source ((4.12)) |
| conclusion 3: for p* ∉ B, -Φ*(0, p*) = ⊥ | source (what "problems (4.8) and (4.9) are the same" requires off B; proved in the book's proof via Chapter I biconjugation) |
| conclusion 4: ⨆ p*, -Φ*(0, p*) = ⨆ p* ∈ B, ⨅ u ∈ A, L | source ((4.8) = (4.9)) |

## Definitions

`dualObj p* = -conjugate Φ (p* ∘ snd)`: `p* ∘ snd` is the functional (u, p) ↦ p*(p), the pair (0, p*) of V* × Y*, so this is -Φ*(0, p*). `lagrangianPerturbation` is (4.1)-(4.2). `conjugate` is the book's. No arbitrary choices.

## Source against note, note against Lean

The note states the four identities and the hypotheses, and the Lean matches the note. The Fidelity section explains why weak-* (not norm) closedness and u.s.c. are the right reading: correct, since the norm topology of Y* is not a topology of the pairing when Y is not reflexive. Nothing lost from the proposition.

## Vacuity, junk values, traps

Satisfiable: A = V, B = {0}, L = 0. All infima and suprema in `EReal`, no `toReal`. No zero-argument `Prop` in the closure. Not a weak target: it is the whole proposition, with the identification of problems made explicit.

Verdict: PASS
