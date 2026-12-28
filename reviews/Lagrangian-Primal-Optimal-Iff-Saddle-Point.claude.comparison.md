# Claude audit of Lagrangian-Primal-Optimal-Iff-Saddle-Point

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Read on `main` at 46e0035d; statements unchanged at the time of recording (only generated status lines of five Lagrangian notes changed).

## Premises (source first)

Ekeland and Témam (1999), Chapter III, read in `literature/books/foundations/EkelandTemam1999.pdf` (PDF page = printed page + 15).

- Standing setting (§III.1): V, V* and Y, Y* Hausdorff topological vector spaces in duality; Φ : V × Y → R̄.
- h(p) = inf_u Φ(u, p) (§III.2). Definition 2.2 (printed p. 51): P is stable if h(0) is finite and h is subdifferentiable at 0.
- Subdifferential (Chapter I, §5): u* ∈ ∂F(u) iff F(u) is finite and F(v) ≥ F(u) + ⟨u*, v - u⟩ for all v.
- Proposition 3.2 (printed pp. 57-58): assume Φ ∈ Γ0(V × Y) and P stable. Then ū ∈ V solves P iff there is p̄* ∈ Y* with (ū, p̄*) a saddle point of L.
- No constants; the witness p̄* may depend on ū (in the proof any p̄* solving P* works).

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `V`, `Y` types with `NormedAddCommGroup`, `NormedSpace ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas", owner's decision of 22 November 2026: normed spaces with continuous duals; named in the Statement and in the Fidelity "Scope" paragraph) |
| `Φ : V × Y → EReal` | source |
| `hΦ : IsProper Φ` | source (part of Φ ∈ Γ0) |
| `hΦc : ConvexOn ℝ {z : Φ z < ⊤} (toReal ∘ Φ)` | source (part of Φ ∈ Γ0) |
| `hΦl : LowerSemicontinuous Φ` | source (part of Φ ∈ Γ0) |
| `h_stable : (subdifferential (p ↦ ⨅ u, Φ (u, p)) 0).Nonempty` | source (Definition 2.2: the project's subdifferential requires h(0) finite, so this is exactly stability) |
| `ubar : V` | source |
| conclusion: Φ(ū, 0) = ⨅ Φ(u, 0) iff ∃ p̄*, saddle point | source |

## Definitions

`subdifferential f x = {p : f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + p (y - x) ≤ f y}` (`Spec/Convex/Basic.lean`), the book's definition with finiteness at x built in. `IsProper`, `lagrangian` and `IsSaddlePointOn` as in the companion note: they match Γ0 and Definition 3.2.

## Source against note, note against Lean

Hypotheses and conclusion match Proposition 3.2. Quantifier order: ∃ p̄* after ū, as in the book. The normed restriction is named.

## Vacuity, junk values, traps

Satisfiable: Φ(u, p) = ‖u‖ + ‖p‖ has h(p) = ‖p‖, finite at 0 with 0 ∈ ∂h(0). Stability forces inf P finite, so the equation is not vacuous at ±∞. `toReal` only on finite values. No zero-argument `Prop` in the closure.

Verdict: PASS
