# Claude audit of Lagrangian-Saddle-Point-Iff-Primal-Dual-Optimal

Auditor: claude (Anthropic family), 4 December 2026. Note authored by antigravity. Read on `main` at 46e0035d; statements unchanged at the time of recording (only generated status lines of five Lagrangian notes changed).

## Premises (source first)

Ekeland and Témam (1999), Chapter III, read in `literature/books/foundations/EkelandTemam1999.pdf` (PDF page = printed page + 15).

- Standing setting (§III.1, printed pp. 46-47): V, V* and Y, Y* Hausdorff topological vector spaces in duality; Φ : V × Y → R̄; P is inf_u Φ(u, 0); P* is sup_{p*} -Φ*(0, p*), with Φ* the conjugate in the pairing of V × Y with V* × Y*. A solution of P is ū with Φ(ū, 0) = inf P; of P*, p̄* with -Φ*(0, p̄*) = sup P*.
- Definition 3.2 (printed p. 57): (ū, p̄*) ∈ V × Y* is a saddle point of L if L(ū, p*) ≤ L(ū, p̄*) ≤ L(u, p̄*) for all u ∈ V, p* ∈ Y*.
- Proposition 3.1 (printed p. 57): under Φ ∈ Γ0(V × Y), (i) (ū, p̄*) is a saddle point of L iff (ii) ū solves P, p̄* solves P*, and inf P = sup P*.
- Γ0 (Chapter I, §3): functions in Γ (pointwise suprema of continuous affine functions) other than the constants ±∞; equivalently convex, l.s.c., never -∞ and not identically +∞.
- No constants or witnesses.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| `V`, `Y` types with `NormedAddCommGroup`, `NormedSpace ℝ` | ruled (plan.md section 7, "Restricted statements and project lemmas", owner's decision of 22 November 2026: normed spaces with continuous duals; named in the Statement and in the Fidelity "Scope" paragraph) |
| `Φ : V × Y → EReal` | source |
| `hΦ : IsProper Φ` (never ⊥, finite somewhere) | source (part of Φ ∈ Γ0) |
| `hΦc : ConvexOn ℝ {z : Φ z < ⊤} (toReal ∘ Φ)` | source (convexity part of Φ ∈ Γ0; with properness this is equivalent to convexity of the epigraph) |
| `hΦl : LowerSemicontinuous Φ` on `V × Y` | source (l.s.c. part of Φ ∈ Γ0; for a convex function norm and weak l.s.c. agree) |
| `ubar : V`, `pstarbar : StrongDual ℝ Y` | source |
| `IsSaddlePointOn univ univ (lagrangian Φ) ubar pstarbar` | source (Definition 3.2; Mathlib's form ∀ u p*, L(ū, p*) ≤ L(u, p̄*) is equivalent to (3.13)) |
| right side: Φ(ū, 0) = ⨅ Φ(u, 0); -Φ*(coprod 0 p̄*) = ⨆ -Φ*(coprod 0 p*); ⨅ = ⨆ | source (condition (ii); `coprod 0 p*` is the functional (u, p) ↦ p*(p), that is (0, p*) ∈ V* × Y*) |

## Definitions

`IsProper` (`Spec/Convex/Basic.lean`): never ⊥ and somewhere not ⊤, the book's properness. `conjugate f p = ⨆ x, p x - f x`, the book's conjugate on the continuous dual; on `V × Y` with the product norm the dual is V* × Y*, and `coprod 0 p*` is the pair (0, p*). `lagrangian` is Definition 3.1. None depends on an arbitrary choice.

## Source against note, note against Lean

The note's Statement and the Lean match Proposition 3.1 hypothesis by hypothesis, with Γ0 unfolded into three hypotheses that together are equivalent to it. The normed restriction is named. Mathlib's `IsSaddlePointOn` is checked against `Mathlib/Order/SaddlePoint.lean`: `f a y ≤ f x b` for all x, y, which with x = ū, y = p̄* gives both halves of (3.13), and conversely chains through L(ū, p̄*).

## Vacuity, junk values, traps

`toReal` appears only on `{Φ < ⊤}` with Φ never ⊥, so it sees only finite values: no junk. Hypotheses satisfiable (Φ = 0, or Φ(u, p) = ‖u‖ + ‖p‖). Infima and suprema are in `EReal`. No zero-argument `Prop` in the closure. Not a weak target: both directions of the proposition.

Verdict: PASS
