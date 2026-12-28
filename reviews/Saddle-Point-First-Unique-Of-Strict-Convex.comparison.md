# Fidelity comparison: Saddle-Point-First-Unique-Of-Strict-Convex

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source read: Ekeland and Témam, Chapter VI, §1, Proposition 1.5 (third sentence) and its proof, printed p. 169 (PDF p. 184), with (1.13)-(1.16) on p. 168. I opened the page images of printed pp. 168-171.

Premises: under (1.13)-(1.16), if u ↦ L(u,p) is strictly convex for every p ∈ ℬ, then 𝒜₀ (the first components of saddle points) has at most one point. The printed sentence says '𝒜 contains at most one point', and the proof ('𝒜₀ is reduced to one point') shows 𝒜₀ is meant (the whole of 𝒜 can have many points); in the page image the subscript is not legible, so this is either an OCR-level misprint or an erratum, and the proof settles the reading. The proof: for u₁ ≠ u₂ in 𝒜₀, the midpoint gives L(λu₁+(1-λ)u₂,p₁) < α, contradicting that (u₁,p₁) is a saddle point (L(u,p₁) ≥ α for all u).

## Binder table (`AnalysisBase.Convex.subsingleton_saddlePointFst_of_strictConvexOn`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `V`, `AddCommGroup`, `Module ℝ` | ruled | A real vector space instead of a reflexive Banach space (plan.md section 14 (The setting)). The argument is purely algebraic, sketch below. |
| `Z : Type`, `B : Set Z` | ruled | plan.md section 14 (The setting): no structure on Z or B is needed: B enters only through the quantifier over p. More general than the book. |
| `A : Set V` | source | The set 𝒜. Convexity is part of `StrictConvexOn`. |
| `L : V → Z → ℝ` | source |  |
| `hstrict : ∀ p ∈ B, StrictConvexOn ℝ A (L · p)` | source | Strict convexity in u for every p ∈ ℬ, as printed. `StrictConvexOn` includes convexity of A, which the book has by (1.13). |

Proof sketch that the general statement is true: let u₁ ≠ u₂ be in A₀ with witnesses p₁, p₂. By exchange, (u₂,p₁) is a saddle point, so L(u₁,p₁) ≤ L(u₂,p₁) and L(u₂,p₁) ≤ L(u₁,p₁): equal. The midpoint m is in A and strict convexity gives L(m,p₁) < ½L(u₁,p₁)+½L(u₂,p₁) = L(u₁,p₁), while the saddle property of (u₁,p₁) gives L(u₁,p₁) ≤ L(m,p₁). Contradiction.

## Constants and witnesses

Conclusion: the set A₀ = {u ∈ A | ∃ p ∈ B, saddle} is a subsingleton, i.e. at most one point. No constants. This matches the source (and does not assert existence, correctly: the note's example L(u,p)=eᵘ - e⁻ᵖ has no saddle point, which I confirm: inf_u sup_p = +∞ is not attained... in fact sup_p of -e^{-p} is 0, inf_u eᵘ = 0 not attained).

## Traps

- No junk values: no partial operation occurs.
- Vacuity: hypothesis satisfiable, e.g. L(u,p) = u² - p² on ℝ×ℝ. The conclusion is a genuine claim (not trivially true): without strictness, A₀ can be an interval.
- Restriction of class: none; only generalisation.
- Statement standing alone: A₀ is defined explicitly in the Statement; strict convexity is standard. All mathematics in LaTeX.
- Erratum: the printed '𝒜' for '𝒜₀' on p. 169 (see above).
- Mathlib restatement: no (a short direct proof using `IsSaddlePointOn.swap_left` and `StrictConvexOn`, not one or two lemmas).

Verdict: PASS

Reasons: the Lean statement is the book's third sentence of Proposition 1.5 (reading 𝒜₀, as the proof requires) under weaker structural hypotheses that I verified are sufficient.
