# Fidelity comparison: Saddle-Point-Second-Unique-Of-Strict-Concave

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source read: Ekeland and Témam, Chapter VI, §1, Proposition 1.5 (second sentence), printed p. 169 (PDF p. 184), with (1.13)-(1.16) on p. 168. I opened the page images of printed pp. 168-171.

Premises: under (1.13)-(1.16), if p ↦ L(u,p) is strictly concave for every u ∈ 𝒜, then ℬ₀ (the second components of saddle points) has at most one point. The book gives the proof only for the convex/first-variable case ('the proof is the same' by the symmetry of the roles), the second sentence being stated without separate proof.

## Binder table (`AnalysisBase.Convex.subsingleton_saddlePointSnd_of_strictConcaveOn`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `V : Type`, `A : Set V` | ruled | plan.md section 14 (The setting): no structure on V or A is needed (A enters only through quantifiers). More general than the book. |
| `Z`, `AddCommGroup`, `Module ℝ`, `B : Set Z` | ruled | A real vector space instead of a reflexive Banach space (plan.md section 14 (The setting)); the argument is algebraic. |
| `L : V → Z → ℝ` | source |  |
| `hstrict : ∀ u ∈ A, StrictConcaveOn ℝ B (L u ·)` | source | Strict concavity in p for each u ∈ 𝒜, as printed; includes convexity of B, which the book has by (1.14). |

Proof sketch that the general statement is true (symmetric to the first-variable case): let p₁ ≠ p₂ in B₀ with witnesses u₁, u₂. By exchange (Mathlib `IsSaddlePointOn.swap_left`), (u₁,p₂) is a saddle point. Then L(u₁,p₂) ≤ L(u₁,p₁) (saddle property of (u₁,p₁), y = p₂) and L(u₁,p₁) ≤ L(u₁,p₂) (saddle property of (u₁,p₂), y = p₁), so they are equal. The midpoint m ∈ B has L(u₁,m) > ½L(u₁,p₁)+½L(u₁,p₂) = L(u₁,p₁) by strict concavity, contradicting L(u₁,y) ≤ L(u₁,p₁) for all y ∈ B.

## Constants and witnesses

Conclusion: B₀ is a subsingleton. No constants. Matches the source.

## Traps

- No junk values; no partial operations.
- Vacuity: satisfiable (L(u,p) = u² - p² on ℝ×ℝ); the conclusion is non-trivial (without strictness B₀ can be an interval).
- Restriction of class: none; only generalisation.
- Statement standing alone: B₀ is defined explicitly; all mathematics in LaTeX.
- Mathlib restatement: no (short direct proof using `IsSaddlePointOn.swap_left` and `StrictConcaveOn`).

Verdict: PASS

Reasons: the Lean statement is the second sentence of Proposition 1.5 in a weaker structural setting that I checked suffices.
