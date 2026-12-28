# Fidelity comparison: Convex-Boundary-Supporting-Hyperplane

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the Lean

Source read: Ekeland and Témam, *Convex Analysis and Variational Problems*, Chapter I, §1.2, Corollary I.1.3, printed p. 5 (PDF p. 20), with the definition of "supporting hyperplane / supporting point" on the same page and the t.v.s. conventions on p. 4 (PDF p. 19). Setting: V is a real topological vector space (Cor. 1.1 and 1.3 are stated for a real t.v.s., Cor. 1.2 and 1.4 for a locally convex space). The set 𝒜 is convex with non-empty interior. Conclusion: every boundary point of 𝒜 is a supporting point. A supporting point is, by the printed definition, a point u of 𝒜 lying on a closed affine hyperplane ℋ such that 𝒜 lies in one of the two closed half-spaces of ℋ. A closed affine hyperplane is {ℓ = α} with ℓ a non-zero continuous linear form. Nothing is said about closedness of 𝒜 and nothing about the case u not in 𝒜; the book says "boundary point" and the definition of supporting point forces u in 𝒜, so the book tacitly takes u in 𝒜 minus int 𝒜.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E, `NormedAddCommGroup E`, `NormedSpace ℝ E` | ruled | The book works in a real t.v.s.; the project's default setting for functional analysis is normed spaces (plan.md section 14, table row "Functional analysis"). This is a restriction of the class, flagged for the parent (no t.v.s. ruling exists in `SPEC_CHANGES.md`, only the section 14 default). |
| A : Set E | typing | The convex set. |
| hA : Convex ℝ A | source | 𝒜 convex. |
| hint : (interior A).Nonempty | source | Non-empty interior. |
| u : E | typing | The point. |
| hu : u ∈ frontier A | ruled | Source: boundary point, tacitly in 𝒜. Lean allows any point of the closure minus the interior, so it is a generalization (u need not lie in A). Section 14 "most general version"; my proof sketch below shows it is true. When u ∈ A the Lean conclusion is exactly the book's supporting point. |
| p : StrongDual ℝ E, p ≠ 0 | source | A non-zero continuous linear form defines the closed hyperplane {p = p u}. |
| ∀ y ∈ A, p y ≤ p u | source | 𝒜 lies in a closed half-space of the hyperplane through u. |
| sSup (p '' A) = p u | ruled | plan.md section 14 (The setting): part of the generalization to boundary points u ∉ A (see the row for `hu`), not printed; my proof sketch below shows it is true. Needed to say that the hyperplane touches 𝒜 when u ∉ A; for u ∈ A it is automatic. Implied by the first two conditions plus u in closure of A. |

## Constants and witnesses

The conclusion only asserts existence of p; no constants. Matches the source (existence of a hyperplane).

## My proof sketch of the generalized statement

Let u be in closure(A) minus int(A). int(A) is open, convex, non-empty and does not contain u. Hahn–Banach (open set against a point) gives a non-zero continuous p with p(y) ≤ p(u) on int(A). For convex A with non-empty interior, A is contained in closure(int A), so by continuity p(y) ≤ p(u) on A. Since u is in the closure of A and p is continuous, p(u) is a limit of values p(a_n) ≤ sup p(A), so sup ≥ p(u); with the other inequality, sup = p(u). The sup is of a non-empty set bounded above, so no junk value. This is true for every normed space.

## Traps

- Junk values: `sSup` of a set of reals. The set is non-empty (non-empty interior) and bounded above by p u, so the value is genuine. No `fderiv`, integrals or division.
- Vacuity: hypotheses satisfiable (a disc in the plane); conclusion non-trivial because p ≠ 0.
- Statement standing alone: the printed Statement defines everything; "boundary point" is standard. The Statement is true as printed (the case u not in A, e.g. A = (0,1), u = 0, is correct: p(y) = -y works and sup p(A) = 0).
- Mathlib restatement: the proof is Hahn–Banach separation (project lemma `geometric_hahn_banach_of_nonempty_interior_point`) plus a short closure argument; not a one-line Mathlib restatement. No `restates_mathlib` needed.

Verdict: PASS

Reasons: every hypothesis of Corollary I.1.3 is present; the Lean is the corollary for normed spaces, with the harmless and true extension to boundary points outside A, and the extra clause sSup = p u. The normed-space restriction is covered by the section 14 default setting; the parent should confirm that reading, since the source is stated for a real t.v.s.
