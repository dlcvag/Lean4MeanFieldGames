# Fidelity comparison: Convex-Coercive-Minimizer-Exists

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Corollary 3.23, printed p. 71 (PDF p. 86; I read the page image, since the text layer garbles ≢ and the limit; printed 71 is on the page, so printed = PDF − 15). Hypotheses: E is a reflexive Banach space; A ⊂ E is nonempty, closed and convex; φ : A → (−∞, +∞] is convex and lower semicontinuous, with φ ≢ +∞ (not identically +∞), and coercive: lim φ(x) = +∞ as x ∈ A, ‖x‖ → ∞ ("no assumption if A is bounded"). Conclusion: φ attains its minimum on A, i.e. there is x₀ ∈ A with φ(x₀) = min_A φ. The proof: sublevel set Ã = {x ∈ A : φ(x) ≤ φ(a)} for a point with φ(a) < +∞ is closed, convex, bounded, hence weakly compact by Corollary 3.22; φ is weakly l.s.c. (Corollary 3.9); a weakly l.s.c. function attains its minimum on a weakly compact set.

## Binder and hypothesis table

Declaration: `AnalysisBase.FunctionalAnalysis.convex_coercive_minimizer_exists` (challenge `Challenges.AnalysisBase.FunctionalAnalysis.Kakutani`; compared with the note's signature: identical).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}`, `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]` | standing | Real normed space (Brezis works over R). |
| `[CompleteSpace E]` | source | Banach. |
| `hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)` | source | Reflexive: the canonical injection J : E → E** is onto (Brezis's definition, Section 3.5). |
| `{A : Set E}` | typing | The set. |
| `hA_closed : IsClosed A` | source | A closed. |
| `hA_conv : Convex ℝ A` | source | A convex. |
| `{φ : E → EReal}` | typing | φ defined on A in the source, extended to all of E to avoid a subtype; every other hypothesis refers only to values on A, so the values outside A are irrelevant. Codomain [−∞,+∞] restricted to (−∞,+∞] by `hφ_bot`. |
| `hφ_conv : Convex ℝ {p : E × ℝ ∣ p.1 ∈ A ∧ φ p.1 ≤ ↑p.2}` | source | φ convex on A, expressed through the epigraph. Equivalence with "φ convex (with values in (−∞,+∞]) on the convex set A": if x, y ∈ A and φ(x), φ(y) < ∞ then (x, φ x), (y, φ y) are in the epigraph, convexity of the epigraph gives φ(tx+(1−t)y) ≤ tφ(x)+(1−t)φ(y), and the combination lies in A; if one value is +∞ the inequality is trivial. Conversely a convex φ on convex A has this epigraph convex. |
| `hφ_lsc : LowerSemicontinuousOn φ A` | source | φ l.s.c. as a function on A (Mathlib's relative l.s.c. on A, matching the subspace topology on A). |
| `hφ_bot : ∀ x ∈ A, φ x ≠ ⊥` | source | Codomain (−∞, +∞]. |
| `hφ_proper : ∃ a ∈ A, φ a ≠ ⊤` | source | φ ≢ +∞ on A. It also gives A ≠ ∅, so the book's "nonempty" hypothesis is implied (A is nonempty because a ∈ A). |
| `hφ_coerc : Tendsto φ (𝓟 A ⊓ cobounded E) (𝓝 ⊤)` | source | The coercivity (5): the filter 𝓟 A ⊓ cobounded E is "x ∈ A and ‖x‖ → ∞". When A is bounded the filter is ⊥ and the hypothesis is automatic, matching "no assumption if A is bounded". |
| conclusion `∃ x₀ ∈ A, IsMinOn φ A x₀` | source | x₀ ∈ A with φ(x₀) ≤ φ(x) for all x ∈ A, i.e. min_A φ attained. |

## Constants and witnesses

The witness is the point x₀. No constants appear. As in the source, x₀ depends on A and φ and is not claimed unique.

## Traps

- Junk values: EReal arithmetic is not used; only order and order-topology limits at ⊤. φ x = ⊥ is excluded on A by hφ_bot, so no −∞ values can create a fake minimizer; φ x = ⊤ is allowed, as in the source. `IsMinOn φ A x₀` compares values in EReal, so a minimizer must have φ(x₀) ≤ φ(a) < ⊤, i.e. a finite value; the conclusion is not satisfied by a ⊤ point when finite points exist. Does not arise as a defect.
- Vacuity: hypotheses are satisfiable (E = R, A = R, φ(x) = x²; also A bounded, with the coercivity vacuous by design). The conclusion is non-trivial.
- Wrong topology: l.s.c. is in the norm topology as in the source (the weak l.s.c. is derived in the proof); the cobounded filter is the norm one.
- Coercivity in the unbounded case: `Tendsto φ _ (𝓝 ⊤)` along 𝓟 A ⊓ cobounded E says: for each M < ⊤ there is R with φ(x) > M for x ∈ A, ‖x‖ > R. That is exactly lim_{x ∈ A, ‖x‖→∞} φ(x) = +∞.
- Restriction of the source's class: none. E, A, φ are as general as in the source (A nonempty is implied; the source hypothesis has no additional boundedness, completeness beyond Banach, separability etc.). The Lean also does not assume A bounded or φ proper beyond the source.
- Standalone Statement: it defines the epigraph set explicitly, the extended-real values, coercivity in words ("as ‖x‖ → ∞ with x ∈ A"). The filter notation 𝒫(A) there means the principal filter of A (not the power set); the parenthetical gloss makes the meaning clear, a minor finding. Reflexive is not defined in the Statement but is standard; the Lean's definition (J surjective) is the book's.
- `restates_mathlib`: no. The proof uses the project's `closed_convex_bounded_weakly_compact` and weak lower semicontinuity of closed convex sublevel sets; Mathlib has no theorem of this form.

Verdict: PASS

Hypotheses and conclusion match Corollary 3.23 (read from the page image); the epigraph encoding of convexity, the relative l.s.c. and the filter encoding of coercivity are equivalent to the source's, with the equivalences justified above; every row is classified source, standing, typing or ruled.
