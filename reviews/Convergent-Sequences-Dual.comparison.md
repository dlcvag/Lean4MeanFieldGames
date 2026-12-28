# Fidelity comparison: Convergent-Sequences-Dual

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Proposition 11.20, printed p. 359 (PDF p. 374; printed 359 visible on the page, so printed = PDF − 15). Setting: Section 11.3, real sequence spaces; c is the space of convergent real sequences with the ℓ^∞ norm (a closed subspace of ℓ^∞); c' is its dual. Statement: for every φ in c' there is a unique pair (u, λ) in ℓ¹ × R with φ(x) = Σ_{k≥1} u_k x_k + λ lim_{k→∞} x_k for all x in c, and moreover ‖u‖₁ + |λ| = ‖φ‖_{c'}. (Sequences are indexed from 1 in the book; indexing from 0 is a harmless shift.) Proposition 11.19, just before it, gives the analogous representation for c₀.

## Binder and hypothesis table

Declaration: `AnalysisBase.FunctionalAnalysis.convergentSequences_strongDual_representation` (challenge `Challenges.AnalysisBase.FunctionalAnalysis.SequenceDuals`; compared with the note's signature: identical).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `C : Submodule ℝ ↥(lp (fun _ : ℕ => ℝ) ⊤)` | typing | Names the subspace c of ℓ^∞(N, R). |
| `hC : ∀ x, x ∈ C ↔ ∃ l, Tendsto (fun n => x n) atTop (𝓝 l)` | source | This pins C to be exactly the convergent sequences, which is the source's c. It determines C uniquely, so it is a definition of C rather than an assumption on top of the source. It is satisfiable (the submodule of convergent sequences satisfies it). |
| `φ : StrongDual ℝ ↥C` | source | φ in c', a continuous linear functional on c with the sub-norm of ℓ^∞. |
| conclusion `∃ u : lp ℝ 1, ∃ l₀ : ℝ` | source | (u, λ) in ℓ¹ × R; l₀ is the book's λ. |
| `∀ (x : C) (l : ℝ), Tendsto x l → φ x = (∑' k, u k * x k) + l₀ * l` | source | The representation formula, with `l` the limit of x (it is unique when it exists). |
| `‖u‖ + ∣l₀∣ = ‖φ‖` | source | The norm identity ‖u‖₁ + \|λ\| = ‖φ‖. |
| uniqueness clause: `∀ u' l₀', (∀ x l, Tendsto x l → φ x = ∑' u' k * x k + l₀' * l) → u' = u ∧ l₀' = l₀` | source | Uniqueness of the pair. |

## Constants and witnesses

The witnesses are u and l₀, depending on φ only. The identity ‖u‖ + |l₀| = ‖φ‖ is an equality with no free constant. This matches the source.

## Traps

- Junk `∑'`: `tsum` is 0 for a non-summable family. Here u is in ℓ¹ and x is bounded (x in ℓ^∞), so k ↦ u k * x k is absolutely summable (|u_k x_k| ≤ ‖x‖_∞ |u_k|). So the sum is a true series sum in the representation clause and in the uniqueness clause (u' is also in ℓ¹ by its type). The junk-value trap does not arise.
- Norms: `‖u‖` is the norm of `lp (fun _ => ℝ) 1`, which is Σ|u_k|, and `‖φ‖` is the operator norm on `StrongDual ℝ C` with C carrying the subtype norm from ℓ^∞ (the sup norm), as in the book.
- Limits: the formula quantifies over all l with x_n → l, which for convergent x forces l = lim x. For x in C such an l exists by hC. Hence the Lean formula is the book's φ(x) = Σ u_k x_k + λ lim x_k.
- Vacuity: hypotheses are satisfiable (C = the convergent sequences, φ any functional, e.g. φ = lim). The conclusion is nontrivial (it identifies c' with ℓ¹ ⊕₁ R isometrically).
- Wrong topology/space: C ⊆ ℓ^∞ with the sup norm; no weak topology involved. The dual is the norm dual; no (ℓ^∞)* = ℓ¹ confusion arises (the representation is for c', where it is true).
- Restriction of the source's class: none. φ is an arbitrary element of c', scalars real, ℓ¹ ⊂ sequences indexed by N.
- Standalone Statement: it defines C explicitly (x ∈ C iff x_n → l for some l), ℓ^∞, ℓ¹, φ, and the formula, including the sum from k = 0; no undefined symbol.
- `restates_mathlib`: no (about 600 lines of project proof; no Mathlib theorem for c').

Verdict: PASS

Proposition 11.20 is reproduced with existence, uniqueness and the norm identity; the tsum is over an absolutely summable family, hC determines C uniquely, and every row is classified source, standing, typing or ruled.
