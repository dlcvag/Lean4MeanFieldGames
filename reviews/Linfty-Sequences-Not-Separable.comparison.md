# Fidelity comparison: Linfty-Sequences-Not-Separable

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis (2011), Proposition 11.17, printed p. 358 (PDF 373; text layer, confirmed). I read the page. Setting (Section 11.3): $\ell^p$ is the space of real sequences $x = (x_k)_{k \ge 1}$ with the usual norm; $\ell^\infty$ is the space of bounded real sequences with the sup norm. Statement: $\ell^\infty$ is not separable. No hypotheses. The book's proof: for a countable set $A = \{a^k\}$ it builds a bounded sequence $b$ with $|b_k - a^k_k| \ge 1$, so $\|b - a^k\|_\infty \ge 1$ for all $k$.

## Binder table

The Lean statement has no binders: `¬ SeparableSpace (lp (fun _ : ℕ => ℝ) ∞)`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| index set `ℕ` (from 0) | typing | Book indexes from 1; shifting the index set changes nothing. |
| `lp (fun _ => ℝ) ∞` | source | `lp` with exponent `∞` is the space of bounded real sequences with norm $\sup_n \vert x_n\vert $ (Mathlib `lp.norm_apply_le_norm` was used in the proof, confirming the sup norm); this is the book's $\ell^\infty$. |
| `SeparableSpace` | source | Topological separability for the norm topology of the normed space `lp`; the book means density of a countable set in the norm topology. |
| negation `¬` | source | "is not separable". |

Constants and witnesses: none.

## Traps

- Junk values: none arise; no `∫`, `eLpNorm`, division or `sSup` appears in the statement. The norm on `lp … ∞` is defined (Mathlib) as an `iSup` over a bounded range, which is the sup norm for elements of the subtype, so no junk.
- Vacuity: no hypotheses; the statement is a true negative claim about a nontrivial space.
- Class restriction: none. The real case is the book's.
- Statement stands alone: yes ("real Banach space $\ell^\infty(\mathbb{N})$ of bounded real sequences with the supremum norm is not separable"; separability is standard).
- Mathlib restatement: no (the proof is a direct diagonal argument; I found no Mathlib theorem that $\ell^\infty$ is non-separable).
- Fidelity section: accurate (Proposition 11.17, printed p. 358). The note's proof idea differs cosmetically from the book's (sign of the diagonal instead of $a + 1$ or $0$) but is correct: $|b_n - a_n(n)| \ge 1$ whichever sign $a_n(n)$ has.

Verdict: PASS

An exact transcription of Proposition 11.17.
