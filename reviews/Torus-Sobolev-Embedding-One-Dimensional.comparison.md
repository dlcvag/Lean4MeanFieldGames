# Fidelity comparison: Torus-Sobolev-Embedding-One-Dimensional

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: nothing in the Statement or the Lean; the constant still may depend on p, and the Fidelity section does not mention it. The earlier objection still stands.

## Source premises (reconstructed before reading the Lean)

Brezis, Theorem 8.8, printed p. 212 (PDF 227, read; offset 15 confirmed), with the statement continuing on p. 213: there is a constant C, depending only on the length of I (possibly infinite), such that norm u in L^infinity(I) <= C norm u in W^{1,p}(I) for every u in W^{1,p}(I) and every 1 <= p <= infinity. The constant is chosen before p: it does not depend on p (the proof's constant for C^1_c(R) is universal). No torus statement is printed.

## Binder table (torus_sobolev_embedding_dim_one)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| p : ENNReal and Fact (1 <= p), bound before the existential C | excess | The Lean order is for all p there is C, so C may depend on p. Theorem 8.8 is there is C for all p: C independent of p. The Lean (and the printed Statement, "Let 1 <= p <= infinity. There exists a constant C") is weaker than the source in the order of quantifiers, and weaker than the note's own motivation ("uniform essential boundedness across all exponents"). The note does not say so. |
| range 1 <= p <= infinity | source | The full range, p = infinity included. |
| existence of C > 0 | source | A constant. |
| for all u in W1p 1 p | source | u in W^{1,p}(T^1) (graph of weak derivative on the normalized circle). |
| MemLp (value u) top (torusMeasure 1) | source | u in L^infinity; MemLp carries measurability, so the essential supremum is genuine. |
| eLpNorm (value u) top <= ofReal C * ofReal (norm u) | source | The inequality, with the max norm of the linked Torus-Sobolev-Space note. |

## Truth of the uniform statement (own sketch)

For smooth periodic phi on the probability space T^1 with mean m, abs (phi x - m) <= integral of abs phi', so the sup norm of phi is <= norm phi in L^1 + norm phi' in L^1 <= norm phi in L^p + norm phi' in L^p <= 2 max-norm, for every p >= 1, by Holder on a probability space. Extend by density (as in the note's proof). So C = 2 works for all p, and the uniform statement is true and cheap.

## Traps

- Junk values: none (MemLp asserted). Vacuity: none. Mathlib restatement: no.
- Source status: no source prints the torus form; "Adapted to T^1" in the Fidelity section is a transfer from an interval to the circle. The note is not tagged `project-lemma`.

Verdict: FAIL

Reasons: (1) the constant may depend on p, whereas Theorem 8.8's constant does not, and the note neither says so nor explains the weaker order of quantifiers; (2) the torus form is not printed, and the note is neither tagged `project-lemma` nor plain about it. Smallest fix: bind p after the existential in the challenge and the Lean (there is C > 0 such that for every p with Fact (1 <= p) and every u ...), and add the tag with a sentence that the torus statement is derived from Theorem 8.8. Alternatively keep the weaker statement but write in Fidelity that Brezis's constant is independent of p and this note proves only a p-dependent constant (a stepping stone, then also needing the tag).
