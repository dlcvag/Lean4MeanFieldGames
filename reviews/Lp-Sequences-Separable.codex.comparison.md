# Fidelity comparison: Lp-Sequences-Separable

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Source read: Brezis 2011, Proposition 11.16, printed p. 358 (PDF p. 373), and adjacent Proposition 11.17. Real c, c0 and lp are separable for every 1≤p<∞. Finitely supported rational sequences are dense in c0 and lp; adding rational constant sequences gives c. The lp=∞ endpoint fails by the uncountable family of 0–1 sequences at pairwise sup-distance 1. No finite-dimensionality, measure-space or choice-dependent data are assumed.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| p | source | Proposition 11.16 and the definitions of c0,c. |
| Fact (1≤p) | source | Proposition 11.16 and the definitions of c0,c. |
| hp : p≠⊤ | source | Proposition 11.16 and the definitions of c0,c. |
| x in c0 subtype | source | Proposition 11.16 and the definitions of c0,c. |
| x in c subtype | source | Proposition 11.16 and the definitions of c0,c. |
| l in c subtype | source | Proposition 11.16 and the definitions of c0,c. |
| n in sequence limits | source | Proposition 11.16 and the definitions of c0,c. |

## Comparison and checks

Verdict: PASS

The note, production declaration and independent challenge agree. No project-defined structure or opaque predicate enters the statement. Coherence printed no warning or failure for this note. The subtypes are precisely null and convergent bounded real sequences with their inherited sup-norm topology; they are not l∞ itself. Rational finitely supported sequences prove density in lp for finite p and c0; rational constant translates prove density in c. The countable dense sets may depend on p, with no numerical constants asserted. The explicit infinity exclusion is necessary: uncountably many indicator sequences are pairwise distance one in l∞, as Fidelity explains and Proposition 11.17 confirms. p=1 is included. These spaces contain zero and many nonzero finitely supported sequences. No integral, derivative, real-valued supremum, choice-based carrier or dual representation occurs.
