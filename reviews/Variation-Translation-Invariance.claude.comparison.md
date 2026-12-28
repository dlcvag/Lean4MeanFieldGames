# Claude audit of Variation-Translation-Invariance

## Premises (source first)
Evans-Gariepy Def 5.1(i): variation as sup over C^1_c(Omega; R^n), |phi|<=1 of int u div phi; Omega open (p.193). Translation: phi |-> phi(.-h) maps unit C^1_c fields of Omega-h to those of Omega with pairings equal by translation invariance of Lebesgue measure; reflection: phi |-> -phi(-.) transfers fields on -Omega to Omega with div -phi(-y) = (div phi)(-y)... pairings equal by x -> -x invariance. So V_{Omega-h}(u(.+h)) = V_Omega(u) and V_{-Omega}(u(-.)) = V_Omega(u). Quantification: all u, all h, Omega open.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | source |  |
| Omega open | source | open-set convention p.193 |
| u : E d -> R (no regularity) | source |  |
| h : E d | source |  |

## Source against note / Lean
Sets: preimage under x |-> x+h is {x : x+h in Omega} = Omega - h, and preimage under negation is -Omega: correct. Both equalities stated, in ENNReal. No additional hypothesis; the statement is stronger than the source (holds for arbitrary u including non-integrable, since the same transport identifies the Lean integrals including the junk-zero case, as the change of variables for Bochner integrals holds unconditionally for measure-preserving equivalences). My own check: the sup index sets are in bijection with pairings equal term by term, so the equality is true for every u.

## Vacuity / junk
Junk integral value zero for nonintegrable pairings is preserved by measure-preserving homeomorphisms, so it causes no mismatch; the note states this convention explicitly. Statement not vacuous (e.g. u indicator of a ball).

## Weak targets
Both invariances given in one statement.

Verdict: PASS
