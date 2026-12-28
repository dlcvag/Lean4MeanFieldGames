# Claude audit of Variation-Monotone-Domain

## Premises (source first)
Evans-Gariepy Def 5.1(i) (p.194) with the open-set convention (p.193): variation of f in L^1 on an open set U is the sup of int f div phi over C^1_c(U;R^n) fields with |phi|<=1. Not a numbered theorem; monotonicity in the domain is immediate: a field compactly supported in Omega' (open, inside Omega) is admissible on Omega and its pairing is unchanged. Quantification: Omega' subset Omega open, u in L^1(Omega) (the definition's setting), conclusion in [0,infinity].

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N | source |  |
| Omega' open | source | open-set convention p.193 |
| Omega open | source | open-set convention p.193 |
| Omega' subset Omega | source |  |
| u : E d -> R | source |  |
| hu : IntegrableOn u Omega | standing | Def 5.1 takes functions in L^1 of the domain |

## Source against note / Lean
Conclusion variation Omega' u <= variation Omega u in ENNReal matches; infinity allowed and handled since the order is on [0,infty]. The hypothesis hu is not needed for the proof but it is the setting of the definition, and the statement is a (true) consequence of the definition; it makes every pairing a genuine integral so no junk zero enters. Nothing weakened relative to the source's L^1 setting; the note openly discloses that integrability is unused.

## Vacuity / junk
Hypotheses satisfiable (empty Omega', any integrable u). Pairings over Omega' and Omega agree since div phi vanishes off tsupport phi in Omega'; with hu they are genuine integrals.

## Weak targets
Complete statement of the localization inequality.

Verdict: PASS
