# Claude audit of BV-Local-Compactness

## Premises (from Evans-Gariepy Thm 5.5 / Def 5.1, before reading Lean)
Omega open in R^d; u_k in BV(Omega) (L^1 plus finite divergence supremum over C^1_c unit fields) with sup_k(||u_k||_1 + V(u_k)) finite. Conclusion: a subsequence converges in L^1(K) for every compact K in Omega (the source's L^1_loc compactness, localized from a Lipschitz bounded domain), to a limit in BV(Omega), with lower semicontinuity V(v) <= liminf V(u_phi(k)). One v, one phi for all K.

## Binder table
| Binder or hypothesis | Classification |
|---|---|
| d : N | source |
| Omega : Set (E d) | source |
| hOmega : IsOpen Omega | source |
| u : N -> E d -> R | source |
| hu : forall k, MemBV Omega (u k) | source |
| hbound : sup_k (eLpNorm + variation) < top | source |
| MemBV fields (L^1 integrability, variation < top; unit C^1 fields with compact support in Omega) | source |

## Source against note / note against Lean
Omega is generalized from bounded Lipschitz to arbitrary open, with convergence only on compacts; the global bound keeps the statement true (cutoff + Kolmogorov-Riesz, Fatou/lsc). Conclusion matches: exists v, strictly monotone phi, MemBV v, L^1(K) convergence for compact K in Omega, lsc inequality with liminf in ENNReal. No weakening; hypotheses are exactly the source's. Strengthening of locality only (weaker conclusion than the source domain-wide claim is the intended localization, stated honestly in the note).

## Vacuity / junk values
Hypotheses satisfiable (zero sequence, constants on balls; Examples cited). Integrals are controlled by explicit L^1 in MemBV; eLpNorm is ENNReal so no junk. Variation truncates at zero, harmless per the approved definition note. d=0 and empty Omega are fine. Convergence in ENNReal with finite norms is genuine convergence.

## Mechanical warnings
No Prop-with-no-arguments in the statement closure observed.

## Weak targets
Not a lemma in disguise: the full compactness plus lsc and global BV of limit.

Verdict: PASS
