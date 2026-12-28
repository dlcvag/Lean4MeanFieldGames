# Claude audit of BV-Strict-Convergence-Weak-Derivatives

## Premises (source first)
Evans-Gariepy Thm 5.4 setting: u_k, v BV on open Omega with derivative (vector Radon) measures Du_k, Dv on Omega; strict convergence means u_k -> v in L^1(Omega) and |Du_k|(Omega) -> |Dv|(Omega). Conclusion: int phi . dDu_k -> int phi . dDv for continuous compactly supported vector fields phi on the whole space, tests may meet the boundary (that is exactly what strict, not weak, convergence buys). Standing: derivative measures live on Omega (extended by zero).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N, Omega open (hOmega) | source |  |
| u : N -> E -> R, v : E -> R | source |  |
| Du, Dv vector measures | source |  |
| hu : HasBVGradient Omega (u k) (Du k) (L^1, finite variation, /D/(Omega^c)=0, IBP identities incl. integrability) | source | BV-derivative definition, approved note |
| hv : HasBVGradient Omega v Dv | source |  |
| hL1 : eLpNorm (u k - v) 1 on Omega -> 0 | source |  |
| hvar : variation Omega (u k) -> variation Omega v | source |  |
| phi : E -> E, hphi continuous | source |  |
| hphic : HasCompactSupport phi | source |  |

## Source against note / Lean
Generalizes the source's smooth approximants to arbitrary strictly convergent BV sequences; true by the standard cutoff argument (weak* convergence in Omega plus mass convergence gives no loss at the boundary), using that the variation sup equals the total mass of the representing measure on open subsets (Riesz/Evans-Gariepy Thm 5.1). Conclusion: integrability of phi wrt every D_k and D plus convergence of the real pairings via innerSL. Nothing weakened, no extra hypothesis beyond the derivative-measure packaging, which is equivalent to BV(Omega).

## Vacuity / junk values
Hypotheses satisfiable (u_k = v constants on a ball with Dv = 0). Integrals: integrability is proved in the conclusion, so no junk integral supplies the limit; variations are finite from the measure hypotheses so the ENNReal limit is genuine. d=0 trivial.

## Mechanical warnings
None noted.

## Weak targets
Real weak-convergence theorem including boundary-touching tests.

Verdict: PASS
