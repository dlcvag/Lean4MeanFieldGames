# Claude audit of Gagliardo-Nirenberg-Sobolev-C1

## Premises (source first)
Evans PDE 5.6.1 Thm 1 (Gagliardo-Nirenberg-Sobolev): 1 <= p < n, p* = np/(n-p). There is a constant C depending only on p and n such that ||u||_{L^{p*}(R^n)} <= C ||Du||_{L^p(R^n)} for all u in C_c^1(R^n).

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| n : N | source |  |
| p : ENNReal, hp : 1 <= p | source |  |
| hpn : p < n | source |  |
| C existential, 0 < C (quantified before u) | source | positivity is harmless: enlarge C |
| u : EuclideanSpace R (Fin n) -> R | source |  |
| ContDiff R 1 u | source |  |
| HasCompactSupport u | source |  |

## Source against note / Lean
Conclusion eLpNorm u (n p/(n-p)) vol <= ofReal C * eLpNorm (fderiv R u) p vol. ENNReal arithmetic: p < n makes n - p positive and finite, p finite, so n p/(n-p) is the real p*, no junk division. fderiv u has the operator norm (Euclidean gradient norm) matching |Du|. The constant is uniform in u and depends on n, p only (it is quantified before u, after n and p). Equivalent to Evans's theorem: C_c^1 is exactly the source's class.

## Vacuity / junk
Satisfiable. fderiv is genuine because ContDiff 1. The right side is finite by compact support and C^1. n >= 2 is forced.

## Weak targets
Whole theorem for C^1_c; the note says honestly it does not extend to W^{1,p}.

Verdict: PASS
