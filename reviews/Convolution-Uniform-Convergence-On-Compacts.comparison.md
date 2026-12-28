# Fidelity comparison: Convolution-Uniform-Convergence-On-Compacts

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Brezis (2011), Proposition 4.21 and the definition of mollifiers, printed pp. 108-109 (PDF pp. 123-124, page images inspected), with Propositions 4.19-4.20 (printed pp. 106-107).

A sequence of mollifiers (rho_n)_{n >= 1} is any sequence on R^N with rho_n in C_c^infty(R^N), supp rho_n inside the closed ball of radius 1/n, integral of rho_n equal to 1, and rho_n >= 0. Proposition 4.21: assume f in C(R^N) (an arbitrary continuous function, not required to have compact support). Then rho_n * f converges to f uniformly on compact sets of R^N. Proof: given compact K and eps, uniform continuity of f near K gives delta with |f(x-y) - f(x)| < eps for x in K, |y| < delta; for n > 1/delta, |(rho_n * f)(x) - f(x)| <= eps. Smoothness of rho_n * f (not part of 4.21) comes from Proposition 4.20 (kernel in C_c^k, function in L^1_loc).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : N | ruled | plan.md section 14 (explicit Euclidean setting); d = 0 is trivially fine, N >= 1 in the book. |
| rho : N -> R^d -> R | typing | The sequence; indexed from 0 with radius 1/(n+1), a reindexing of Brezis's n >= 1. |
| hrho_smooth : forall n, ContDiff R top (rho n) | source | rho_n is C^infty (`top` here is the smooth class `(top : N-infinity)`, as the challenge text writes `(⊤ : ℕ∞)`, not analytic). |
| hrho_supp : forall n, tsupport (rho n) ⊆ closedBall 0 (1/(n+1)) | source | supp rho_n inside the closed ball of radius 1/n (reindexed). A closed ball is compact in finite dimension, so this also gives rho_n in C_c^infty. |
| hrho_int : forall n, integral of rho n = 1 | source | integral of rho_n = 1. Since 1 != 0, the Bochner integral cannot be the junk 0, so rho_n is integrable. |
| hrho_nonneg : forall n x, 0 <= rho n x | source | rho_n >= 0 on R^N. |
| f, hf : Continuous f | source | f in C(R^N). Exactly Brezis's hypothesis (not C_c; see the note about the Fidelity section below). |
| K, hK : IsCompact K | source | "uniformly on compact sets". |
| Conclusion 1: forall n, ContDiff R top (rho n * f) | source | Smoothness of the convolution of a C_c^infty kernel with a function in L^1_loc (continuous functions are), Proposition 4.20. Extra relative to 4.21 but printed in the book. |
| Conclusion 2: TendstoUniformlyOn (n x => (rho n * f) x) f atTop K | source | Proposition 4.21. |
| Conclusion 3: forall eps > 0, eventually in n, forall x in K, ‖(rho n * f) x - f x‖ < eps | source | The epsilon-N form of the same uniform convergence (equivalent, as in Brezis's proof). |

## Constants and witnesses

The threshold N (via `∀ᶠ n`) depends on eps, K, f and the family rho (through the moduli), not on x in K, as in the book's proof.

## Traps

- Junk integrals: `(rho n * f) x = integral of rho_n(t) f(x - t) dt` is the integral of a continuous compactly supported function, hence integrable for every x, so it is never the junk 0. The hypothesis `integral rho n = 1` forces integrability, as noted. No `eLpNorm`, `sSup`, or division.
- Vacuity: standard normalized bumps `ContDiffBump.normed` of radius 1/(n+1) satisfy every hypothesis on rho; f = any continuous function. The conclusion is non-trivial.
- Restriction: none. Brezis's hypotheses are exactly present, nothing dropped.
- Extra hypotheses: none. Generalization: none beyond the reindexing.
- Mathlib restatement: no. Mathlib has results about `ContDiffBump` convolutions but not for an arbitrary mollifier sequence; the proof is a bespoke estimate.
- Standalone Statement: the convolution rho_n * f is not defined in the Statement (standard notation); minor finding. `tsupport` is used without definition (closure of the set where the function is non-zero); a minor finding because the Statement's ball condition is then readable. Mathematics in LaTeX.
- Error in the note's Fidelity section: it says Brezis's Proposition 4.21 "assumes f in C_c(R^N)" and that the Lean is "slightly more general". That is wrong: the printed hypothesis is f in C(R^N) (page 108 image). The Lean statement is an exact match, not a generalization. This does not affect the verdict.

Verdict: PASS

Hypotheses and the uniform-convergence conclusion match Proposition 4.21 exactly (with a harmless reindexing); the added smoothness conclusion is the book's Proposition 4.20.
