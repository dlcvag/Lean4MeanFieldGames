# Audit of Torus-H1-Fourier-Characterization (claude)

## Premises from the source (Evans, PDE, 2nd ed., Sec. 5.8.5, Thm 8(i), printed p. 297)
u in L^2(R^n) belongs to H^k(R^n) iff (1+|y|^k) û in L^2 (whole-space Fourier transform). The torus first-order analogue with Fourier series has no printed statement; the note says it is a periodic adaptation (project analogue, plan.md sec. 7, 22 Nov 2026), so I check the mathematics.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | typing | dimension (d = 0 allowed: the weighted sequence is 0, the gradient tuple empty) |
| u : Lp R 2 (torusMeasure d) | ruled | project analogue of u in L^2: real-valued L^2 class on the normalized-Haar torus (Torus-Measure, approved) (decided by the owner, plan.md section 7 / section 14) |

## Statement check
(exists v : W1p d 2, value v = u) iff Summable (k -> (sum_i k_i^2) ||û(k)||^2), with û(k) = mFourierCoeff of u (real coerced to C) = int u e^{-2 pi i k.x}. This is the first-order periodic version: H^1 iff sum |k|^2 |û(k)|^2 < infty (the unweighted part is automatic by Parseval since u is L^2; the weight 1 + |k|^2 and |k|^2 give the same condition together with Parseval). The note states this.
Proof check: forward: weak derivative g_i in L^2; by the Fourier coefficient identity (Torus-Fourier-Coefficient-Weak-Derivative) ĝ_i(k) = 2 pi i k_i û(k), and Parseval for g_i gives sum k_i^2 |û(k)|^2 = ||g_i||^2/(4 pi^2) < infty, summing over i. Converse: the sequences 2 pi i k_i û(k) are in l^2, so are Fourier coefficients of L^2 functions h_i; weak derivative identity follows by Parseval against smooth periodic tests (coefficient of a smooth test decays, pairing is the l^2 inner product); h_i real since u real (coefficients satisfy the conjugate symmetry), giving a Sobolev graph element with value u. True.
Junk values: Summable is stated explicitly (no default infinite sum); Fourier coefficients are genuine integrals since L^2 ⊂ L^1 on a probability space; the weight is a finite real sum.

## Note against source
Existence of a graph element whose value class equals u, as stated; the note says it does not assert equality of norms. Nothing lost relative to an iff of membership.

## Vacuity
Both sides satisfiable (u = 0, true on each side).

## Mechanical warnings
None.

Verdict: PASS
