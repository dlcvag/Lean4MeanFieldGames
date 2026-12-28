# Audit of Torus-Fourier-Coefficient-Weak-Derivative (claude)

## Premises from the source (Evans, PDE, 2nd ed., Sec. 5.8.5, proof of Thm 8, formula (21), printed p. 298)
Fourier transform of a derivative: (u_{x_j})^(y) = i y_j u^(y) (Evans convention) for the whole-space Fourier transform. There is no printed torus statement; the torus Fourier-series version with e^{-2 pi i k.x} giving the factor 2 pi i k_j is the project's analogue, as the note says (a project lemma, plan.md sec. 7, 22 Nov 2026). Proof sketch below.

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| d : N | typing | dimension (d = 0: no coordinate to quantify over) |
| p, Fact (1 <= p) (ENNReal, includes infinity) | ruled | project analogue; for the torus (mass one) every L^p element is integrable, so every p in [1, infinity] works (decided by the owner, plan.md section 7 / section 14) |
| u : W1p d p | ruled | project analogue; element of the approved definition Torus-Sobolev-Space (graph of (u, weak gradient)) (decided by the owner, plan.md section 7 / section 14) |
| i : Fin d, k : Fin d -> Z | ruled | project analogue; coordinate and frequency (decided by the owner, plan.md section 7 / section 14) |

## Proof sketch (the statement is true as written)
The weak derivative g_i of u satisfies int g_i phi = - int u d_i phi for smooth periodic phi. Take phi(x) = cos(2 pi k.x) and sin(2 pi k.x) (smooth, periodic, bounded); d_i exp(-2 pi i k.x) = -2 pi i k_i exp(-2 pi i k.x). Hence int g_i e^{-2 pi i k.x} = 2 pi i k_i int u e^{-2 pi i k.x}, i.e. ĝ_i(k) = 2 pi i k_i û(k). With Mathlib's mFourierCoeff f k = int mFourier(-k) x • f x d(Haar) (e^{-2 pi i k.x}) this is the Lean formula; the value and gradient are the a.e. classes of the project's approved definition; the Haar measure has mass one so the integrals are genuine for p >= 1.

## Vacuity / junk values
Satisfiable (u = 0, or u = e^{2 pi i x}-type real trigs). Integrability holds so no Bochner default 0 enters. Real-valued f coerced to C.

## Mechanical warnings
None.

Verdict: PASS
