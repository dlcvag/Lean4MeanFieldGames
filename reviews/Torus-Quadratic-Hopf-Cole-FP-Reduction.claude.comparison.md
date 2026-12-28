# Fidelity audit (claude, claude-audit-2): Torus-Quadratic-Hopf-Cole-FP-Reduction

## Premises (from the source, before the Lean)

Gomes, Pimentel and Voskanyan 2016, Section 2.2 "The Hopf-Cole transform" (printed p. 16, text read). For P in R^d consider (2.4): -Delta u + |P + Du|^2/2 + V(x) = ln m, -Delta m - div((P + Du) m) = 0. Define m by (2.5) m = e^{(v-u)/2}, where u and v solve (2.6): -Delta u + |P + Du|^2/2 + V = (v-u)/2 and Delta v + |P + Dv|^2/2 + V = (v-u)/2. "By a direct computation" m solves (2.7): -Delta m - div((P + Du) m) = 0. (The source's (2.4) as printed here has no ergodic constant and no normalization; the note's Fidelity says the source includes an ergodic constant H-bar in (2.4) and normalizes m, which is not what the printed (2.4) shows; the Lean statement has no constant and no normalization, which is what the printed text states. This is a documentation slip, not a difference in the statement.) The setting is the torus, so u, v are periodic and smooth enough for the computation.

## Own verification of the computation

With w = (v-u)/2, A = P + Dv, B = P + Du: Dm = m Dw, Dw = (A - B)/2, Delta m = m (Delta w + |Dw|^2), div(m B) = m (Dw.B + Delta u). Hence Delta m + div(m B) = m [ (Delta v + Delta u)/2 + |A|^2/4 - |B|^2/4 ]. Subtracting the two equations of (2.6) gives Delta u + Delta v + |A|^2/2 - |B|^2/2 = 0, so the bracket vanishes and -Delta m - div(m (P + Du)) = 0. The Hamilton-Jacobi equation of (2.4) is the first equation of (2.6) because ln m = w. Only C^2 regularity of u and v is used (m is C^2, grad u, grad v are C^1). The statement is true as written.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number (d at least 0), P in R^d, V a function on R^d | source | The dimension of the torus, the drift P, the potential V (no regularity of V is needed: V cancels pointwise) |
| u, v C^2 (ContDiff 2) and Z^d-periodic | source | u and v solve (2.6) as periodic functions on the torus; C^2 is what the equations require |
| hu_eq, hv_eq: the system (2.6) for every x in R^d | source | (2.6) |
| m = exp((v - u)/2) | source | (2.5) |
| conclusions: m is C^2, periodic, positive; the Hamilton-Jacobi equation with ln m; the Fokker-Planck equation | source | (2.4) and (2.7); positivity and regularity are what make ln m and the divergence classical |

## Theorem verdicts

Laplacian is written as the trace of the derivative of the gradient and divergence as the trace of the derivative of the vector field; for C^2 u, v and C^2 m these are the classical operators everywhere (gradient u and gradient v are C^1, m is C^2, so the fderiv terms are genuine). ln m is evaluated on positive numbers. No integrals, no division beyond 2. Viscosity is 1, as in the source. Constants: none. Vacuity: u = v = 0, P = 0, V = 0 satisfy the hypotheses and give m = 1. d = 0 holds trivially. The statement equals the challenge in Challenges.MFG.LinearQuadratic.TorusQuadratic.

Verdict: PASS
