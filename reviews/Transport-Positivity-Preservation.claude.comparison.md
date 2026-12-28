# Fidelity audit (claude, claude-audit-2): Transport-Positivity-Preservation

## Premises (from the source, before the Lean)

Gomes, Pimentel and Voskanyan 2016, Chapter 4, Section 4.1, Proposition 4.3 (printed p. 36, text read): the transport equation (4.1) m_t + div(b m) = 0 and the Fokker-Planck equation (4.2) preserve positivity: if m0 is at least 0 and m solves either, then m(x,t) is at least 0 for all (x,t) in T^d x [0,T]. The book's proof is a duality argument with the adjoint equation (4.4) and the comparison principle; the setting is smooth solutions on the torus with b smooth. "Positivity" here means nonnegativity (m0 at least 0 implies m at least 0).

## Proof (own; the note's route, minimum principle with an exponential shift)

Let c = sum of d b_i / d x_i, continuous on the compact K = [0,1]^d x [0,T] (b is C^1 and periodic), bounded by M; lambda = max(M,0) + 1 so lambda + c is at least 1. Put w = e^{-lambda t} m; by periodicity and continuity w attains its minimum over R^d x [0,T] at some (x0, t0) in K. If m were negative somewhere then w(x0,t0) is negative, so t0 is positive (m0 is at least 0). At the minimum, grad_x w = 0, so grad_x m = 0, hence the equation reduces to m_t = -c m there; and w_t at most 0 (the one-sided derivative within [0,T], also at t0 = T, since the minimum over [0,T] is at t0) gives m_t at most lambda m. Thus -c m at most lambda m, i.e. 0 at most (lambda + c) m, but (lambda + c) m is negative since lambda + c is at least 1 and m(x0,t0) is negative: a contradiction. So m is at least 0 everywhere. The statement is true as written for C^1 solutions, with no normalization and with d = 0 allowed.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number, T real with 0 less than T | source | Dimension of T^d and final time T |
| m and b of class C^1 on R^d x [0,T], Z^d-periodic in x for each t in [0,T] | source | Classical solutions on the torus (the book works with smooth m and b; C^1 is what the equation needs, the proof above uses only that) |
| m0 at least 0, m(x,0) = m0(x) | source | Nonnegative initial datum |
| the equation: the time derivative of m within [0,T] plus the sum of the coordinate partials of b_i m is 0 for all x and t in [0,T] | source | (4.1), with the derivative in time taken within [0,T] so no junk at the endpoints |
| normalization of integral of m0 equal to 1 is omitted | standing | Not needed (the note says so); omitting a hypothesis only strengthens the statement |

## Theorem verdicts

Conclusion m(x,t) at least 0 for all x and t in [0,T]. Junk values: derivWithin on [0,T] is a genuine derivative (C^1 on a set with unique differentiability); the partial derivatives of b_i m are of globally C^1 functions of x at each t; no integrals or division. Constants: none. Vacuity: m = constant at least 0 with b = 0; m = 1 + sin(2 pi (x_1 - t)) with b = e_1. Lean statement equals the challenge in Challenges.PDEBase.FokkerPlanck.ClassicalBasics (checked below if desired). Minor documentation slip: the Fidelity cites "equation (4.6)" on p. 36 for the statement; the printed statement is Proposition 4.3 itself (the display (4.6) is in Proposition 4.4); the cited proposition and page are correct.

Verdict: PASS
