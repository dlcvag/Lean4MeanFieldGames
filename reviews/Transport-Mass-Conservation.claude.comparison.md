# Fidelity audit (claude): Transport-Mass-Conservation

## Premises from the source
Gomes, Pimentel and Voskanyan 2016, Chapter 4, section 4.1, Proposition 4.1 (printed p. 35; read from the text): let m solve the transport equation (4.1) or the Fokker-Planck equation (4.2) on T^d x [0,T] with the initial condition (4.3) m(x,0) = m_0(x), where m_0 >= 0, integral of m_0 = 1 and everything is C^infinity (the section's standing assumptions). Then the integral over T^d of m(x,t) dx = 1 for all t >= 0. Proof: integrate the equation and use periodic integration by parts. (The transport equation is m_t + div(m b) = 0.)

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d : N, T > 0 | source | dimension and horizon |
| m and b C^1 on R^d x [0,T] (ContDiffOn 1 on univ x Icc 0 T), Z^d-periodic in x for t in [0,T] | ruled | section 14 generalization of the source's C^infinity on T^d x [0,T] to C^1; sketch: the function t -> integral over the cell of m(x,t) dx is C^1 on [0,T] with derivative the integral of the derivative of m in t (m jointly C^1 on the compact cell times [0,T], so differentiation under the integral is legitimate), which equals minus the integral over the cell of div(b m); div(b m) is the divergence of a C^1 periodic vector field, whose integral over a period cell is 0 (periodic integration by parts, or Fubini and the fundamental theorem of calculus in each coordinate); so the integral is constant in t |
| m_0 with m(x,0) = m_0(x), no sign or normalization | ruled | section 14 generalization: the source's m_0 >= 0 and integral 1 are not used by the argument; the conclusion is the conservation of the integral, which specializes to the source's integral equal to 1 when the integral of m_0 is 1 (the note says so) |
| PDE: derivWithin in time on Icc 0 T plus the sum of partialDeriv i (y -> b_i m) = 0 at all x and t in [0,T] | source | the transport equation m_t + div(m b) = 0 (derivative within [0,T], one-sided at the endpoints) |
| t in [0,T] (the conclusion) | source | for all t in [0,T] (the source says all t >= 0 for solutions on [0,infinity); here the horizon T) |

## Note against Lean
Lean: ContDiffOn 1 m (univ x Icc 0 T), periodic in x for each t in [0,T], the same for b, the PDE with derivWithin and partialDeriv i of (y -> (b (y,t)).ofLp i * m (y,t)), m(x,0) = m_0(x), and the conclusion: the integrals over euclideanCell d of m(x,t) and m_0(x) are equal. derivWithin on Icc 0 T with 0 < T is genuine (UniqueDiffOn); partialDeriv i is a genuine derivative since y -> b_i(y,t) m(y,t) is C^1 on R^d; integrands are continuous on the compact closure of the cell, hence integrable, so neither integral is a junk zero. The statement is true (see sketch above) and is the conservation law in its general form; it implies the source's statement when m_0 has integral 1 (but note that Proposition 4.1 as printed also covers the Fokker-Planck equation (4.2), which is the same statement with drift b and a Laplacian; this note covers the transport equation (4.1), plainly said in the title and Fidelity).

Verdict: PASS
