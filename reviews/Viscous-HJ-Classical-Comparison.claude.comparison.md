# Fidelity audit (claude, claude-audit-2): Viscous-HJ-Classical-Comparison

## Premises (from the source, before the Lean)

Gomes, Pimentel and Voskanyan 2016, Chapter 3, Section 3.1, Proposition 3.1 (printed p. 19, text read): u : T^d x [0,T] to R with -u_t + H(x,Du) - Delta u at least 0 in T^d x [0,T) (classical supersolution (3.3)), v with -v_t + H(x,Dv) - Delta v at most 0 (classical subsolution (3.4)), and u at least v at t = T; then u is at least v in T^d x [0,T). Proof: put u_delta = u + (a small multiple of t) so the inequality becomes strict, take a minimum point (x_delta, t_delta) of u_delta - v on T^d x [0,T); at it Du_delta = Dv, Delta(u_delta - v) is at least 0 and the time derivative has the sign that makes the left side of the strict inequality nonpositive, a contradiction unless the minimum is attained at T; then let delta tend to 0. Functions are classical (smooth enough) on the torus.

## Own verification under the Lean hypotheses (generalization to epsilon at least 0 and arbitrary H)

Take the strict version u_delta = u - delta t, so -(u_delta)_t + H(x, Du_delta) - epsilon Delta u_delta is at least delta greater than 0. Let w = u_delta - v, continuous on R^d x [0,T], periodic in x for each t, so on the compact [0,1]^d x [0,T] (and hence everywhere) it attains its minimum at some (x_d, t_d). If t_d is less than T: w is twice differentiable in x at t_d (C^2 for t in [0,T)) and w(., t_d) has a minimum at x_d, so D w = 0, i.e. Du_delta = Dv, whence H(x_d, Du_delta) = H(x_d, Dv) (H is just a function of (x,p)), and Delta w is at least 0 so -epsilon Delta w is at most 0 (epsilon at least 0); in time, t_d in (0,T) gives w_t = 0 and t_d = 0 gives the right derivative w_t at least 0 (derivative within [0,T)), so -w_t is at most 0. Subtracting the sub- from the supersolution inequality at this point gives -w_t + 0 - epsilon Delta w at least delta, but the left side is at most 0: contradiction. Hence the minimum is at t_d = T, where w is at least u_delta(T) - v(T) at least -delta T; letting delta tend to 0 gives u at least v on R^d x [0,T]. So the statement holds for every epsilon at least 0 and every function H, in particular with H autonomous and epsilon = 1 it is the source's proposition. The conclusion at t = T is the hypothesis.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| d natural number, T positive | source | T^d and the horizon |
| epsilon real, 0 at most epsilon | ruled | Source has Delta with coefficient 1; epsilon at least 0 includes the first-order case; harmless generalization of a parameter, section 14, proof above |
| H : R^d to R^d to R arbitrary, no regularity | source | H(x, Du) of (3.3)-(3.4); the source places no hypothesis on H in the proposition (the proof only needs H to be a function of (x,p)) |
| u, v continuous on R^d x [0,T], Z^d-periodic in x for each t in [0,T] | source | Functions on T^d x [0,T] |
| u(.,t), v(.,t) C^2 for t in [0,T); u(x,.), v(x,.) differentiable within [0,T) | source | Classical sub- and supersolutions (u, v smooth enough for (3.3)-(3.4)); the time derivative is the derivative within [0,T) so no junk at t = 0 |
| the supersolution (resp. subsolution) inequality for all x and t in [0,T) | source | (3.3), (3.4) |
| v(x,T) at most u(x,T) | source | u at least v at t = T |
| conclusion v at most u on R^d x [0,T] | source | Proposition 3.1 gives [0,T); the value at T is the hypothesis |

## Verdicts and junk values

derivWithin is of functions differentiable within [0,T) (given), spatial partial derivatives are of C^2 functions (genuine). No integrals or division. Constants: none. d = 0 degenerates to an ODE comparison and is true. Vacuity: constants with H(x,0) = 0, or u = C(T-t), v = -C(T-t). Lean statement equals the challenge in Challenges.PDEBase.HamiltonJacobi.ClassicalComparison.

Verdict: PASS
