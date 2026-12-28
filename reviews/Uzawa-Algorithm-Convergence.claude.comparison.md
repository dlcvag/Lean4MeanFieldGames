# Fidelity audit (claude, claude-audit-2): Uzawa-Algorithm-Convergence

## Premises (from the source, before the Lean)

Ekeland and Temam 1999, Chapter VII, Section 1.1, Proposition 1.1 (printed pp. 186-190, pages read as images; PDF pages 201-205). V and Z Hilbert spaces; (1.1)-(1.2) A in V and B in Z nonempty closed convex; L(u,p) = J(u) + <p, Phi(u)>_Z (1.4); (1.5) B bounded; (1.6) J Gateaux differentiable on A; (1.7) <J'(u) - J'(v), u - v> at least alpha ||u - v||^2, alpha greater than 0; (1.8) for every p in B, v to <p, Phi(v)> is convex and l.s.c. on A; (1.9) Phi Lipschitz: ||Phi(u) - Phi(v)||_Z at most c ||u - v||_V (printed with ||u - v||^2, an evident misprint: the proof uses the first power). Algorithm: p^0 in B arbitrary; u^n minimizes J(v) + <p^n, Phi(v)> over A (1.20); p^{n+1} = Pi_B(p^n + rho_n Phi(u^n)) (1.21). Proposition 1.1: u^n converges strongly to u-bar in V, the solution of (1.3) (first component of a saddle point, which exists by Lemma 1.2 and is unique by strict convexity), provided 0 less than rho_* at most rho_n at most rho_*', rho_*' sufficiently small. The proof: (1.26)-(1.27) first-order conditions, (1.28)-(1.29), nonexpansiveness of the projection, (1.31) 2 alpha rho_n - c^2 rho_n^2 at least beta greater than 0 for rho_n in [rho_*, rho_*'], (1.32) ||r^{n+1}||^2 + beta ||u^n - u-bar||^2 at most ||r^n||^2, r^n = p^n - p-bar, whence beta ||u^n - u-bar||^2 tends to 0.

## Source against note

The note is the convergence argument of Proposition 1.1 with the existence of the saddle point and of the iterates taken as hypotheses (the Fidelity section says so: "takes existence of a saddle point directly as a hypothesis"; it also says (1.9) is corrected and that boundedness of B and completeness/closedness are dropped). This is less than the proposition's full package (the source also establishes that the algorithm is well defined and that u-bar exists), but more general in the data (normed V, inner product Z, no boundedness of B) and it is stated plainly as such; the step-size condition rho_n in [rho_min, rho_max] with c^2 rho_max less than 2 alpha implies (1.31) with beta = rho_min (2 alpha - c^2 rho_max), since rho (2 alpha - c rho c) is increasing in the first factor and decreasing in the second. I re-derived the proof under the Lean hypotheses: (a) u_n minimizes J + <p_n, Phi> over the convex set A and v to <p_n, Phi(v)> is convex, so for v in A the one-sided quotient at u_n towards v gives <J'(u_n), v - u_n> + <p_n, Phi(v) - Phi(u_n)> at least 0 (1.26); (b) the saddle inequality with y = p-bar says u-bar minimizes L(., p-bar), giving (1.27); and with x = u-bar says <p - p-bar, Phi(u-bar)> at most 0 for all p in B, so p-bar is a fixed point of the metric projection of p-bar + rho Phi(u-bar); (c) in a real inner product space (completeness not needed) a best approximation p_{n+1} of a point in a convex set B is characterized by <x - p_{n+1}, q - p_{n+1}> at most 0, hence the map is nonexpansive on the points where it is realized, so ||r_{n+1}|| at most ||r_n + rho_n (Phi(u_n) - Phi(u-bar))||; (d) adding (1.26) at v = u-bar and (1.27) at v = u_n and using (1.7) gives alpha ||u_n - u-bar||^2 at most -<r_n, Phi(u_n) - Phi(u-bar)>, and with Lipschitz continuity ||r_{n+1}||^2 + (2 alpha rho_n - c^2 rho_n^2)||u_n - u-bar||^2 at most ||r_n||^2; the coefficient is at least beta greater than 0; summing, the series of ||u_n - u-bar||^2 converges, so u_n tends to u-bar. The statement is true as written.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| V real normed space; Z real inner product space | ruled | Source has Hilbert spaces; completeness is never used (the proof above uses the norm of V, the pairing J'(u) w and the inner product of Z); section 14 (general setting where no geometry enters), proof above |
| A in V and B in Z convex | source | (1.1)-(1.2): nonempty closed convex (closedness and boundedness (1.5) are used only for existence, which is assumed) |
| J : V to R and J' with the Gateaux condition on A in every direction | source | (1.6) |
| alpha positive, strong monotonicity on A | source | (1.7) |
| hPhi_conv: for p in B, v to <p, Phi(v)> convex on A | source | (1.8); the lower semicontinuity part is not used |
| hPhi_lip: the norm of Phi(u) - Phi(v) is at most c times the norm of u - v, on A | source | (1.9) with the printed square on the right corrected, as the note says |
| u-bar in A, p-bar in B with the saddle inequality for L(u,p) = J(u) + <p, Phi(u)> | ruled | The source obtains this saddle point (Lemma 1.2) from (1.5) and closedness; here its existence is a hypothesis, a stepping stone named in the Statement and Fidelity section; plan.md section 7, Restricted statements paragraph (decided 22 November 2026) |
| u_n in A, p_n in B sequences with u_n minimizing J + <p_n, Phi> over A and p_{n+1} a best approximation in B of p_n + rho_n Phi(u_n) | source | (1.19)-(1.21): the algorithm (existence of the iterates assumed) |
| rho_n in [rho_min, rho_max], 0 less than rho_min, c^2 rho_max less than 2 alpha | source | (1.23) and (1.31): rho_n in [rho_*, rho_*'] with 2 alpha rho_n - c^2 rho_n^2 at least beta greater than 0, made explicit |

## Theorem verdicts

Conclusion: u_n tends to u-bar in V (topology of V). Constants: beta = rho_min (2 alpha - c^2 rho_max); the limit u-bar is the given saddle point component. Junk values: none (no integrals, derivatives given by HasDerivAt, no division). Vacuity: J(u) = u^2/2... e.g. J(u) = u^2, Phi(u) = u on A = B = R (the note's example, with a saddle point) satisfy the hypotheses. The Lean statement equals the challenge in Challenges.AnalysisBase.Convex.Uzawa.

Verdict: PASS
