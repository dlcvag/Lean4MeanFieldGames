# Audit of Periodic-Second-Order-Lasry-Lions-Pairing (claude, claude-audit-3)

Fingerprint taken first: a210b9f0aab39e8d59c40df406a92785ea8bbf6015d97059ec3fe34125244463

## Premises from the source
GPV §1.1.5, proof of Theorem 1.3 (p. 13, equations (1.23)-(1.24)): two classical solutions (u_k, m_k) on T^d x [0,T] of -u_t + |Du|^2/2 = eps Delta u + F(x,m) and m_t - div(m Du) = eps Delta m, with m1(0) = m2(0) and u1(T) = u2(T); one subtracts, multiplies the HJB difference by m~ and the FP difference by u~, and integrates by parts to get d/dt of the integral of u~ m~ in terms of the F, H and drift terms. The source does so only for the quadratic Hamiltonian |p|^2/2, time-independent F, strong equations and the torus. The note's statement (general H0, a free drift D_pH0 not required to be the gradient of H0, time-dependent F, weak FP tested with C^2 periodic functions, nu real, cell integrals) is therefore not printed: it is a project lemma, tagged `project-lemma`, and the Fidelity section says so, says it generalizes (1.23) and states that the earlier unlocatable citation was dropped. The source's (1.24), the convexity step, is correctly not part of this note.

## Proof sketch (project lemma)
Put phi = u1 - u2, which is C^2 jointly with Z^d-periodic slices on [0,T], so it is an admissible test function in both weak FP identities. Let b_k = D_pH0(t,x,Du_k). Subtract the k=2 identity from the k=1 identity. The terminal terms vanish since phi(T,.) = 0, and the initial terms are the integral of (m1(0)-m2(0)) phi(0) = 0. Thus
0 = int_0^T int_cell [(m1-m2)(phi_t + nu Delta phi) - (m1 b1 - m2 b2).D phi].
Subtracting the HJB equations on (0,T) gives phi_t + nu Delta phi = H0(Du1) - H0(Du2) - (F(m1)-F(m2)). Substituting and multiplying by -1:
0 = int int [(F1-F2)(m1-m2) + (-H0(Du1)+H0(Du2))(m1-m2) + sum_i (m1 b1_i - m2 b2_i) d_i phi],
which is the conclusion. Linearity of the spatial Laplacian and partial derivatives for C^2 functions gives Delta phi = Delta u1 - Delta u2 and d_i phi = d_i u1 - d_i u2. All integrands are continuous on the compact [0,T] x closed cell (u_k are C^2, so Du_k is continuous, and m_k, H0, D_pH0, F are continuous), so every integral is a genuine Lebesgue integral, with the iterated integral over Ioo 0 T of a continuous function of t. If T <= 0 the set Ioo 0 T is empty, the conclusion reads 0 = 0, so the statement is true there too (and the note says so). m_k need not be periodic: the FP identities and the conclusion involve m_k only on the cell [0,T] x cell. The statement is true as written.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| d, T, nu | typing | dimension, horizon and viscosity; real nu and any real T are covered by the sketch (T <= 0 gives 0 = 0) |
| H0, DpH0, F (functions on R x R^d x R^d, R^d-valued, R) | typing | the data of the system; the generalization of the source's |p|^2/2 and F(x,m) to general H0, free drift, time dependence is stated in the Fidelity section and proved true by the sketch |
| u1, u2, m1, m2 : R x R^d -> R | typing | the unknowns |
| hu1_per, hu2_per : periodic slices on [0,T] | source | GPV works on T^d, so u is Z^d-periodic |
| hu1_reg, hu2_reg : ContDiff 2 | source | classical solutions (GPV Theorem 1.3, classical) |
| hm1_cont, hm2_cont | typing | continuity of m_k for the integrals to be genuine; satisfied by classical solutions |
| hH0_cont, hDpH0_cont, hF_cont | typing | continuity so that the integrands are continuous on the compact set, not junk-valued; satisfied by the source's H0 = |p|^2/2 and continuous F |
| hm0_eq : m1(0,x) = m2(0,x) | source | matching initial density, (1.2) in GPV |
| huT_eq : u1(T,x) = u2(T,x) | source | matching terminal value, (1.2) in GPV |
| hHJB1, hHJB2 on Ioo 0 T | source | the HJB equations of GPV (1.1) with Laplacian term nu Delta, in its classical form |
| hFP1, hFP2 : weak FP against all C^2 periodic phi | source | the weak form of GPV's Fokker-Planck equation (classical solutions satisfy it by integration by parts on the torus); this is the generalization declared in the Fidelity section and used in the sketch |
| deriv, spatialLaplacian, spatialGrad, partialDeriv, euclideanCell (definitions in the closure) | typing | Spec definitions: partialDeriv is fderiv applied to e_i (genuine for C^2 functions), spatialLaplacian is the sum of second partials, euclideanCell is the half-open unit cell (0,1]^d; no Prop-valued argumentless definitions in the closure, and the fderiv junk value is not used since u_k and phi are C^2 |

## Checks
- Vacuity: hypotheses are satisfiable (u1 = u2 = 0, m1 = m2 = 1, H0 = DpH0 = F = 0, any T, nu); more interesting solutions exist since classical solutions of GPV's system satisfy them with H0 = |p|^2/2, DpH0 = p.
- Junk values: no integral is used where it is not integrable (continuity on compact sets) and fderiv is only applied to C^2 functions.
- Constants: none; the conclusion is an identity.
- Weak target: the note does not stand in for Theorem 1.3 (uniqueness), only for the cross-testing identity behind it, and says so.
- Previous objections are answered: the project-lemma status and the extent of the generalization are stated, the earlier unlocatable citation was removed, and the T <= 0 and non-periodic m_k cases are disclosed.

Verdict: PASS
