# FGU-Exact-Solutions — fidelity audit

## Premises from the source

I used literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex and the matching PDF.
Problem 1.1 uses any natural dimension d, the flat periodic torus with volume dx, a real
potential V, and real H(x,p,r) for Euclidean momenta p and strictly positive densities r.
By (H1), H is measurable and for almost every x both H and its actual p-gradient are
continuous jointly in (p,r). Assumption 2.2 adds monotonicity of (−H,rDₚH) in (r,p)
for all pairs at each such x.

Definition 1.2 requires measurable V, (H1) and the right limits at zero for every
p at almost every x, H possibly +∞ and flux finite with jointly continuous extension
(H2–H3). For m ≥ 0 in L¹ and u in W¹,¹ require integrable flux J, u + H(x,Du,m) ≤ V
a.e. with equality a.e. on m > 0, and ∫((m−1)φ + J·Dφ) = 0 for every smooth periodic φ.

Definition 1.4 uses Assumption 2.2 and measurable V. For m ≥ 0 in L¹ and u in W¹,¹,
require the integral of (−v−H(x,Dv,μ)+V)(μ−m) + μDₚH(x,Dv,μ)·(Dv−Du) + (μ−1)(v−u)
to be nonnegative for every essentially bounded μ with positive essential infimum and
every W¹,∞ function v. The displayed pairing must make sense.

## Binders and fields

| Binder or hypothesis | Classification |
| --- | --- |
| d, natural spatial dimension | standing |
| V, potential on the cube | source |
| H, Hamiltonian | source |
| DpH, momentum gradient | source |
| Total extensions to ambient coordinates and real density arguments | typing |
| Measurable V, external data condition | source |
| Strong data (H1), external | source |
| Strong data (H2), external | source |
| Strong data (H3), external | source |
| Weak data Assumption 2.2, external | source |
| External HypothesisMonotone.toRegularityH | source |
| External RegularityH.aemeasurable_H | source |
| External RegularityH.continuous_H | source |
| External RegularityH.gradient_H | source |
| External RegularityH.continuous_DpH | source |
| External HypothesisMonotone.monotone | source |
| p₁, first momentum | source |
| p₂, second momentum | source |
| r₁, first positive density | source |
| r₂, second positive density | source |
| External FluxLimit.exists_limit | source |
| External FluxLimit.continuous_flux | source |
| m, density | source |
| u, value | source |
| Du, spatial weak derivative | source |
| x, a.e. cube coordinate | standing |
| p, arbitrary momentum | standing |
| r, density argument | standing |
| i, arbitrary spatial coordinate | standing |
| k, integer translation | standing |
| Sobolev exponent, 1 for the candidate and as specified in each use | source |
| HasSobolevGradient.function_memLp | source |
| HasSobolevGradient.gradient_memLp, each i | source |
| HasSobolevGradient.integration_by_parts, all φ and i | source |
| φ, arbitrary smooth periodic test | source |
| SmoothPeriodic.toFun | source |
| SmoothPeriodic.smooth | source |
| SmoothPeriodic.periodic | source |
| IsStrongSolution.density_integrable | source |
| IsStrongSolution.value_sobolev | source |
| IsStrongSolution.density_nonneg | source |
| IsStrongSolution.flux_integrable | source |
| IsStrongSolution.hamilton_jacobi_le | source |
| IsStrongSolution.hamilton_jacobi_eq, restricted to m > 0 | source |
| IsStrongSolution.transport, for every φ | source |
| s ↓ 0, right-hand density variable for both limits | source |
| L, the corresponding extended scalar or finite vector limit | source |
| IsWeakSolution.density_integrable | source |
| IsWeakSolution.value_sobolev | source |
| IsWeakSolution.density_nonneg | source |
| IsWeakSolution.variational, all admissible tests | source |
| μ, test density | source |
| υ, test value | source |
| Dυ, its gradient | source |
| μ in L∞ | source |
| c, lower bound | source |
| c > 0 | source |
| c ≤ μ a.e. | source |
| HasSobolevGradient at ∞ for υ and Dυ | source |
| Integrability of the full variational integrand | ruled (docs/SPEC_CHANGES.md, 11 November 2026) |
| Nonnegativity of its integral | source |

Verdict: PASS

The two constructors give exactly the fields of the two predicates in
`examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Exact.lean:166–202`.
The corresponding definitions in the Exact challenge agree. There is no separate
challenge target for this note.

**Body — pass.** Lines 261–276 and 286–303 of the source distinguish the positive-set
equality from the global inequality. Moving u to the other side gives the Lean
comparison with the finite value V−u. Testing transport by 1 forces mass one.
The weak expression evaluates both coefficients at the test pair, including μ in
the flux. Its last factor is (μ−1)(υ−u). The quantifier over c is inside the μ test.
No fixed lower bound common to all tests or pointwise condition on representatives
has entered.

**Carrier — pass.** Both constructors include the L¹ and W¹,¹ requirements. The note
correctly puts the respective data assumptions outside the predicates. Neither a
solution nor the test value can supply an arbitrary unrelated gradient.

**Representatives — pass.** The integration identities determine the weak gradients
a.e. Changing the data on a common exceptional x-set, or a candidate or test on a
null set, preserves the conditions. For H, joint a.e. equality with the stipulated
continuity gives equality of whole positive-density sections a.e. by Fubini and
density. This matters when evaluating on the graph of a gradient.

**Characterization — pass.** The finite pairing reading of Definition 1.4 is supported
by the dual pairing at source lines 848–875 and the 11 November specification ruling.
Mere measurability of V does not imply convergence. Lean requires convergence of the
whole expression for every test, without discarding divergent tests. The strong
transport integrand is L¹ by density and flux integrability and bounded test factors.

**Choice — pass.** (H2) and (H3) make the right limits unique on one full set for
every p, so `Classical.epsilon` and `limUnder` cannot choose a different answer there.
A +∞ Hamiltonian fails the finite upper bound. Negative densities and undefined
zero-density inputs to the raw functions cannot affect the tests.

Take V = 0, H = |p|²/2 − r, DₚH = p, m = 1, u = 1, Du = 0. The monotonicity
pairing is (r₁−r₂)² + (r₁+r₂)|p₁−p₂|²/2. The strong residuals vanish and the
weak integrand becomes (μ−1)² + (μ+1)|Dυ|²/2. Conversely m = 0 fails constant-test
transport. Both notions have mathematical content.

The cube with restricted volume is a fundamental domain. Smooth periodic tests encode
the identifications at its faces. Their derivatives are genuine and bounded on the
closed cube, so the two Sobolev integrals are finite by L¹ inclusion on finite volume.
Componentwise bounds describe the finite-dimensional vector space. No compact-support
claim on a restricted measure, identification of the dual of L∞, or extraction of a
weakly convergent sequence from L¹ boundedness is involved.

## Mechanical checks

`mfg.py coherence` emitted no statement-specific warning. No argument-free local Prop
appears as a hidden assumption. Coherence reports a mismatch for this note’s generated
book entry and a stale ledger. I assessed the Statement and the current export.
