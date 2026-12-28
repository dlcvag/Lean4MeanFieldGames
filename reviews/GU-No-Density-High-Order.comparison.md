# Fidelity audit: GU-No-Density-High-Order

Auditor: codex (OpenAI), 28 November 2026. Independent comparison; no other auditor's comparison read.

## Source premises recorded before opening the note or Lean

Source: `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`, SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`, cited by `gomesExistenceStructureFirstOrder2026`. Checked the registry pin and bibliography. The local unpinned main.tex differs only editorially in the relevant mathematics (checked by a full diff).

Standing setting (Problem 1 and section 2.1): finite T > 0; spatial flat unit torus of dimension d; Q = (0,T) × torus, with Lebesgue product measure. Functions are real valued unless a spatial vector is specified. H is measurable, continuous in (p,m) and differentiable in p with continuous p-gradient, for almost every (t,x), on p in R^d and m >= 0. Initial m0 is continuous nonnegative; terminal uT is C1. BV means L1 with finite distributional derivative; the paper additionally works with an absolutely continuous spatial derivative Du in L1. The time derivative splits uniquely into an L1 density and a singular signed measure. Boundary values of BV functions are interior traces, not arbitrary point values.

Assumption onH.high-order-p.has-no-m (lines 640–648) extends Basic Power Growth with its fixed alpha,beta,C,V. For almost every z and then ALL p and m>=0, |H(z,p,m)-H(z,p,0)| <= C (|p|^{alpha(beta-1)/beta}+m^{beta-1}+V(z)). There is no outer power 1-1/C in this assumption. Basic Power Growth includes all three bounds, the potential's L^{beta-prime} integrability, V>=1 and integral bound.

## Version and mechanical checks

Current exported fingerprint: `eb460e0901aa9c5718e8f09e938c8038a49ca8cdd6f45555dab3499342a17dc3`. The dispatching tool owns the pre-audit fingerprint; this is an additional read-only snapshot, not a recorded audit. Read the production `Spec/Definitions.lean` and the current exported signatures, including the listed constructors and projections. No challenge is assigned to this definition.

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` ran against an already-current export, without rebuilding or writing the ledger. It emitted no warning for this note and no argument-free Prop warning in these fourteen closures. Its two failures concern stale generated book editions; its five task warnings concern other notes (including GPSM15-Lemma-Parameters and GPSM15-Remark-Threshold), and it reports 388 unnoted upstream declarations globally. These are not mathematical evidence against this definition. No other comparison or seeded-test fixture was read.

## Binder and hypothesis inventory

The mk constructor takes the same parameters implicitly and exactly the proof/data fields shown. Nested growth fields are listed individually; repeated bound variables have one row per mathematical role.

| Binder or hypothesis | Classification | Source or interpretation |
|---|---|---|
| d : Nat | standing | Finite torus dimension; Point d is the finite real coordinate space. |
| T : R | standing | Source finite positive horizon, supplied through the surrounding problem setting. |
| H : SpaceTime d → Point d → R → R | source | Hamiltonian. |
| DpH : SpaceTime d → Point d → R → Point d | source | Momentum derivative; implicit where carried through hpow. |
| hpow : HypothesisPowerGrowth T H DpH | source | Assumption 2 witness; all thirteen fields below are part of the input. |
| hpow.C | source | One real constant shared by the bounds. |
| hpow.alpha | source | Real momentum growth exponent. |
| hpow.beta | source | Real density exponent. |
| hpow.V | source | Potential as a space-time function. |
| hpow.hC | source | C>0. |
| hpow.halpha | source | alpha>1. |
| hpow.hbeta | source | beta>1. |
| hpow.V_memLp | source | V in L^{beta/(beta-1)}(Q). |
| hpow.V_ge_one | source | The explicitly normalized V>=1 a.e. |
| hpow.V_integral_le | source | The explicitly normalized integral V^{beta-prime}<=C. |
| hpow.H_zero_momentum_upper | source | For a.e. z, all m>=0: H(z,0,m)<=-m^{beta-1}/C+C V(z). |
| hpow.DpH_upper | ruled | plan.md section 14 concrete finite-dimensional setting; norm-equivalence proof below justifies the disclosed sup-norm formulation with enlarged C. |
| hpow.H_lower | ruled | plan.md section 14 concrete finite-dimensional setting; same norm-equivalence proof for the lower growth bound. |
| z in hpow a.e. bounds | source | Null sets precede universal p,m quantifiers; finitely many fields may use a common intersection. |
| p in hpow.DpH_upper and H_lower | source | Every momentum vector. |
| m in all hpow growth bounds | source | Every real density parameter. |
| 0 <= m in hpow growth bounds | source | Includes mass zero. |
| z in potential integral | typing | Bound integration variable; the exponent is integrable by V_memLp. |
| bound | source | Additional Assumption 3 inequality with the very C,V,alpha,beta in hpow. |
| z in bound | source | Almost every cylinder point, before all p and m. |
| p in bound | source | All momentum vectors. |
| m in bound | source | All real mass arguments subject to the next hypothesis. |
| 0 <= m in bound | source | The source includes mass zero. |

### Shared growth bundle and norm convention

The whole growth structure was inspected, not just the additional bound. Its thirteen fields are C, alpha, beta, V, hC, halpha, hbeta, V_memLp, V_ge_one, V_integral_le, H_zero_momentum_upper, DpH_upper and H_lower (spelled alpha/beta here for the Lean Greek field names). All are source data or stated normalization, apart from the disclosed coordinate norm convention. The source explicitly permits enlarging C and normalizes V>=1 and its integral bound. No extra unproved theorem is hidden in hpow. V_memLp with beta>1 ensures the power integral is finite; the integral bound cannot hold just because Lean assigned zero to a divergent integral.

Here is an independent equivalence argument for the norm convention, as required for the table's ruled rows (plan.md section 14, finite-dimensional concrete setting). For k=max(1,sqrt(d)), norm_inf(p)<=norm_2(p)<=k norm_inf(p). Powers with positive exponent therefore differ by a factor at most k raised to that exponent. In the derivative upper bound one changes both the derivative norm and the momentum norm, absorbing the finite factors into C; in the coercive lower bound one likewise replaces C by a larger constant. The zero-momentum bound and potential integral bound persist when C increases, since the mass power and V are nonnegative. For the additional deviation estimates, positive-power bases are at least 1 (indeed at least 2 or 3 for the multi-point estimates). If C>=1, changing norms multiplies a positive-power base by a fixed factor, absorbable in a larger C, and increasing C also increases 1-1/C. If C<1, first increase it past 1; the old nonpositive outer power is bounded above by 1 on these bases and is dominated by the new positive power. Thus all bounds can be transported together using **one enlarged constant** and the same exponents and potential; the argument works in both directions. It preserves the class of Hamiltonians, not the numerical truth of each bound for the identical fixed C. The note expressly states its sup norm and dependence on its fixed witness, so no equality of the two fixed-constant predicates is claimed.

For R in Assumption 5, restriction to nonnegative arguments recovers the source function, and a source R extends arbitrarily to negative arguments. These values are never tested. For other assumptions no R is involved. The ordinary real powers have nonnegative bases, C is nonzero, and beta and beta-1 are positive. Nested a.e. quantifiers are outside the universal momentum/density quantifiers, as printed in the source. Under the source's measurability and continuity, a countable dense set of p,m and continuity make the universal inequality measurable; Fubini then also identifies the nested a.e. reading with the appropriate product-a.e. reading. No exceptional set is permitted to vary with p or m.

A concrete common non-vacuity model is d=1,T=1, H(z,p,m)=p^2-m, DpH=2p, alpha=beta=2, V=1 and C=2. The three growth inequalities follow respectively from -m<=-m/2+2, 2 abs(p)<=2(abs(p)+sqrt(m)+1), and p^2-m>=p^2/2-2(m+1); the potential integral equals 1. Thus these data do not make the assumptions impossible.

## Source against note; note against Lean

The additional inequality is exactly

abs(H(z,p,m)-H(z,p,0)) <= C (norm_inf(p)^{alpha(beta-1)/beta}+m^{beta-1}+V(z)).

The exponent is alpha times (beta-1) divided by beta, and there is no extra outer power. The scalar zero occurs only in the second mass argument. hpow is a parameter, so the bound cannot silently choose a different C or potential from Assumption 2. The source-level statement permits choosing/enlarging the common witness in advance; the formal predicate tests the witness actually supplied. The note explains that distinction. No time/space-independence bound has been substituted for density independence.

In the common non-vacuity model above the difference is m, and m<=2(abs(p)+m+1), so the additional field holds. No derivative of H is computed by fderiv in this predicate; the separate DpH field is constrained by the source problem setting when used as a derivative.

## Definition checks

- Body: PASS; subtraction, exponent, constant and quantifier order agree with the note and source under the disclosed norm convention.
- Carrier/type: PASS; a Prop over one supplied growth witness, not a hidden additional data choice. The constructor adds exactly bound.
- Representative independence: PASS on the source a.e. interpretation; simultaneous changes of H or V on a fixed space-time null set leave the property unchanged. It is not a predicate on arbitrary product-a.e. equivalence classes of H over (z,p,m), since evaluation at m=0 is pointwise in parameters, as in the source.
- Characterization: PASS; exactly the named assumption after translating the norm convention as above, not merely a sufficient polynomial special case.
- Arbitrary choice/junk values: PASS; no chosen witness, no nonintegrable integral in the extra bound, and hpow excludes zero denominators and unintended exponent endpoints.

The expression is readable as a uniform density-deviation bound. No theorem constants or witnesses are concluded; the given C and V may depend on H and the fixed exponents/horizon but not on the quantified z,p,m. There is no compact-support, duality or L1 compactness claim, and this assumption is not being offered as a substitute for any main theorem.

Verdict: PASS — faithful Assumption 3 with the shared growth data and an explicitly justified norm convention.
