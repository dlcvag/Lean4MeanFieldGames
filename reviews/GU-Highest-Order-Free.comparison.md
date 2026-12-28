# Fidelity audit: GU-Highest-Order-Free

Auditor: codex (OpenAI), 28 November 2026. Independent comparison; no other auditor's comparison read.

## Source premises recorded before opening the note or Lean

Source: `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`, SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`, cited by `gomesExistenceStructureFirstOrder2026`. Checked the registry pin and bibliography. The local unpinned main.tex differs only editorially in the relevant mathematics (checked by a full diff).

Standing setting (Problem 1 and section 2.1): finite T > 0; spatial flat unit torus of dimension d; Q = (0,T) × torus, with Lebesgue product measure. Functions are real valued unless a spatial vector is specified. H is measurable, continuous in (p,m) and differentiable in p with continuous p-gradient, for almost every (t,x), on p in R^d and m >= 0. Initial m0 is continuous nonnegative; terminal uT is C1. BV means L1 with finite distributional derivative; the paper additionally works with an absolutely continuous spatial derivative Du in L1. The time derivative splits uniquely into an L1 density and a singular signed measure. Boundary values of BV functions are interior traces, not arbitrary point values.

Assumption onH.highest-order-p.has-no-txm (lines 659–666) includes Basic Power Growth: alpha,beta>1, C>0, V>=1 a.e., V in L^{beta-prime}, integral V^{beta-prime} <= C, and its three pointwise growth inequalities. There exists one nondecreasing R:[0,infinity)->[0,infinity), normalized R>=1. For almost every z, almost every z-prime, and then ALL p in R^d and m>=0, the absolute difference H(z,p,m)-H(z-prime,p,0) is <= C R(m) (|p|^alpha+V(z)+V(z-prime))^{1-1/C}. The same growth data are used; C may be enlarged by the paper's convention. R does not depend on z or p.

## Version and mechanical checks

Current exported fingerprint: `685c86f6c2f5b53f8b1091c18c910234ae9ba03ad7197eb6eb83a22704dafcff`. The dispatching tool owns the pre-audit fingerprint; this is an additional read-only snapshot, not a recorded audit. Read the production `Spec/Definitions.lean` and the current exported signatures, including the listed constructors and projections. No challenge is assigned to this definition.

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
| R : R → R | source | Source modulus on nonnegative reals, extended arbitrarily to negative arguments. |
| R_monotone | source | MonotoneOn R [0,infinity). |
| R_ge_one | source | Source normalization R(m)>=1 for every m>=0. |
| bound | source | Assumption 5 deviation bound with hpow.C and supplied R. |
| m1 in R_monotone | source | Any nonnegative first argument. |
| 0 <= m1 in R_monotone | source | Restricted domain of the modulus. |
| m2 in R_monotone | source | Any nonnegative second argument. |
| 0 <= m2 in R_monotone | source | Restricted domain of the modulus. |
| m1 <= m2 in R_monotone | source | Order premise defining a nondecreasing function. |
| m in R_ge_one | source | Every density argument. |
| 0 <= m in R_ge_one | source | Only the source domain is tested. |
| z in bound | source | First a.e. cylinder point. |
| z-prime in bound | source | Second nested a.e. cylinder point. |
| p in bound | source | Every momentum vector. |
| m in bound | source | Every mass argument. |
| 0 <= m in bound | source | Includes zero. |
| self in projection HypothesisHighestOrderFree.R | typing | The actual structure witness whose R field is projected; its full field inventory is above. |

### Shared growth bundle and norm convention

The whole growth structure was inspected, not just the additional bound. Its thirteen fields are C, alpha, beta, V, hC, halpha, hbeta, V_memLp, V_ge_one, V_integral_le, H_zero_momentum_upper, DpH_upper and H_lower (spelled alpha/beta here for the Lean Greek field names). All are source data or stated normalization, apart from the disclosed coordinate norm convention. The source explicitly permits enlarging C and normalizes V>=1 and its integral bound. No extra unproved theorem is hidden in hpow. V_memLp with beta>1 ensures the power integral is finite; the integral bound cannot hold just because Lean assigned zero to a divergent integral.

Here is an independent equivalence argument for the norm convention, as required for the table's ruled rows (plan.md section 14, finite-dimensional concrete setting). For k=max(1,sqrt(d)), norm_inf(p)<=norm_2(p)<=k norm_inf(p). Powers with positive exponent therefore differ by a factor at most k raised to that exponent. In the derivative upper bound one changes both the derivative norm and the momentum norm, absorbing the finite factors into C; in the coercive lower bound one likewise replaces C by a larger constant. The zero-momentum bound and potential integral bound persist when C increases, since the mass power and V are nonnegative. For the additional deviation estimates, positive-power bases are at least 1 (indeed at least 2 or 3 for the multi-point estimates). If C>=1, changing norms multiplies a positive-power base by a fixed factor, absorbable in a larger C, and increasing C also increases 1-1/C. If C<1, first increase it past 1; the old nonpositive outer power is bounded above by 1 on these bases and is dominated by the new positive power. Thus all bounds can be transported together using **one enlarged constant** and the same exponents and potential; the argument works in both directions. It preserves the class of Hamiltonians, not the numerical truth of each bound for the identical fixed C. The note expressly states its sup norm and dependence on its fixed witness, so no equality of the two fixed-constant predicates is claimed.

For R in Assumption 5, restriction to nonnegative arguments recovers the source function, and a source R extends arbitrarily to negative arguments. These values are never tested. For other assumptions no R is involved. The ordinary real powers have nonnegative bases, C is nonzero, and beta and beta-1 are positive. Nested a.e. quantifiers are outside the universal momentum/density quantifiers, as printed in the source. Under the source's measurability and continuity, a countable dense set of p,m and continuity make the universal inequality measurable; Fubini then also identifies the nested a.e. reading with the appropriate product-a.e. reading. No exceptional set is permitted to vary with p or m.

A concrete common non-vacuity model is d=1,T=1, H(z,p,m)=p^2-m, DpH=2p, alpha=beta=2, V=1 and C=2. The three growth inequalities follow respectively from -m<=-m/2+2, 2 abs(p)<=2(abs(p)+sqrt(m)+1), and p^2-m>=p^2/2-2(m+1); the potential integral equals 1. Thus these data do not make the assumptions impossible.

## Source against note; note against Lean

The structure is data in Type, rather than a proposition, because it stores the source modulus R. Its mk constructor takes R, its nondecreasing proof, its lower-bound proof, and the deviation-bound proof. The named projection .R returns that stored function directly; it does not use Classical.choose. For fixed H,hpow the modulus may depend on those data but not on the universally quantified z,z-prime or p. Its value may of course vary with m.

The bound has C R(m) multiplying the entire base (norm_inf(p)^alpha+V(z)+V(z-prime))^{1-1/C}. In particular the momentum exponent inside this base is alpha, unlike the lower alpha(beta-1)/beta exponent in Assumptions 3 and 6. The singular/plural 'highest order' wording has not caused them to be confused. The two a.e. quantifiers and universal nonnegative mass quantifier exactly match the source.

The same-C caveat is harmless: the source explicitly says 'as in Assumption 2' and permits increasing the common C. There is no unprinted C>1 field. On the common concrete model, choose R(m)=max(m,0)+1. On m>=0 this is m+1, monotone and at least 1, and the bound reduces to m<=2(m+1)sqrt(p^2+2). Thus the data structure has honest witnesses.

## Definition checks

- Body: PASS for the structure, constructor and R projection; all four fields have the intended scope.
- Carrier/type: PASS; storing a real extension of R is an explicit representation of a nonnegative-domain source modulus. The restriction R>=1 also enforces the source nonnegative codomain on its domain.
- Representative independence: PASS for H,V under uniform-in-parameters space-time a.e. changes. R is pointwise mathematical data, not an a.e. class. Changing its negative-argument values has no effect on any field, although the stored functions remain distinct, as the note discloses.
- Characterization: PASS; any source normalized modulus extends to a witness once the common norm conversion is made, and restriction of a witness yields the source modulus with the corresponding Euclidean common constant.
- Arbitrary choice: PASS; R is caller-supplied and is not claimed unique or canonical. Its projection selects no arbitrary witness, and changing irrelevant negative values cannot alter the assumption. No junk zero denominator or nonintegrable integral is introduced.

The finite-dimensional norm proof and positivity checks above cover the C<=1 and zero-momentum edge cases. This assumption is not a theorem that returns a uniform constant, nor a surrogate for the weak-is-strong theorem. No compact-support, scalar-duality or L1 weak-compactness conclusion is present.

Verdict: PASS — faithful Assumption 5 as an explicit modulus witness, with the projection and all nested growth fields checked.
