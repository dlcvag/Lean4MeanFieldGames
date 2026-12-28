# Fidelity comparison — codex, 2026-11-24

## Source premises reconstructed before opening note body or Lean

The citation keys were read alone to locate the sources. This section was written before inspecting the note body, implementation, or challenge.

Primary source: `literature/papers/GomesRicciardi2026/final_version.tex`, Problem `problem_mfg`, Problems `var1`–`var2`, Assumption `hp`, Proposition `dualityA`, Theorem `thm:duality`, Proposition `reverse`. The ambient domain Ω⊂ℝᴺ is bounded and Lipschitz, T>0; H(x,p) is continuous, differentiable and strictly convex in p, and f(t,x,m) is continuous and strictly increasing for m≥0, with superlinear polynomial growth. Initial density m₀≥0, terminal cost uT and boundary influx j≥0 are prescribed; later full relaxed-existence results impose additional geometry and positivity. F(t,x,m)=∫₀ᵐf(t,x,s)ds for m≥0, +∞ otherwise; F* is the supremum over m≥0, H* the momentum conjugate and L(x,v)=H*(x,−v). In `var1`, all C¹ v with v(T)=uT compete for I(v)=∫F*(−vₜ+H(x,∇v))−∫v(0)m₀−∫boundary jv. In `var2`, all integrable pairs (m,w), m≥0, satisfying the distributional continuity equation, initial data and −w·ν=j compete for M(m,w)=∫[mL(w/m)+F(m)]+terminal pairing. The perspective is zero at (m,w)=(0,0) and +∞ at m=0,w≠0; it is not arbitrary division by zero. Weak duality is I(v)+M(m,w)≥0 for every admissible pair. A solution has w=−mHₚ(x,∇u) and −uₜ+H=f(m), with vacuum complementarity for weak solutions. Proposition `reverse` says the associated pair and potential minimize their corresponding objectives over the full relaxed competitor classes; the classical pointwise version is a restricted case, not an existence result. All variables are universally quantified after fixing the data; there are no unspecified constants in weak duality or optimality.

## Source against note; note against Lean

Verdict: PASS — the note states a precise periodic finite-action weak-duality inequality, and its premises account for all derivatives, extended-real values and integrals in the Lean statement.

The source's domain/inflow expression is replaced by the explicitly stated periodic cylinder expression with no lateral boundary term. The note claims weak duality, not the source's strong duality, minimizer existence or low-regularity solution theorem. Its single-test continuity identity is all the proof uses; every genuine transport competitor satisfies it, and admitting a larger class strengthens this inequality. The weaker terminal condition v(T)≤uT has the correct sign because mT≥0. Dropping convexity of H is sound for weak duality, since the supremum definition alone gives Fenchel's inequality. Arbitrary additive constants in F cancel between its conjugate and the primitive. The production statement in `lean/MFG/Potential/ClassicalOptimality.lean:130` matches the note's four enumerated premises and displayed conclusion exactly, with no hidden field beyond the three test fields listed below.

Citation checks: the relevant Gomes–Ricciardi locations in the available TeX are `var1`, `var2`, `dualityA` and the proof of `reverse`; its numbering differs from the note's §3.1/§6 locators. The GPV secondary citation “§1.2.4, pp.10–11” is incorrect for the local book, whose pp.10–11 concern §1.1.1, optimal control and verification, not potential MFG duality. Ekeland–Témam, Ch. III §4, Theorem 4.1 was visually checked at printed p.59 (PDF page 74), with p.60 as context: it is a strong-duality theorem under a continuity qualification. This note neither imports that qualification nor claims its stronger conclusion. The pointwise Fenchel inequality and integration argument below justify the exact weak-duality variant. The incorrect secondary locator should be repaired, but does not remove the verified primary mathematical source.

## Binder table

Every `ruled` generalization here uses the concrete periodic/cylinder setting permitted by plan.md section 14, with its proof given below. The chosen torus/cylinder definitions are additionally recorded in `docs/SPEC_CHANGES.md`, 3 November 2026, decisions D1–D4.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `d : ℕ` | standing | Finite spatial dimension; real Euclidean momenta. |
| `T : ℝ` | ruled | plan.md section 14; finite-cylinder setting extended to empty (0,T), disclosed in note and verified below. |
| `f` | source | Pointwise coupling, with (t,x) as parameters. |
| `F` | ruled | plan.md section 14; any primitive, without F(0)=0 normalization, whose shift cancels. |
| `H` | ruled | plan.md section 14; arbitrary real Hamiltonian in the Fenchel-supremum weak inequality. |
| `m0` | ruled | plan.md section 14; integrable initial datum with no positivity needed for the boundary pairing. |
| `mT` | source | Terminal density/trace. |
| `uT` | ruled | plan.md section 14; weighted-integrable terminal cost suffices in place of smooth source data. |
| `m` | source | Density. |
| `w` | source | Euclidean transport flux. |
| `v : C1PeriodicTest d` | ruled | plan.md section 14, concrete periodic test rather than source's domain test; docs/SPEC_CHANGES.md D1–D4. |
| `v.toFun` | typing | Euclidean lift representing the cylinder test. |
| `v.contDiff` | source | C¹ regularity of a primal competitor. |
| `v.periodic` | ruled | docs/SPEC_CHANGES.md D1–D4 and plan.md section 14; periodic geometry replacing the lateral boundary. |
| `t` within `periodic` | typing | Every time; expansion of periodicity. |
| `k` within `periodic` | typing | Every integer lattice translation. |
| `x` within `periodic` | typing | Every Euclidean lift point. |
| `hf_mono` | source | Strictly increasing coupling on [0,∞). |
| `z` within `hf_mono` | standing | Pointwise parameter, extended harmlessly outside the finite cylinder. |
| `hF_deriv` | source | The primitive's actual derivative, one-sided at zero. |
| `z` within `hF_deriv` | standing | Pointwise parameter. |
| `m` within `hF_deriv` | source | Every density value in the primitive domain. |
| `0 ≤ m` within `hF_deriv` | source | Half-line domain. |
| `hm_nonneg` | source | Density nonnegativity a.e. |
| `hmT_nonneg` | source | Terminal density nonnegativity a.e. |
| `hvT` | ruled | plan.md section 14; subterminal generalization justified by multiplying by mT≥0. |
| `hconj_fin` | source | Finite primal energy; the source's smooth/growth regime makes this finite. |
| `hpersp_fin` | source | Finite dual action with the source's vacuum convention. |
| `hcont` | ruled | plan.md section 14; single-test consequence of the source continuity equation suffices, proved below. |
| `hm_int` | source | L¹ density as in the transport admissible class. |
| `hw_int` | source | L¹ flux as in the transport admissible class. |
| `hF_int` | source | Finite integrable coupling action. |
| `hpersp_int` | source | Finite integrable transport action. |
| `hconj_int` | source | Finite integrable primal action. |
| `hm0_int` | source | Integrable initial density. |
| `hmT_int` | ruled | plan.md section 7 (decision of 22 November 2026), 22 November restricted-case ruling; an actual terminal density, explicitly stated, in place of a possible measure trace. |
| `huTmT_int` | source | Genuine terminal cost pairing. |
| `z` in each a.e. predicate/integral | typing | Integration variable on the cylinder. |
| `x` in each boundary predicate/integral | typing | Integration variable on the torus. |

There are no other project-defined structures in the statement. The real continuous linear functional α·id and inner product are canonical representations of scalar multiplication and dot product.

## Independent proof of the exact generalized statement

Set α=−vₜ+H(z,∇v), C=F*(α), and P=Φ(m,w). At each point where the hypotheses hold, Fenchel gives C+F(m)−αm≥0 and P+mH(z,∇v)+w·∇v≥0. Addition cancels H and gives C+F(m)+P+mvₜ+w·∇v≥0. Every term is integrable, as checked below. Integration and `hcont` yield Jprimal(v)+Jdual(m,w,mT)≥∫mT(uT−v(T))≥0. This proves all disclosed relaxations; no convexity, existence, PDE regularity or sign of m0 is smuggled in. This concrete formula is used by the companion solution-optimality result.

Non-vacuity: d=T=1, f(s)=s, F(s)=s²/2, H(p)=|p|²/2, v=0, uT=0, m=m0=mT=1 and w=0 satisfy every premise. The weak inequality is 0≤1/2 after moving terms to the gap side. The title and Statement specify the periodic C¹ finite-action result rather than pretending to formalize full Neumann-domain strong duality. The C¹ and terminal-density restriction is visible in the Statement; the source's larger weak trace/relaxed classes are not counted as covered. There are no compactly supported interior tests here, no claim identifying (L∞)* with L¹, and no extraction of weakly convergent subsequences from L¹ bounds. The vector flux is explicitly finite-dimensional Euclidean.

## Definitions, representatives and junk values

The semantic definitions were read in `lean/MFG/Spec/Potential/Basic.lean`, `lean/AnalysisBase/Spec/Convex/Basic.lean`, `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean` and `lean/AnalysisBase/Spec/Domains/Torus.lean`. The note's blocking paragraph saying the potential definitions remain outside Spec is stale: they have moved, as recorded in `docs/SPEC_CHANGES.md` (23 November extraction entry). No challenge was supplied; this audit makes no challenge-check claim.

* Definition body: PASS. `halfLineExtend` is F on [0,∞) and +∞ elsewhere. `conjugate` is the actual supremum of pairing minus F. `hamiltonianLagrangian H` is H*, and `perspective` applies H* at −w/m for m>0, zero at (0,0), +∞ otherwise. The sign is correct: the source calls L(v)=H*(−v), whereas Lean calls H* itself the Lagrangian and places the minus sign in its perspective. The resulting transport action is identical. `c1SpaceGrad` is the vector of the spatial derivatives, and the time derivative applies the derivative to (1,0).
* Carrier/type: PASS. The scalar functions and Euclidean flux match the PDE setting; EReal keeps infinite action visible before the explicitly justified conversion to real values. The cylinder measure is Lebesgue restricted to (0,T), times normalized Haar measure of the unit torus.
* Representative independence: PASS. `torusSection` takes representatives in (0,1]^d, and the C¹ function is invariant under every integer translation. Its derivatives inherit this invariance by differentiating the translation identity. Function values and derivatives therefore do not depend on the chosen representative. The measure is intrinsic Haar measure; no integration on all Euclidean representatives occurs.
* Characterization: PASS. These are explicit derivative, measure, supremum and piecewise definitions, not predicates merely postulating the desired inequality. The classical test bundle is exactly a globally C¹ spatially periodic extension. In particular it has no hidden PDE, bounded-energy, coercivity or zero-gap field. A function C¹ on a closed finite time cylinder can be extended across the two time faces; the global-time presentation is an extension convention, not a compact-support restriction.
* Arbitrary choice: PASS. The measurable torus representative is irrelevant by periodicity. There is no chosen maximizer, chosen derivative or zero fallback supplying a mathematical conclusion.

For all α the half-line conjugate is at least −F(z,0), hence not −∞. For all q, H*(q)≥−H(z,0), hence not −∞. Thus the explicit upper-finiteness assumptions make all `.toReal` expressions genuine real values. At m=0, finite perspective forces w=0; no division by zero is used to permit nonzero vacuum flux. At m>0 the reciprocal is genuine. The `C1PeriodicTest.contDiff` field ensures every `fderiv` in the gradients and time derivatives is a derivative, not its nondifferentiable default. On each finite cylinder, v, vₜ and ∇v are bounded, as are its terminal and initial slices, by C¹ regularity and the compact cell. Consequently `hm_int`, `hw_int`, `hm0_int`, `hmT_int` ensure all continuity-identity products are integrable. The action integrals have separate integrability hypotheses. None relies on the Bochner zero fallback.

The dimension-zero case is the one-point torus and empty spatial sum. For T≤0 the cylinder measure is zero by definition; the surviving boundary identity is still an explicit hypothesis and the result reduces to valid boundary algebra. The note explicitly allows this convention. This is not an existence claim on a negative-length time interval. There are no unmentioned constants or existential witnesses in the conclusions. All costs depend only on the displayed data and competitors.

## Mechanical warnings and limits of this audit

`python3 tools/mfg.py coherence` was run read-only for this batch. It printed no statement-specific warning and no zero-argument Prop warning for the declaration. It exited 1 for stale generated book/status editions, with three unrelated GPSM task warnings and a global report of 388 undocumented upstream declarations. This audit therefore does not certify the whole coherence gate. No Lean build or audit-record command was run.
