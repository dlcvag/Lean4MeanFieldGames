# Fidelity comparison — codex, 2026-11-24

## Source premises reconstructed before opening note body or Lean

The citation keys were read alone to locate the sources. This section was written before inspecting the note body, implementation, or challenge.

Primary source: `literature/papers/GomesRicciardi2026/final_version.tex`, Problem `problem_mfg`, Problems `var1`–`var2`, Assumption `hp`, Proposition `dualityA`, Theorem `thm:duality`, Proposition `reverse`. The ambient domain Ω⊂ℝᴺ is bounded and Lipschitz, T>0; H(x,p) is continuous, differentiable and strictly convex in p, and f(t,x,m) is continuous and strictly increasing for m≥0, with superlinear polynomial growth. Initial density m₀≥0, terminal cost uT and boundary influx j≥0 are prescribed; later full relaxed-existence results impose additional geometry and positivity. F(t,x,m)=∫₀ᵐf(t,x,s)ds for m≥0, +∞ otherwise; F* is the supremum over m≥0, H* the momentum conjugate and L(x,v)=H*(x,−v). In `var1`, all C¹ v with v(T)=uT compete for I(v)=∫F*(−vₜ+H(x,∇v))−∫v(0)m₀−∫boundary jv. In `var2`, all integrable pairs (m,w), m≥0, satisfying the distributional continuity equation, initial data and −w·ν=j compete for M(m,w)=∫[mL(w/m)+F(m)]+terminal pairing. The perspective is zero at (m,w)=(0,0) and +∞ at m=0,w≠0; it is not arbitrary division by zero. Weak duality is I(v)+M(m,w)≥0 for every admissible pair. A solution has w=−mHₚ(x,∇u) and −uₜ+H=f(m), with vacuum complementarity for weak solutions. Proposition `reverse` says the associated pair and potential minimize their corresponding objectives over the full relaxed competitor classes; the classical pointwise version is a restricted case, not an existence result. All variables are universally quantified after fixing the data; there are no unspecified constants in weak duality or optimality.

## Source against note; note against Lean

Verdict: PASS — the three conclusions are actual zero-gap, primal-optimality and dual-optimality statements for the precisely stated classical periodic class.

The source's converse optimality proof (`reverse`) is the relevant argument: Fenchel equality at a solution plus weak duality against every competitor. The note explicitly uses a C¹ periodic potential, the flux −m dH(∇u), terminal and Hamilton–Jacobi complementarity, and a genuine weak continuity identity for every C¹ periodic test. It discloses that competitors on the dual side need only satisfy this identity against u. That larger competitor class strengthens the comparison; it does not weaken the original transport optimum. The note does not claim construction of a solution or optimality against all BV primal potentials. Its C¹ setting and real finite-action costs are stated in full. Production at `lean/MFG/Potential/ClassicalOptimality.lean:213` has all three conjuncts, including every competitor integrability premise printed in the note.

The local Gomes–Ricciardi TeX contains the cited mechanism under labels `teo:ex_mfg` and especially `reverse`; its numbering is not reliably described by the note's §3.1/§6 page locators. The secondary GPV locator “§1.2.4, pp.10–11” does not exist in the available book, whose chapter-1 contents and these pages concern §1.1.1, optimal control. This should be corrected; it is not used as evidence for the exact theorem. The primary source and the independent argument below support the disclosed classical periodic version. The source proves a broader relaxed variational statement; this note covers the displayed classical class only.

## Binder table

For periodic and scalar-analytic generalizations, the applicable recorded rule is plan.md section 14; the torus/cylinder choice is also recorded in docs/SPEC_CHANGES.md (3 November 2026, D1–D4). The full independent proof below verifies those generalized claims.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `d : ℕ` | standing | Finite spatial dimension. |
| `T : ℝ` | ruled | plan.md section 14; explicit empty-cylinder extension when T≤0. |
| `f` | source | Pointwise coupling. |
| `F` | ruled | plan.md section 14; primitive up to an additive constant, which cancels in the gap. |
| `H` | ruled | plan.md section 14; pointwise Hamiltonian without global growth conditions, replaced by explicit finite action. |
| `dH` | source | Momentum gradient. |
| `m0` | ruled | plan.md section 14; integrable initial datum, with continuity and nonnegativity of the evolving density providing any necessary positivity. |
| `mT` | source | Nonnegative terminal density. |
| `uT` | ruled | plan.md section 14; terminal cost with explicit integrable pairing. |
| `m` | source | Density. |
| `u : C1PeriodicTest d` | ruled | plan.md section 7 (decision of 22 November 2026), restricted-case ruling of 22 November, and §14; the note expressly says classical C¹ periodic potential. |
| `u.toFun` | typing | Euclidean lift. |
| `u.contDiff` | source | Classical C¹ regularity in this case of the source's verification argument. |
| `u.periodic` | ruled | docs/SPEC_CHANGES.md D1–D4 and plan.md section 14; periodic spatial setting. |
| `t` in periodicity | typing | Every time. |
| `k` in periodicity | typing | Every integer lattice shift. |
| `x` in periodicity | typing | Every Euclidean lift point. |
| `hf_mono` | source | Strictly increasing coupling. |
| `z` in `hf_mono` | standing | Arbitrary pointwise parameter. |
| `hF_deriv` | source | Actual primitive derivative on [0,∞). |
| `z` in `hF_deriv` | source | Every point. |
| `s` in `hF_deriv` | source | Every density value. |
| `0 ≤ s` in `hF_deriv` | source | Density half-line. |
| `hH_conv` | ruled | plan.md section 14; non-strict convexity suffices for Fenchel equality, as proved below. |
| `z` in `hH_conv` | standing | Pointwise parameter. |
| `hH_diff` | source | Actual Fréchet derivative, specified by the gradient. |
| `z` in `hH_diff` | source | Every parameter. |
| `p` in `hH_diff` | source | Every momentum. |
| `hm_nonneg` | source | Nonnegative density a.e. |
| `hmT_nonneg` | source | Nonnegative terminal density a.e. |
| `huT_comp`, terminal inequality | ruled | plan.md section 14; stated subterminal extension, justified below. |
| `huT_comp`, equality if mT>0 | ruled | plan.md section 14; equality of weighted terminal pairings is exactly what optimality needs. |
| `hHJ_comp`, HJ inequality | source | Vacuum complementarity of the source. |
| `hHJ_comp`, HJ equality if m>0 | source | Positive-density Hamilton–Jacobi equation. |
| `hconj_u_fin` | source | Finite primal action. |
| `hcont` | source | Weak continuity equation including initial/terminal pairing. |
| `v : C1PeriodicTest d` within `hcont` | ruled | docs/SPEC_CHANGES.md D1–D4, plan.md section 14; every periodic classical test. |
| `v.toFun` within `hcont` | typing | Test lift. |
| `v.contDiff` within `hcont` | source | C¹ testing of continuity equation. |
| `v.periodic` within `hcont` | ruled | docs/SPEC_CHANGES.md D1–D4. |
| `hm_int` | source | Integrable density. |
| `hw_int` | source | Integrable solution flux −m dH(∇u). |
| `hF_int` | source | Integrable coupling action. |
| `hpersp_int` | source | Integrable transport action. |
| `hconj_u_int` | source | Integrable primal action. |
| `hm0_int` | source | Integrable initial datum. |
| `hmT_int` | ruled | plan.md section 7 (decision of 22 November 2026) restricted-case ruling; the note explicitly uses a terminal density rather than a general measure trace. |
| `huTmT_int` | source | Finite terminal pairing. |
| competitor `v` in primal conclusion | ruled | plan.md section 7 (decision of 22 November 2026) restricted-case ruling; the Statement explicitly quantifies over C¹ periodic competitors. |
| competitor `v.toFun` | typing | Lift field. |
| competitor `v.contDiff` | source | C¹ primal admissibility. |
| competitor `v.periodic` | ruled | docs/SPEC_CHANGES.md D1–D4 and plan.md section 14. |
| competitor `v(T) ≤ uT` | ruled | plan.md section 14; disclosed subterminal extension. |
| competitor conjugate `< ⊤` | source | Finite primal action. |
| competitor conjugate `.toReal` integrable | source | Genuine finite cost. |
| dual competitor `m'` | source | Arbitrary candidate density. |
| dual competitor `w'` | source | Arbitrary candidate flux. |
| dual competitor `mT'` | ruled | plan.md section 7 (decision of 22 November 2026) restricted-case ruling; explicitly a terminal density. |
| `m' ≥ 0` a.e. | source | Density sign. |
| `mT' ≥ 0` a.e. | source | Terminal density sign. |
| competitor perspective `< ⊤` | source | Finite transport action and vacuum rule. |
| competitor continuity identity against u | ruled | plan.md section 14; a weaker premise giving a larger competitor class, proved below. |
| `Integrable m'` | source | L¹ transport density. |
| `Integrable w'` | source | L¹ transport flux. |
| `Integrable (F(m'))` | source | Finite coupling action. |
| integrable competitor perspective `.toReal` | source | Finite transport action. |
| `Integrable mT'` | ruled | plan.md section 7 (decision of 22 November 2026) restricted-case ruling; density trace representation. |
| `Integrable (uT mT')` | source | Genuine terminal cost. |
| cylinder a.e./integration variable `z` | typing | Variable of cylinder measure. |
| torus a.e./integration variable `x` | typing | Variable of Haar measure. |

Repeated C¹ bundle fields have the same meanings in each quantified test. There are no other project bundle fields. `w` is an explicitly defined expression, not a further premise or independently chosen flux.

## Independent proof of the exact statement

At the prescribed flux w=−m dH(p), p=∇u, the conjugate supporting equality H*(dH(p))=dH(p)·p−H(p) follows from convexity and the actual derivative. Thus the flux Fenchel defect vanishes and its perspective is finite; at m=0 both m and w vanish and the defined action is zero. For the coupling, positive-density HJ equality gives Fenchel equality by the supporting inequality at m; at m=0 the inequality α≤f(0) gives F*(α)=−F(0), again zero defect. Adding the two equalities and integrating gives zero gap after testing continuity with u. Terminal complementarity gives mT u(T)=mT uT a.e., including mT=0.

For a primal competitor v, weak duality with the fixed solution transport pair gives Jprimal(v)+Jdual(solution)≥0; subtract zero gap. For a dual competitor (m',w',mT'), weak duality with the fixed u uses only its one displayed continuity identity against u, and gives Jprimal(u)+Jdual(competitor)≥0; subtract zero gap again. These are exactly both universally quantified inequalities in Lean. They justify the disclosed generalizations and show that no conclusion is hidden inside `hcont`: continuity is a linear transport constraint, not a variational optimality hypothesis.

Non-vacuity: d=T=1, f(s)=s, F(s)=s²/2, H(p)=|p|²/2, dH(p)=p, u(t,x)=1−t, uT=0, m=m0=mT=1 and w=0. The continuity identity follows from the fundamental theorem of calculus for any periodic C¹ test. Both defects vanish, Jprimal=−1/2 and Jdual=1/2. Every integrability premise holds on the finite cylinder and compact torus. Vacuum data m=m0=mT=0, u=0 and uT=0 provide a second non-vacuous case.

This target is actual simultaneous optimality rather than a small lemma substituted for it; it is still explicitly the classical class, not the paper's full BV existence theory. No interior-support assertion, false L∞ duality identification or L¹ weak-compactness claim is present. The vector flux and Hamiltonian derivative are explicitly Euclidean and finite-dimensional.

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
