# Fidelity comparison: Cylinder-First-Order-HJB-Comparison

Auditor: codex (OpenAI). Date: 2026-11-24.

## Source premises recorded before opening note, Lean or challenge

I independently read the source passages below and wrote this section before opening the note body, the production declaration or the challenge. I did not read an existing comparison of this note.

In `literature/books/GomesPimentelVoskanyan2016.pdf`, section 3.1, Proposition 3.1 (printed p. 19), the spatial domain is the unit periodic torus, the time horizon T is positive, and the diffusion parameter is nonnegative: zero is the first-order regime and positive values are the second-order regime (Chapter 1, pp. 9-10). There is one common Hamiltonian H(x,p), with no dependence on u itself. For every pair of classical functions U,V on the closed cylinder, suppose -U_t + H(x,DU) - epsilon Delta U >= 0 and -V_t + H(x,DV) - epsilon Delta V <= 0 on the cylinder before T, and U(x,T) >= V(x,T) for every x. Then U(x,t) >= V(x,t) for every point before T; the prescribed endpoint inequality includes T. The paragraph after the proposition explicitly says these are classical super- and subsolutions, smooth enough to interpret the derivatives. At epsilon=0, classical C1 regularity is sufficient. No convexity of H or Lipschitz constant in p is used by the classical extremum argument: the two gradients agree at a spatial extremum.

The proof uses U^delta = U + delta/t, not U + delta*t; I checked the page image to resolve the text extraction's ambiguous fraction. At a minimum of U^delta-V one needs DU^delta=DV and the appropriate second-derivative inequality. The printed gradient equality says DU^delta=DU, which is true but omits the needed comparison with DV. The prose also describes a minimum over [0,T) and then places it at T; the intended minimization includes the terminal boundary. These are proof-text issues, not changes to the proposition's premise or conclusion.

In `literature/books/foundations/Evans2010.pdf`, section 10.2 (printed pp. 586-587), the theorem is uniqueness of a bounded uniformly continuous viscosity solution on R^n times [0,T], with fixed T>0 and prescribed initial data g. H(p,x) satisfies, uniformly for all p,q,x,y, |H(p,x)-H(q,x)| <= C|p-q| and |H(p,x)-H(p,y)| <= C|x-y|(1+|p|), for one constant C >= 0. Its viscosity test inequalities are quantified over all smooth tests at local extrema in the interior. This is a viscosity theorem on the whole space and is not automatically a statement about only globally smooth periodic classical functions. The lemma preceding it handles extrema at the terminal time. I visually checked p. 587, including the weak inequalities and the constant bound, rather than trusting OCR.

Evans section 10.3.3 Remark (iii), printed p. 597, explains that time reversal w(x,t)=u(x,T-t) converts a terminal-value equation u_t+H(Du,x)=0 into the initial-value equation w_t-H(Dw,x)=0 with data g at time zero. The surrounding Remark (ii) reverses the viscosity inequalities appropriate to the terminal formulation. I visually checked this page as well. Thus the backward sign and choice of endpoint must be checked explicitly in a formal comparison theorem; a classical periodic specialization must not be presented as the full Evans viscosity result.

There are no existence witnesses or estimate constants in the classical comparison conclusion. The endpoint order is fixed for the same two functions being compared, and the conclusion is their order at every point of the cylinder. Periodic spatial representation and the closed time interval are standing conventions; boundedness follows from continuity on this compact cylinder. A common forcing term cancels if present. An arbitrary time-dependent H also cancels at a same-time same-point equal-gradient extremum, but this generalization needs its own proof sketch rather than an attribution to the displayed time-independent source formula.

## Verdict and source against note

Verdict: PASS

This is a correct, expressly classical first-order periodic comparison theorem. The primary mathematical source is the epsilon=0 case of GPV Proposition 3.1. The note's Statement names periodic C1 functions, writes the backward differential inequality and terminal ordering, and concludes pointwise ordering on the whole closed cylinder. Its Fidelity expressly discloses that the differential premise is imposed on `[0,T]`, although the proof only uses times strictly before T. I accept this disclosed restriction under the owner's restricted-case decision in plan.md section 7, “Restricted statements and project lemmas” (22 November 2026). It does not silently count as the full viscosity theorem in Evans or the positive-diffusion case in GPV.

The bibliography keys `GPV` and `evansPartialDifferentialEquations2010` resolve to the two inspected local books, with years 2016 and 2010 respectively. Evans is appropriate supporting context for the endpoint/time-reversal issue; its whole-space viscosity uniqueness theorem requires the additional hypotheses reconstructed above and is not the theorem formalized here. GPV's pair of inequalities relative to zero implies the note's residual ordering. Conversely the residual-order proof works directly and allows a common forcing term to cancel. Allowing arbitrary time dependence of H is a sound generalization for the concrete cylinder model in plan.md section 14, justified below. No continuity or convexity assumption on H is secretly required by the classical proof.

I separately checked standing regularity before assessing the terminal differential inequality. GPV's preface (printed p. 3) assumes classical, smooth or regular-enough solutions, and its motivating workhorse example (p. 9) has a smooth potential and continuous coupling. Proposition 3.1 does not, however, print a blanket continuity hypothesis for its general H. If H is continuous and the functions are C1 up to T, the closed-endpoint inequality follows from the earlier-time inequality by continuity. For the note's arbitrary H this inference need not hold. For example, with T=1 and d=1, take u1=0, u2=2+sin(2 pi x), and let H((t,x),p) be zero when t differs from 1 and -p_0 when t=1. The residual ordering holds for all t<1, and terminal ordering holds everywhere, but at t=1,x=0 the residual inequality would say 0 <= -2 pi. This is not a counterexample to comparison, and is not presented as a GPV regular-H example: it verifies that the note's explicitly acknowledged endpoint premise is a genuine extra condition in its generalized arbitrary-H setting. The proof below does not require it at T.

## Complete binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : Nat` | ruled | plan.md section 14, Torus trial and concrete MFG settings; the source torus dimension is retained, with the valid zero-dimensional ODE case included. |
| `T : Real` | source | Fixed terminal time horizon. |
| `hT : 0 < T` | standing | The source's positive finite horizon, explicit in the book's terminal-value convention. |
| `H : Real x UnitAddTorus (Fin d) -> (Fin d -> Real) -> Real` | ruled | plan.md section 14, concrete equations with clearly stated assumptions: time-dependent Hamiltonian on the adopted cylinder; the same-point cancellation proof below validates this generalization. |
| `u1 : C1PeriodicTest d` | source | Classical first-order subsolution candidate on the periodic cylinder. |
| `u2 : C1PeriodicTest d` | source | Classical first-order supersolution candidate on the periodic cylinder. |
| `u1.toFun : Real x EuclideanSpace Real (Fin d) -> Real` | ruled | plan.md section 14, Torus trial: globally defined Euclidean periodic representative for classical cylinder calculus. Extension beyond the time interval is justified below. |
| `u1.contDiff : ContDiff Real 1 u1.toFun` | standing | The source's classical regularity at first order; no merely measurable or viscosity candidate is hidden in this bundle. |
| `u1.periodic : forall t, IsPeriodic (fun y => u1.toFun (t,y))` | standing | Periodic spatial boundary convention of the source torus. |
| `t : Real` quantified in `u1.periodic` | ruled | plan.md section 14, Torus trial: representative is periodic at every extended time, with no equation imposed outside the cylinder. |
| `k : Fin d -> Int` in `u1.periodic` after unfolding `IsPeriodic` | standing | Every integer spatial period. |
| `y : EuclideanSpace Real (Fin d)` in `u1.periodic` | standing | Every spatial point in the periodic lift. |
| Equality `u1(t,y+cast k)=u1(t,y)` in `u1.periodic` | standing | Literal quotient invariance; no almost-everywhere substitute. |
| `u2.toFun : Real x EuclideanSpace Real (Fin d) -> Real` | ruled | plan.md section 14, Torus trial: the same adopted Euclidean representative model. |
| `u2.contDiff : ContDiff Real 1 u2.toFun` | standing | Classical first-order regularity of the second function. |
| `u2.periodic : forall t, IsPeriodic (fun y => u2.toFun (t,y))` | standing | Periodic spatial boundary convention. |
| `t : Real` quantified in `u2.periodic` | ruled | plan.md section 14, Torus trial: periodicity of the extension at every time. |
| `k : Fin d -> Int` in `u2.periodic` | standing | Every integer spatial period. |
| `y : EuclideanSpace Real (Fin d)` in `u2.periodic` | standing | Every point of the Euclidean spatial lift. |
| Equality `u2(t,y+cast k)=u2(t,y)` in `u2.periodic` | standing | Actual pointwise periodicity. |
| Coordinate index in the integer-vector casts in both periodicity fields | typing | Coordinatewise embedding of Z^d into Euclidean space. |
| `hsub`: ordering of the two backward HJB residuals | ruled | plan.md section 14, concrete cylinder equations: the source's two signed inequalities imply this ordering; the independent comparison proof below uses precisely this more general ordering. |
| `t : Real` quantified by `hsub` | source | Arbitrary time at which the differential inequality is imposed. |
| `t in Icc 0 T` within `hsub` | ruled | Owner decision in plan.md section 7, “Restricted statements and project lemmas,” 22 November 2026: the Statement and Fidelity explicitly disclose the closed-interval strengthening of the source's preterminal premise. |
| `x : UnitAddTorus (Fin d)` quantified by `hsub` | standing | Every spatial torus point, not only almost every point. |
| Coordinate index `i : Fin d` in each gradient lambda | typing | Lists the d genuine spatial partial derivatives as the momentum vector. |
| `hT_le : forall x, u1.toCylinder(T,x) <= u2.toCylinder(T,x)` | source | The terminal ordering, with the source U,V renamed as u2,u1. |
| `x : UnitAddTorus (Fin d)` in `hT_le` | standing | Terminal inequality at every spatial point. |
| Conclusion `t : Real` | source | Universal comparison time. |
| Conclusion premise `t in Icc 0 T` | source | Entire time interval: the source's preterminal conclusion plus its terminal hypothesis. |
| Conclusion `x : UnitAddTorus (Fin d)` | standing | Every spatial torus point. |
| `Cell d` representative `.val : Fin d -> Real` used by the section | typing | Coordinates of the fixed quotient representative. |
| `Cell d` property: for every `i`, `0 < val i` and `val i <= 1` | ruled | plan.md section 14, Torus trial: the adopted half-open representative cell. |
| `i : Fin d` bound in the cell property | typing | Coordinate index of the cell membership conditions. |

All three fields of each `C1PeriodicTest` are expanded separately. There is no hidden compact-support, vanishing-trace, PDE, or integrability field: `VanishesAt` and `InteriorTime` are separate predicates and are not assumed here. No additional project bundle occurs in the statement's meaning.

## Note against Lean and challenge

The production declaration is at `lean/MFG/Uniqueness/TimeDependentComparison.lean:117`, and the independent target is at `Challenges/MFG/Uniqueness/TimeDependentComparison.lean:29`. Their signatures agree: the same positive horizon, arbitrary H, two C1 periodic functions, pointwise residual ordering on the closed cylinder, terminal ordering, and pointwise comparison conclusion. The challenge imports Mathlib and `AnalysisBase.Spec.Sobolev.Cylinder`; it does not import the solution. Its `sorry` is only the target proof placeholder. This inspection is a statement comparison, not a claim to have rerun challenge checking.

The note's time and spatial derivatives match the specification. `timeDeriv` applies the genuine Fréchet derivative to `(1,0)`; `spaceDeriv i` applies it to `(0,e_i)`. `toCylinder` evaluates the lift using the cylinder section. The gradient is exactly the tuple of these spatial derivatives, with no missing coordinate or changed norm. The sign `-partial_t` and the terminal time T are correct. The result includes time zero, where a one-sided time slope is used, and time T, where the supplied ordering applies. It does not infer an initial-value comparison with the same backward sign.

## Independent proof and constant dependence

Write w=u1-u2. Suppose w(t1,x1)=epsilon>0 at some point with 0<=t1<=T. Choose delta=epsilon/(2(T+1)); it is strictly positive because T>0. The continuous periodic function v(t,x)=w(t,x)-delta(T-t) has a positive value at that point and attains its maximum on the compact time interval times the torus. Let (t0,x0) be a maximizing point. Terminal ordering gives v(T,x)<=0, so t0<T. Spatial criticality gives D u1(t0,x0)=D u2(t0,x0). For every small positive h, v(t0+h,x0)<=v(t0,x0), including when t0=0, hence partial_t w(t0,x0)+delta<=0. At the same point, the residual inequality and the equality of gradients cancel H exactly, giving partial_t w(t0,x0)>=0. These inequalities contradict delta>0. Thus no positive value of w exists.

This verifies the full generality stated in Lean, including arbitrary and possibly discontinuous H: H is evaluated at exactly the same time, point and momentum in the cancellation. No limiting value of H is taken. It also verifies the residual-order formulation rather than only separate subsolution/supersolution equations. Periodicity supplies compact spatial maximization without any physical spatial boundary. The proof in the file implements this argument on a closed fundamental cube and translates its maximum to a global spatial maximum using integer shifts; that is sufficient even if the chosen cube point lies on a face.

A globally C1 representative does not introduce an equation or boundary condition outside [0,T]. For a C1 function up to the faces, a C1 extension can be made near time zero by `3u(-t,x)-2u(-2t,x)` and near T by `3u(T-h,x)-2u(T-2h,x)` for t=T+h; the values and first derivatives match at the faces. Smooth time cutoffs extend these local extensions to all times, preserving spatial periodicity. Thus the adopted global representative model is appropriate for the source's closed-cylinder classical data. This argument concerns the regularity convention, not an assertion about nonsmooth viscosity solutions.

There are no constants or existential witnesses in the theorem's conclusion. The proof's epsilon depends on a hypothetical violating point, delta depends on epsilon and T, and the maximizing point depends on the two functions and the barrier. None is asserted as a uniform estimate or as independent theorem data. The theorem does not claim existence of HJB solutions or their smoothness.

## Definitions, vacuity, junk values and known traps

The function bodies have the intended meanings: `C1PeriodicTest` is a C1 periodic Euclidean function, the section only selects a torus representative, and the directional evaluations of `fderiv` give the classical coordinate derivatives. Their carriers are the full time-space lift and the torus cylinder, as needed. These are well defined independently of representatives: differentiating the periodicity identity shows that first derivatives are periodic too, so changing the selected lattice representative changes neither values nor derivatives. The body characterizes classical periodic functions, not merely a predicate consistent with them. No arbitrary solution choice or default zero value is used.

A concrete nonvacuous instance is T=1, H=0 and u1=u2=0, with globally C1 constant representatives and literal spatial periodicity. One may also take distinct ordered constants. The zero-dimensional case reduces to the scalar time comparison and remains true: no nonempty coordinate index is required to state the theorem. The endpoint T=0 is excluded in accordance with the positive-horizon convention; the trivial singleton-time statement is not needed for the intended evolution problem.

Because both functions carry actual C1 regularity, `fderiv` is never exploited at a nondifferentiable point. There are no integrals, no fractional powers, and no division in the public statement. The proof's only barrier division is by 2(T+1)>0, so it has no zero-denominator case. The source's delta/t barrier is not used at zero; the linear barrier and right slope address that endpoint directly. The spatial target is finite-dimensional real space, so no missing Banach-space assumption arises. There is no compact-support density claim, L-infinity dual representation, weak-L1 compactness claim, or weak solution in disguise.

The comparison is a substantive classical HJB result, rather than a vacuous algebraic substitute. Its restricted first-order, classical and periodic scope is visible in the title/Statement and the citations; it must not be credited as a proof of second-order comparison or the full Evans viscosity theorem. The source proof-text issues recorded in the premises do not alter its theorem statement or the formal theorem; only this requested comparison file was authorized for writing, so no misprint registry or note was changed.

## Mechanical warnings and verification scope

The parent auditor ran `python3 tools/mfg.py coherence` read-only on 2026-11-24 against the existing exported declarations. It printed no mechanical warning for this note or its target declaration, including no nullary-Prop warning. The global command exited 1 for unrelated coherence failures; this report does not claim that the whole repository passed. Inspection of the statement's project definitions found no hidden nullary proposition or fixed unproved theorem used as a premise. No Lean rebuild, audit record, approval/review command or git write was performed. This comparison was independently rewritten after source reconstruction without opening the prior comparison.
