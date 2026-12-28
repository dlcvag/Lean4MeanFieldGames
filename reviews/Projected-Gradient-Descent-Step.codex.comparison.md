# Independent fidelity comparison: Projected-Gradient-Descent-Step

## Source reconstruction recorded before note or Lean inspection

Auditor: codex. Date: 2026-11-23. This comparison is a fresh reconstruction; no earlier comparison or seeded audit fixture was read.

Source: Ekeland–Temam (1999), Chapter VII Lemma 2.3, equation (2.53), pp. 203–204; setting pp. 194–196 and derivative/algorithm pp. 201–203. I read the scanned source pages before any note or target. The concrete setting is a bounded open simply connected Omega subset R^2, f in L2(Omega), and positive continuous a on the closure with a>=eta>0. Y=L2(Omega)^2 is a real Hilbert space. J=G* is the real convex integral J(p)=integral sqrt(a(x)^2+abs(p(x))^2). Its derivative is p/sqrt(a^2+abs(p)^2); Lemma 2.2 supplies a uniform derivative Lipschitz bound c1 depending only on eta and Omega.

Starting from p^0 in Y with div p^0=f, for each n a positive step rho_n and Dirichlet solution theta^n produce p^(n+1)=p^n+rho_n(J'(-p^n)+grad theta^n), where the increment has divergence zero and grad theta^n is orthogonal to divergence-free fields. Thus all iterates remain in the same affine feasible set. The printed phrase describing projection onto div p=f on p.203 is inconsistent with equation (2.50), which says the projected increment has div=0; the intended projection is onto the direction subspace div=0.

For every n, Lemma 2.3 concludes J(-p^(n+1)) <= J(-p^n)+(c1/2-1/rho_n)*norm(p^(n+1)-p^n)^2. No upper step-size bound is needed for this inequality; one is needed to infer decrease. The constant is uniform in n and the iterate, and rho_n may vary with n. The proof integrates the derivative along the segment, bounds the Taylor remainder by c1/2 times squared displacement, and uses orthogonality to get the exact first-order term -norm(displacement)^2/rho_n. Under the sign change x_n=-p^n this is the standard projected-gradient descent estimate on an affine subspace. The estimate itself uses only a real Hilbert space, a gradient with a Lipschitz bound, a closed direction subspace, and its orthogonal projection. Plan.md section 14 permits this functional-analysis generalization when supported by that proof; it does not automatically turn the source's concrete PDE application into a proved corollary.

## Source against note and note against Lean

Inspected the note, `Challenges/AnalysisBase/Convex/ProjectedGradient.lean:21`, and `lean/AnalysisBase/Convex/ProjectedGradient.lean:188`. Their signatures agree. The source's sign change is u=-p^n, u'=-p^(n+1), with C={u: div u=-f}. The source projection onto the divergence-free direction space becomes metric projection onto this affine feasible set. The note explicitly says it abstracts the concrete lemma to arbitrary convex C and arbitrary real Hilbert space H, and gives the analytic hypotheses instead of presuming the PDE functional. This is a permitted functional-analysis generalization under plan.md section 14, with the independent proof below. The source's concrete case is recovered for every positive step, just as Lemma 2.3 states. No new upper step bound is imposed.

The source assumes a nonempty closed affine constraint, but the reviewed theorem only assumes existence of the particular metric projection u' as input. It therefore correctly needs neither closedness of arbitrary C nor an assertion that every projection exists. The source's extra convexity of J is not needed for the one-step estimate and is not inserted here. The summary's word “decreases” must be read as the displayed quadratic estimate: actual monotonicity additionally needs c1*rho<=2. The Statement is precise about the coefficient and claims only that estimate.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe for H | typing | universe parameter only |
| H : Type | ruled | plan.md section 14, arbitrary Hilbert setting; proof below replaces the source's L2 space |
| NormedAddCommGroup H | standing | source's Hilbert norm and additive structure |
| InnerProductSpace Real H | standing | real Hilbert geometry used in the source |
| CompleteSpace H | standing | Hilbert completeness; no finite-dimensional restriction |
| C : Set H | ruled | plan.md section 14, convex feasible sets instead of the concrete affine constraint; projection proof below |
| hC : Convex Real C | ruled | plan.md section 14, convex-set generalization; variational inequality proof below |
| J : H -> Real | ruled | plan.md section 14, the same functional-analysis estimate for a general real functional; proof below |
| J' : H -> H | source | Hilbert gradient, abstracting Lemma 2.2 |
| J'' : H -> H ->L[Real] H | source | bounded linear directional derivative of the gradient |
| c1 : Real | source | one uniform second-derivative bound |
| hJ' : directional derivative of J equals inner(J'(x),v) | source | first derivative property from Lemma 2.2 |
| x : H in hJ' | source | derivative at each point of the relevant feasible set |
| x in C in hJ' | ruled | plan.md section 14, only feasible-point derivatives are needed by the segment proof below |
| v : H in hJ' | source | every direction |
| t : Real in hJ' | typing | scalar line parameter for the directional derivative |
| hJ'' : directional derivative of J' equals J''(x)v | source | second derivative property from Lemma 2.2 |
| x : H in hJ'' | source | each point of the feasible set |
| x in C in hJ'' | ruled | plan.md section 14, segmentwise use of derivatives; proof below |
| v : H in hJ'' | source | every direction |
| t : Real in hJ'' | typing | scalar line parameter |
| hc1 : norm(J''(x)) <= c1 | source | the uniform operator-norm bound |
| x : H in hc1 | source | uniformity in the point |
| x in C in hc1 | ruled | plan.md section 14, segmentwise bound suffices; proof below |
| u : H | ruled | plan.md section 14, one arbitrary feasible input replaces a specified iterate; proof below |
| u' : H | ruled | plan.md section 14, one arbitrary projected output; proof below |
| rho : Real | source | current step size |
| hrho : 0 < rho | source | positivity required by the algorithm |
| hu : u in C | source | feasible initial iterate |
| hu' : u' in C | source | feasible projected iterate |
| hproj : distance to u' equals infimum over C | ruled | plan.md section 14, metric projection onto a convex set generalizes the source's affine projection; proof below |
| w : C in hproj | typing | subtype indexes exactly the feasible points, including its membership proof |

No project-defined predicate or structure occurs in the target closure. Hilbert spaces and continuous linear maps are upstream standard structures, not a project bundle hiding additional premises.

## Independent proof of the generalization

Let d=u'-u. On the segment u+t*d, convexity keeps each point in C. The second directional derivative bound and the one-dimensional mean-value inequality imply norm(J'(u+t*d)-J'(u))<=c1*t*norm(d) for 0<=t<=1. Integrating the derivative of J along that segment, or applying the scalar derivative comparison theorem, gives

    J(u') <= J(u) + inner(J'(u),d) + (c1/2)*norm(d)^2.

No continuity of J'' is needed: differentiability on the line plus the uniform bound gives the Lipschitz estimate used here. Metric minimality of u' on convex C implies inner(u-rho*J'(u)-u',u-u')<=0. Expanding and using rho>0 gives inner(J'(u),d)<=-norm(d)^2/rho. Combining gives exactly the claimed coefficient. The argument applies to arbitrary real Hilbert spaces and convex sets, and identifies the use of the admitted abstraction in constrained gradient algorithms. The constant c1 is an input bound uniform over C, independent of u,u',rho; there is no unannounced selection or dimension-dependent constant.

## Definitions, nonvacuity, endpoints, and traps

`HasDerivAt` was inspected in Mathlib `Analysis/Calculus/Deriv/Basic.lean:131`: it is a genuine derivative predicate for the line function, not the totalized `deriv` or `fderiv`. The values J' and J'' are constrained by those predicates. In particular a nondifferentiable functional cannot satisfy them merely by setting J'=0. `ContinuousLinearMap` gives the actual bounded linear operator norm in hc1.

The real indexed infimum in hproj is not a fallback: hu' makes C nonempty, all indexed distances are nonnegative, and one indexed value is finite. I inspected `norm_eq_iInf_iff_real_inner_le_zero` in Mathlib `Analysis/InnerProductSpace/Projection/Minimal.lean:142`; its hypotheses match this use without requiring closedness. Thus hproj characterizes actual metric minimality. C is a subtype carrier only under the infimum; representatives and arbitrary choice are irrelevant.

rho=0 is excluded before division. c1>=0 follows from hc1 at u, so a negative-bound impossibility is not an unintended allowed regime. c1=0 is allowed and gives the correct affine-functional estimate. No Bochner integral, total derivative, empty infimum or nonfinite real infimum occurs. The zero functional with J'=J''=0, C=H, u'=u and rho=1 witnesses satisfiability. With J(x)=x^2/2 on Real, C=Real, c1=1, the displayed estimate is sharp for the standard step and also remains true for rho>2, when the objective may increase. This confirms the target is an error-bound inequality, not an unconditional decrease claim.

The source's incorrect description of the direction projection beside (2.49) is not repeated in the reviewed target. It should be tracked under plan.md section 10's misprint-list policy; no `paper_registry/misprints/EkelandTemam1999.md` currently exists. That ancillary source-record omission does not change this lemma's target or its valid inclusion of the printed Lemma 2.3. The root's coherence run reported no nullary-Prop warning. No build or audit-record mutation was performed here.

The genuine derivative and projection hypotheses, exact coefficient, and unrestricted positive step match the source after the disclosed, justified Hilbert/convex-set generalization.

Verdict: PASS
