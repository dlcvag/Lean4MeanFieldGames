# Fidelity comparison: Hopf-Lax-Ae-Solution

Auditor: codex (OpenAI). Date: 2026-11-24. Independent source reconstruction was written before opening the Lean declaration or challenge. Only citation metadata was used to locate the sources; no other comparison or seeded-test expectations were read.

## Source premises and quantifiers (recorded first)

Source checked: Lawrence C. Evans, *Partial Differential Equations*, second edition, local `literature/books/foundations/Evans2010.pdf`, printed pp. 123–129 (PDF pp. 139–145), bibliography key `evansPartialDifferentialEquations2010`. Section 3.3.2 assumes a finite-dimensional Euclidean space R^n (positive integer n in the book), a smooth convex superlinear Hamiltonian H:R^n→R, its Legendre transform L=H*, and a globally Lipschitz initial datum g:R^n→R. L is finite, convex and superlinear; H=L*. The Hopf–Lax expression is u(x,t)=inf_y {t L((x-y)/t)+g(y)} for all x and every t>0, with continuous extension g at t=0. These are global hypotheses, not only hypotheses at a minimizer.

Theorem 6 (p.128) states that u is Lipschitz continuous, differentiable almost everywhere on R^n×(0,∞), satisfies u_t+H(Du)=0 there almost everywhere, and equals g at t=0. Lemma2 makes the Lipschitz constant global in space and nonnegative time, depending on the Lipschitz constant of g and H (equivalently L), not on x or t. No differentiability of g is assumed.

## Comparison and verdict

Verdict: PASS

The note and Lean give all three conclusions of Evans's Theorem6: global Lipschitz continuity on nonnegative time, actual joint differentiability and the PDE almost everywhere at positive time, and attainment of the initial datum. No assumed differentiability or assumed PDE has replaced the substantive conclusion. The nonsmooth convex Hamiltonian extension and n=0 case are valid for the reasons below.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | ruled | `plan.md` section 14, concrete Euclidean setting; n=0 extension checked explicitly below. |
| `H : EuclideanSpace ℝ (Fin n) → ℝ` | source | The source's finite Hamiltonian. |
| `g : EuclideanSpace ℝ (Fin n) → ℝ` | source | Initial datum. |
| `K : NNReal` | standing | Nonnegative constant witnessing the standing Lipschitz hypothesis (20). |
| `hH : ConvexOn ℝ univ H` | source | Convexity in (19). |
| `hs : Superlinear H` | source | Superlinear growth in (19). |
| `hg : LipschitzWith K g` | source | Equation (20). |
| `L` in the conclusion's `let` | standing | Defined dual H*, not a new arbitrary input or extra hypothesis. |
| `q` in the definition of L | standing | Arbitrary dual/spatial vector. |
| `w` in the conjugate supremum | standing | All vectors in the supremum defining H*. |
| `C : NNReal` in `∃ C` | source | Existence of a nonnegative Lipschitz constant; uniform in spacetime. |
| `z` in `LipschitzOnWith`'s function/domain | typing | Pair representation of space and time. |
| `z : R^n × R` in the almost-everywhere clause | source | Almost every spacetime point for product Lebesgue measure. |
| `0 < z.2` | source | Restriction to positive time from Theorem6. |
| `p : R^n` in `∃ p` | source | Actual spatial component of the derivative at z. |
| `ut : ℝ` in `∃ ut` | source | Actual temporal component of the derivative at z. |
| `y` in the map supplied to `HasFDerivAt` | typing | The variable of the same spacetime function u. |
| `x : R^n` in the final `∀ x` | source | Initial equality at every spatial point. |
| `y` in the `hopfLaxInf` minimization | standing | Whole-space minimization from (21). |
| `q` in `Superlinear H` | source | Variable tending to infinity in norm. |
| `Superlinear`'s `Tendsto` predicate | source | Exactly the norm-superlinear condition, with no hidden conjunct. |
| `conjugate`'s ambient `E`, real normed-group and normed-space parameters, specialized to R^n | typing | Canonical representation of the source's finite Euclidean dual pairing. |
| `conjugate`'s `f`, specialized to `w ↦ (H w : EReal)` | standing | The same finite Hamiltonian in an extended-real carrier. |
| `conjugate`'s dual argument, specialized to `innerSL ℝ q` | standing | The Euclidean pairing appearing in the source Legendre transform. |
| Canonical finite-dimensional Euclidean, product norm and volume instances | typing | Representation of the source space, equivalent product norm and Lebesgue measure. |

No project-defined bundle occurs. `Superlinear`, `hopfLax`, `hopfLaxInf` and `conjugate` were unfolded; none includes a hidden theorem or arbitrary proof field. Their parameters are accounted for above. `HasFDerivAt`, continuous linear maps and the Lebesgue measure are upstream objects, not project hypotheses with unexamined fields.

**Independent proof sketch; justification for omitted smoothness.** A finite convex H on R^n is continuous. Superlinearity makes p↦⟨q,p⟩−H(p) tend to −∞ for each fixed q, hence its supremum is finite and attained. L=H* is convex, finite and continuous. To see L is superlinear, for any A>0 choose p=Aq/‖q‖; boundedness of H on the radius-A sphere gives L(q)≥A‖q‖−M_A. Biconjugacy H=L* follows from the supporting-hyperplane theorem for finite continuous convex functions. These facts require no smoothness of H.

For each t>0, the same coercive estimate using K+1 proves that u(x,t)'s infimum is bounded below and attained. Shifting minimization variables shows spatial Lipschitz constant K. The dynamic-programming identity follows by convexity and splitting a straight displacement between two time intervals. Comparing with the same spatial point and using the finite maximum of K‖v‖−L(v) bounds time differences by A|t−s|, with A determined by L,K; it also gives convergence to g at zero. Thus u is globally Lipschitz on R^n×[0,∞). Rademacher yields joint differentiability almost everywhere in the positive-time open set. At such a point with derivative (p,ut), the forward competitor of velocity v gives ut+⟨p,v⟩≤L(v) for every v, hence ut+H(p)≤0. Following the straight segment to an actual minimizer backwards in time gives the reverse inequality. Therefore ut+H(p)=0. This supplies the audit's own proof of the disclosed generalization within the concrete Euclidean setting allowed by `plan.md` section 14.

For n=0, H and g each have one value, H*=−H(0), and u(0,t)=g(0)−tH(0) for t>0. It is globally Lipschitz on t≥0, differentiable at positive time with ut=−H(0), and the PDE holds. The empty norm-infinity filter for `Superlinear` therefore admits a true degenerate case, not a vacuous PDE.

**Source against note.** Theorem6 on printed p.128 and the preceding differentiability theorem on pp.127–128 were checked. The note keeps all three conclusions and correctly advertises the nonsmooth extension and dimension zero. Choosing the product max norm in Lean only changes a Lipschitz constant by norm equivalence; the source does not prescribe its numerical value. Extending u by g for t<0 is stated and has no role in the conclusions, since positive-time points have neighborhoods contained in positive time.

**Note against Lean.** In `lean/PDEBase/HamiltonJacobi/HopfLaxSolution.lean:436`, `HasFDerivAt` is concluded for the whole spacetime function, and `(innerSL ℝ p).coprod (ut • id)` acts on (v,τ) as ⟨p,v⟩+utτ. The equation uses H(p), not H(ut), a selected coordinate, or a totalized derivative. The almost-everywhere quantification is with respect to ordinary product volume, with positive time as an implication, exactly equivalent to almost everywhere on the positive half-space. The initial clause is universally quantified in x. No challenge is assigned; this review makes no claim of a fresh challenge check or compilation.

**Definitions.** Body: PASS—`conjugate f p=⨆ w, p(w)−f(w)`, `Superlinear` is the norm-infinity limit, and positive-time `hopfLax` is the stated infimum with the announced extension otherwise. Carrier/type: PASS—the dual begins EReal-valued but its value is finite under hH,hs before `.toReal`; u is real-valued for the stated data. Representatives: PASS—there are no quotient representatives. Characterization: PASS—finite conjugacy and nonempty, bounded-below infima give the actual Legendre transform and variational value. Choice: PASS—supremum/infimum values are uniquely determined; optimizer choices and derivative encodings do not alter u. The canonical `innerSL` pairing has no arbitrary basis choice.

**Vacuity and junk.** H(p)=‖p‖²/2 and g=0 are concrete admissible data; for example u=0 solves the PDE for every positive time. Superlinear growth excludes the `.toReal` infinity fallback. The coercive lower bound excludes the real-`iInf` fallback. The denominator t is used only in the branch t>0. For n>0 the growth filter eventually avoids q=0; n=0 was computed separately. `HasFDerivAt` supplies genuine derivatives instead of admitting junk `fderiv=0`. The domain t>0 has positive product Lebesgue measure, including in n=0, so the a.e. assertion is substantive. There is no integral in the statement.

**Constant and witness dependence.** The existential C is outside all space/time quantifiers. The signature permits dependence on H,g,K,n; the inspected construction in fact uses L=H*,K,n and not the values of g or the point/time, which matches Lemma2. The a.e. p and ut occur inside the point quantifier and may depend on that point and the data; at differentiability points they are the unique derivative components. The source has precisely these dependencies.

**Readability, target, known traps.** This is full a.e. existence with genuine differentiability and initial attainment; it does not claim uniqueness among all a.e. solutions (which Evans's next example shows false). The real finite-dimensional target has the structure needed for Rademacher and the inner-product representation. No compact-support-on-restriction, L∞ duality, or L¹ weak-compactness inference occurs. The relevant finite-dual and infimum traps have been checked explicitly.

## Mechanical warnings

The coordinator ran read-only `python3 tools/mfg.py coherence`; I read its complete output in `/tmp/lean4mfg-audit-coherence.txt`. It exited 1 because the built book and status editions are out of date. Its three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, and it reports 388 upstream declarations without notes in aggregate. None names this statement or its project definitions; there is no nullary-`Prop` warning for it. This is not a claim that global coherence passed or that all 388 upstream declarations were audited. No book generation, build, audit registration or non-comparison edit was performed for this review.
