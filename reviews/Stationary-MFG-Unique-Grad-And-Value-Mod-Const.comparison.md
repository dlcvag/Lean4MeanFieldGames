# Fidelity comparison: Stationary-MFG-Unique-Grad-And-Value-Mod-Const

Auditor: codex. Date: 2026-11-29.

## Source premises recorded before opening Lean or challenge

Local GPV §1.1.5, printed p.13, (1.22)–(1.24), concerns every pair of classical solutions of the time-dependent quadratic MFG with common initial density and terminal value. Densities are nonnegative probability densities; diffusion epsilon≥0 and the spatial setting is periodic (or whole space with suitable behavior). Subtract equations, multiply by density/value differences, and integrate by parts. The pairing derivative is minus the coupling pairing minus the integral of (m1+m2)|Du1-Du2|²/2. Strict Lasry–Lions monotonicity makes the density unique. This is not a printed general-Hamiltonian stationary theorem. Independently, plan.md §14, Representative MFG target, explicitly specifies the stationary torus system: nu>0, u C², m continuous nonnegative of mass one, H C¹ convex in p, strict coupling monotonicity, HJB and weak FP for every C² periodic test. For every two such solutions the target is m1=m2; the plan says fuller uniqueness requires a separate statement.

The citation locators above were collected from note metadata/fidelity lines only; the substantive note and Lean comparison follows after this source-first record. No substantive text or reasoning from another comparison was consulted. A later filename-selection command checked author/date prefixes of review files and printed note contents only; it did not display other comparison arguments.

## Binder and hypothesis table

Each row classifies a binder or hypothesis; the explanation includes its nested quantifiers. Fields of project bundles are expanded below. `ruled` classifications use the concrete-setting generalization policy in plan.md section 14 and the independent proof sketch in this comparison; they do not claim a new owner decision.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| d : ℕ | ruled | plan.md section 14: Concrete torus; includes d=0. |
| ν : ℝ | ruled | plan.md section 14: Arbitrary sign in pairing/density because diffusion cancels; full theorem retains nonnegative sign. |
| hν : 0 ≤ ν | standing | Comparison uses the diffusion sign. |
| H₀ | ruled | plan.md section 14: General separated Hamiltonian replacing the source quadratic one. |
| DpH₀ | ruled | plan.md section 14: Supplied vector field; supporting inequalities identify a subgradient where imposed. |
| F : ℝ^d → ℝ → ℝ | excess | Scalar local coupling, excluding the general density-function dependence explicitly covered by GPV. |
| u₁ | source | Universally quantified candidate component. |
| u₂ | source | Universally quantified candidate component. |
| m₁ | source | Universally quantified candidate component. |
| m₂ | source | Universally quantified candidate component. |
| lam₁ | source | Universally quantified candidate component. |
| lam₂ | source | Universally quantified candidate component. |
| hu₁_per | standing | Integer periodic value function. |
| hm₁_per | standing | Integer periodic density; unused in pairing algebra but part of torus setting. |
| hu₁_reg | standing | C² value function. |
| hm₁_cont | standing | Continuous density. |
| hm₁_pos | excess | For every x, m(x)>0; stronger than nonnegativity, disclosed as needed for gradient uniqueness. |
| hm₁_mass | standing | Cell mass equals one. |
| hu₂_per | standing | Integer periodic value function. |
| hm₂_per | standing | Integer periodic density; unused in pairing algebra but part of torus setting. |
| hu₂_reg | standing | C² value function. |
| hm₂_cont | standing | Continuous density. |
| hm₂_pos | excess | For every x, m(x)>0; stronger than nonnegativity, disclosed as needed for gradient uniqueness. |
| hm₂_mass | standing | Cell mass equals one. |
| hH₀_cont | ruled | plan.md section 14: For every C² u, H₀(x,Du(x)) is continuous; enough for all compositions in the sketch. |
| hDpH₀_cont | ruled | plan.md section 14: For every C² u and coordinate i, DpH₀(x,Du(x))_i is continuous. |
| hF_cont | ruled | plan.md section 14: For every continuous m, F(x,m(x)) is continuous; prevents junk integrals. |
| hH₀_strict_conv | ruled | plan.md section 14: For every x,p,q (p≠q), strictly positive supporting remainder; generalization of quadratic H. |
| hF_strict | ruled | plan.md section 14: Only the given pair: existence of x with m₁(x)≠m₂(x) implies positive coupling integral. |
| hHJB₁ | ruled | plan.md section 14: For every x, stationary equation with the sign +lam. |
| hFP₁ | ruled | plan.md section 14: Weak equation for every real function φ satisfying the next two premises. |
| hFP₁: φ | standing | Arbitrary test function. |
| hFP₁: IsPeriodic φ | standing | Every integer-periodic test. |
| hFP₁: ContDiff ℝ 2 φ | standing | Every C² test, including u₁-u₂. |
| hHJB₂ | ruled | plan.md section 14: For every x, stationary equation with the sign +lam. |
| hFP₂ | ruled | plan.md section 14: Weak equation for every real function φ satisfying the next two premises. |
| hFP₂: φ | standing | Arbitrary test function. |
| hFP₂: IsPeriodic φ | standing | Every integer-periodic test. |
| hFP₂: ContDiff ℝ 2 φ | standing | Every C² test, including u₁-u₂. |
| IsPeriodic: k : Fin d → ℤ | standing | Every integer translation. |
| IsPeriodic: x | standing | Every Euclidean point. |
| partialDeriv: d | typing | Dimension inherited from the statement. |
| partialDeriv: i : Fin d | typing | Every coordinate direction. |
| partialDeriv: f | typing | The differentiated function, inherited from u or a test. |
| partialDeriv: x | typing | Derivative evaluation point. |
| spatialGrad: d | typing | Coordinate assembly; inherited d; no added hypothesis. |
| spatialGrad: u | typing | Coordinate assembly; inherited u; no added hypothesis. |
| spatialGrad: x | typing | Coordinate assembly; inherited x; no added hypothesis. |
| spatialLaplacian: d | typing | Classical Hessian trace; inherited d; no added hypothesis. |
| spatialLaplacian: u | typing | Classical Hessian trace; inherited u; no added hypothesis. |
| spatialLaplacian: x | typing | Classical Hessian trace; inherited x; no added hypothesis. |
| euclideanCell: d | standing | Unit periodic cell in dimension d. |
| euclideanCell: x | standing | Candidate point in the unit cell. |
| euclideanCell: i | standing | Every coordinate obeys 0 < x_i ≤ 1. |

## Source → note → Lean

The actual production signature and the human Statement agree, including all composition-continuity quantifiers, signs, cell integrals and equality meanings. There is no challenge. The cited GPV argument is time dependent and quadratic; the note explicitly calls this a stationary counterpart, and plan.md section 14 authorizes the concrete representative stationary system. The proof below verifies the mathematical extension rather than treating the analogy as a proof.

A remaining source-coverage defect is the restriction to scalar local F(x,r). GPV p.13 expressly treats nonlocal F(x,m) on probability measures and says the local case is analogous. The plan's symbolic F(x,m) alone does not resolve the local/nonlocal representation. Here F only receives m(x), not m as a function. Neither the title “separated” (which does not mean local) nor Fidelity identifies the lost nonlocal branch and says this note proves less. The section 7 restricted-case exception therefore does not apply as written.

Counterexample to coverage: on T¹ let a(x)=1+sin(2πx), K(x)=1+Σ_(n≥1)2^(-n²)cos(2πnx), and ℱ[ρ](x)=∫K(x-y)dρ(y)+a(x)∫a(y)dρ(y). The rapidly decaying Fourier coefficients make ℱ a smooth-output operator on all probability measures. Its monotonicity pairing on a difference δρ is a sum of strictly positive Fourier weights times squares, plus (∫a dδρ)²; it is strictly positive for distinct measures since equal Fourier coefficients determine a measure. Take smooth densities ρ₁=1 and ρ₂=1+(1/2)sin(2πx). At x=0 their values both equal 1, the K-convolution difference is zero, but the rank-one term differs by 1/4. Thus no local scalar F(x,r) represents ℱ on both densities. This is a concrete source-admissible coupling excluded by the local signature, not a counterexample to uniqueness for that restricted signature.

There is also a separate strict-positivity restriction: the plan's representative target only asks m≥0 and only concludes density uniqueness; GPV's time-dependent theorem also does not require positive density everywhere. The note explains why positivity helps the stronger stationary conclusion, but it does not identify the result as an unprinted project lemma (`project-lemma` tag absent) or state the source theorem and that the scope differs. The section 7 exception cannot be replaced by an author-proposed strengthening. A concrete source admissible zero-density example is the first-order time-dependent equation with m(x,t)=1-cos(2πx), u=0, F(x,r)=r-(1-cos(2πx)), initial density that m and terminal value zero. The coupling is strictly monotone and the solution is smooth of mass one, but the new positivity premise fails at x=0.

## Independent proof sketch and dependencies

Put w=u₁-u₂, δm=m₁-m₂, δλ=λ₁-λ₂. Test both FP equations with w and subtract. The result is ∫[-νδm Δw+(m₁DpH₁-m₂DpH₂)·Dw]=0. HJB gives -νΔw=δF-δH-δλ. Equal mass cancels δλ∫δm, yielding exactly the displayed pairing. There is no derivative assumption on DpH needed for this identity, since it is used as the supplied drift in weak form. All ν terms cancel, explaining why the first two theorems allow negative ν.

Rewrite the Hamiltonian part as m₁[H(p₂)-H(p₁)-DpH(p₁)·(p₂-p₁)] + m₂[H(p₁)-H(p₂)-DpH(p₂)·(p₁-p₂)]. Both terms are nonnegative. If the densities differ, hF_strict makes the first integral positive, contradicting the zero pairing. Thus m₁=m₂. Continuous periodic functions are determined by their a.e. cell values, so pointwise equality is legitimate. The supporting inequality for every p,q really implies convexity: each value is the supremum of its supporting affine functions. With continuous selected subgradient in momentum it also identifies the classical derivative; no false arbitrary-gradient conclusion is used.

For the full theorem, apply the maximum-point HJB argument to get λ₁=λ₂ once the density is fixed. The nonnegative Bregman integrand has zero integral. It is continuous; if positive at an interior point, it would have positive integral on a small ball. Thus it vanishes on the open cell. Positive m and strict supporting inequalities force Du₁=Du₂ there, then continuity and periodicity extend equality everywhere. A C¹ function with zero gradient on connected R^d is constant; take c=u₁(0)-u₂(0). At d=0 the gradient is the unique empty vector and the constant assertion is immediate. This proves the stronger mathematical theorem. The witness c may depend on the two value functions; it is not a data-uniform bound or an existence assertion for a solution.

## Definitions, nonvacuity and junk values

The project closure is `IsPeriodic f := ∀ k:Fin d→ℤ, ∀ x, f(x+k)=f(x)`; `partialDeriv i f x := fderiv ℝ f x (e_i)`; `spatialGrad` is the Euclidean vector of these partials; and `spatialLaplacian` is their iterated diagonal sum. These are actual coordinate derivatives under C² assumptions. Their only auxiliary binders are the dimension, function, evaluation point, coordinate index, and integer translation vector; no analytic premise is hidden. Periodicity is independent of a representative since integer translates have equal values. `euclideanCell d` is exactly the set of coordinates in (0,1]; it has volume one, including d=0. Continuity on all Euclidean space implies boundedness on the closed unit cube, hence genuine Bochner integrability over the cell; mere continuity on an open bounded set would not suffice. No `Classical.choose` defines the data or conclusions.

With H₀(x,p)=∥p∥²/2, DpH₀(x,p)=p, F(x,r)=r, u₁=u₂=0, m₁=m₂=1, λ₁=λ₂=1 and ν=0, every hypothesis holds, including strict convexity and positivity for the full theorem. Thus the premises are not contradictory. C² derivatives and globally continuous compositions ensure all integrals are finite; the weak FP equality is not a default zero from nonintegrability. There is no denominator, logarithm, arbitrary normalization choice, or unmentioned quotient in these targets. Supplying DpH as data is readable, but the identity alone should not be described as certifying an optimal-control interpretation of arbitrary independent H and DpH.


## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`: 989 notes, 0 problems. No warning named this statement; in particular no argument-free Prop warning was printed for it. The global notice about 388 upstream declarations lacking notes is not a warning that this theorem assumes any of those declarations as an unproved proposition. The relevant project definitions were also inspected directly. No build, audit/approval recording, or Git write was performed. The conclusion here concerns fidelity, not a fresh kernel replay. No expected seeded-test verdicts were read.

The compact-support/restricted-measure trap, L-infinity duality trap, weak compactness in L1, and infinite-dimensional vector-target trap do not occur: the statements use concrete finite-dimensional real spaces, finite sums, classical derivatives, and/or cell integrals. Where applicable, the separate integrability and derivative checks above address the totalization traps.

Verdict: FAIL — The restricted local-coupling statement is mathematically sound, but Fidelity does not disclose the source’s nonlocal scope and the loss of coverage required by section 7. The fuller conclusion also needs proper project-lemma attribution.
