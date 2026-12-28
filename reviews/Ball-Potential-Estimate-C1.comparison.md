# Fidelity comparison: Ball-Potential-Estimate-C1

Auditor: codex. Date: 2026-11-24.

## Source premises recorded before opening Lean or challenge

Checked `literature/books/foundations/EvansGariepy2015.pdf`, revised edition, section 4.5.2, Lemma 4.1, printed p. 164 (PDF p. 180), its proof on p. 165, and the notation conventions at the end of the book. In Euclidean R^n with Lebesgue measure and Euclidean norm, for EACH finite real exponent 1<=p<infinity there exists a constant C depending ONLY on n,p such that for EVERY ball B(x,r), EVERY real C^1 function f on that closed ball, and EVERY z in that ball,

integral_B |f(y)-f(z)|^p dy <= C r^(n+p-1) integral_B |Df(y)|^p |y-z|^(1-n) dy.

The convention B denotes the closed ball (B^0 the open ball). The convention C^1 on a closed domain means differentiability in its interior and continuous extension of f and its derivative to the boundary, not a prescribed arbitrary exterior extension. Radius is positive; n is a positive Euclidean dimension in the source. C is selected before x,r,f,z, with no dependence on those data. The p=infinity expression is not defined by the displayed powered-integral formula; it is a finite-p estimate. The singular kernel is locally integrable in positive dimension. The source is already a C^1 lemma, rather than the full Sobolev Poincare inequality that follows it.

## Verdict

Verdict: PASS

The note accurately states the stronger neighborhood-C1 hypothesis used by Lean, and Fidelity contrasts it with the source's C1-up-to-the-boundary convention. This is an expressly disclosed restriction permitted by the owner's section 7 decision. The source inequality, the order of its quantifiers, its constant dependence, and the nonvacuity of both integrals are preserved. The added zero-dimensional case is correct and explained.

## Binder and hypothesis inventory

There is no project-defined structure or bundle in the statement. `EuclideanSpace ℝ (Fin n)`, ContDiffAt, fderiv, the operator norm, real power and Lebesgue measure are upstream objects. The private abbreviation E used in proofs is just EuclideanSpace; it adds no hypothesis.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | ruled | Source positive Euclidean dimension plus the harmless n=0 extension; plan.md section 14 permits the explicit Euclidean setting, and the independent zero-dimensional proof is below. |
| `p : ℝ` | source | Arbitrary finite real exponent. |
| `hp : 1 ≤ p` | source | Exact source exponent range; infinity is not a real value. |
| Existential `C : ℝ` | source | One constant chosen for each n,p. |
| `0 < C` | source | Positive estimate constant; a larger positive constant always preserves the source bound. |
| `x : EuclideanSpace ℝ (Fin n)` | source | Arbitrary center in Euclidean R^n. |
| `r : ℝ` | source | Radius. |
| `0 < r` | standing | Nondegenerate ball convention. |
| `z : EuclideanSpace ℝ (Fin n)` | source | Arbitrary basepoint. |
| `z ∈ Metric.closedBall x r` | source | Basepoint lies anywhere in the source's closed ball, including the boundary. |
| `f : EuclideanSpace ℝ (Fin n) → ℝ` | typing | Ambient-domain realization of the scalar function on a neighborhood of the ball; no exterior regularity away from that neighborhood is assumed. |
| `hf : ∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 f y` | ruled | Explicitly disclosed neighborhood-C1 restriction; owner's decision in plan.md section 7, “Restricted statements and project lemmas,” 22 November 2026. |
| Universal `y : EuclideanSpace ℝ (Fin n)` in hf | source | Regularity at all points of the ball. |
| `y ∈ Metric.closedBall x r` in hf | source | Domain where regularity is needed. |
| Integration variable `y` in each integral | typing | Dummy bound variable, with the source's restricted Lebesgue measure. |

## Source against note; note against Lean

The local source's Lemma 4.1/p. 164 citation is correct. Its notation on pp. 293–294 says B is closed, B^0 open, and C^k on a closed domain is the interior C^k class with locally uniformly continuous derivatives up to the boundary. The note therefore correctly uses a closed ball and explicitly distinguishes `ContDiffAt` at every boundary point from the weaker source convention. Its Statement names the neighborhood restriction in ordinary mathematical language, and Fidelity gives the two definitions side by side. This satisfies the section 7 disclosed-restriction decision; this implementation must not be counted as full coverage of the source boundary class merely because it has the same inequality.

A useful check of the restriction: on the unit ball, an ambient function that is zero throughout the closed ball and one immediately outside belongs to the source's C1 class after restriction (all interior derivatives and their boundary extensions are zero), but does not satisfy Lean's ContDiffAt at boundary points. The note does not claim that this particular arbitrary extension satisfies the stronger hypothesis. Thus the distinction is real and correctly disclosed, not hidden by the title. One can choose good extensions of source functions by a separate extension theorem, but no such theorem is assumed here.

Compared `lean/AnalysisBase/Sobolev/BallPotentialEstimate.lean:303` and `Challenges/AnalysisBase/Sobolev/BallPotentialEstimate.lean:21`: all binder order, radius/basepoint hypotheses, regularity, exponents, powers of r, and integral expressions agree. The Euclidean gradient norm in the source equals the operator norm of a real-valued Frechet derivative, by the Euclidean dual identification. The note explicitly says operator norm. There is no replacement of arbitrary z with the center x, no p>n restriction, no missing p=1 endpoint, and no dependence of C on f or r.

The real powered-integral expression does not have a p=infinity substitution; this is the source's finite-p formula. No theorem valid with the same expression at infinity is being omitted. This is already the source's technical C1 potential lemma, not a claim to have proved the full W1p Poincare theorem. The note's application requires the separate approximation step, as in the book.

## Independent proof sketch and constants

For n>=1, let beta=n+p-1>0 and fix x,r,z,f after selecting C. Along every segment from z to y inside the convex ball, the fundamental theorem of calculus and Jensen give

|f(y)-f(z)|^p <= |y-z|^p integral_0^1 ||Df(z+t(y-z))||^p dt.

Integrate in y and use the change of variables w=z+t(y-z), with Jacobian t^n. The image lies in the original ball and in B(z,3rt). After Tonelli, for w different from z the remaining factor is bounded by

|w-z|^p integral_(|w-z|/(3r))^1 t^(-n-p) dt
<= (3r)^beta / beta * |w-z|^(1-n).

This gives the claimed estimate with C=3^beta/beta; the diagonal is null in positive dimension. The choice is strictly positive and depends only on n,p. The source does not prescribe an optimal constant, so using 3 rather than the diameter factor 2 is harmless.

For n=0 the domain is a singleton. Thus f(y)-f(z)=0 and |y-z|^(1-n)=0^1=0, so both integrands vanish pointwise. Choose C=1 for every p>=1. This independent proof validates the concrete zero-dimensional extension under plan.md section 14, without falsely treating zero-dimensional Lebesgue measure as the zero measure. All derivative maps from the zero vector space are also zero.

The Lean existential for C precedes x,r,z,f and their hypotheses, so C cannot depend on any of them. For n>=1 the denominator beta is strictly positive, and for n=0 the proof takes a separate branch; there is no division-by-zero witness. The only witnesses asserted are these numerical constants.

## Definitions and junk-value checks

Body and carrier: real powers of nonnegative quantities, Lebesgue integrals on an explicit Euclidean closed ball, and the actual Frechet derivative of a scalar real function. Characterization: ContDiffAt ℝ 1 implies differentiability and continuity of fderiv at every point where the integrals sample it. `fderiv` therefore cannot fall back to zero for nondifferentiability on the ball. Representative independence is not an issue: f is a pointwise C1 function and f(z) is a meaningful point value, not a chosen Lp representative. There is no arbitrary Classical.choose value in the public statement.

Both integrands are genuinely integrable. The oscillation integrand is continuous on a compact set. For n>=1, ||Df||^p is continuous and bounded on the closed ball, and the kernel ||y-z||^(1-n) is locally integrable: its radial volume integral near zero behaves as integral_0^R 1 dρ. The whole closed ball is contained in B(z,3r), so this controls the singularity even for z on the boundary. The production proof establishes `hint_lhs` and `hint_rhs` explicitly, the latter using `integrableOn_closedBall_riesz_rpow`, before converting the nonnegative integrals to real Bochner integrals. Hence neither side is a nonintegrable integral's artificial zero.

At y=z, the real power is 1 when n=1 and 0 otherwise, exactly as stated in the note. For n>=2 this finite assignment differs from the informal singular-kernel value infinity at the diagonal, but affects only a Lebesgue-null singleton and does not change the integral. For n=0 the note handles the singleton pointwise, rather than invoking this null-set argument. These are explicitly stated conventions, not concealed junk values.

Nonvacuity: constants satisfy the hypotheses, and affine functions f(y)=a·y+b give nonzero oscillations and finite positive bounds when n>=1 and a is nonzero. For n=1,p=1,x=z=0,r=1,f(y)=y, the left integral is 1 and the derivative-kernel integral is 2, so a positive C such as the constructed C=3 gives a substantive estimate. No compact-support, L-infinity-duality, vector-target, or weak-L1-subsequence assumption is relevant. Standard Euclidean language makes every hypothesis readable.

## Mechanical checks and limits

`python3 -B tools/mfg.py coherence` completed with 986 notes and two global problems: the built book and status editions are stale. The only task warnings concern GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, plus the aggregate notice of 388 upstream declarations without notes. No warning names this theorem or a nullary Prop in its closure. No fresh Lean build was performed and no audit/approve/review or git-writing command was run. This is a statement-fidelity audit using inspected proofs and existing exports, not a claim that the entire repository currently passes every gate.
