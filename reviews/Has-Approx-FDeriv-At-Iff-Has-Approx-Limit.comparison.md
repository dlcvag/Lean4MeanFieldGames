# Fidelity audit: Has-Approx-FDeriv-At-Iff-Has-Approx-Limit

Auditor: codex. Date: 2026-11-24.

## Source reconstruction recorded before the note body and Lean

Source checked directly: `literature/books/foundations/EvansGariepy2015.pdf`, printed pp. 56 and 262 (Definitions 1.27 and 6.1; PDF pp. 72 and 278). Definition 6.1 fixes Euclidean dimensions n,m, an arbitrary map f:R^n->R^m, and a point x. A proposed derivative is a linear map L:R^n->R^m. It qualifies precisely when the scalar quotient ||f(y)-f(x)-L(y-x)||/||y-x|| tends approximately to zero as y approaches x. Definition 1.27 quantifies over every epsilon>0 and asks that the fraction of B(x,r) occupied by {|g-l| >= epsilon} tends to zero as r decreases to zero through positive radii. No measurability, continuity, or classical differentiability assumption on f is stated. Values at y=x do not matter in positive dimension. The assertion is a definitional characterization with L fixed, not an existence or differentiability-a.e. theorem. Euclidean norms and Lebesgue measure are standing conventions. There is no uniform constant or selected witness. A positive-dimensional Euclidean linear map is automatically continuous. The source's dimensions are the ordinary finite Euclidean ones; any extension beyond these needs explicit checking.

## Comparison and binder inventory

Verdict: PASS

The note and `lean/AnalysisBase/Lp/ApproximateDifferentiability.lean:84` express exactly the intended equivalence for the fixed proposed derivative L. The source uses the scalar norm quotient; the note uses a vector quotient with approximate limit zero. Those are equivalent because the approximate-limit test for zero only sees the norm. The premise-to-definition comparison was made against `lean/AnalysisBase/Spec/Lp/Approximate.lean`, including both complete predicate bodies. There is no separate challenge, as specified by the request.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | source | Finite Euclidean domain dimension of Definition 6.1. |
| `m : ℕ` | source | Finite Euclidean target dimension of Definition 6.1. |
| Admitting the degenerate dimensions n=0 or m=0 | ruled | plan.md section 14, explicit Euclidean setting; proof of the degenerate extension is below. |
| `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` | source | Arbitrary function R^n to R^m. |
| `L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)` | source | Source linear map; continuity is automatic in finite dimension, so this adds no restriction. |
| `x : EuclideanSpace ℝ (Fin n)` | source | The point at which the derivative is tested. |
| Fixed f,L,x parameters of `HasApproxFDerivAt` | source | The same function, proposed derivative and point; there is no extra existential derivative. |
| Universal `ε : ℝ` in `HasApproxFDerivAt` | source | Every tolerance in the approximate-limit test. |
| `0 < ε` in `HasApproxFDerivAt` | source | Positive tolerances only. |
| Radius binder `r : ℝ` in the density of `HasApproxFDerivAt` | source | Shrinking radii, with positivity encoded by the filter. |
| Point binder y in its bad set | source | Points with error exceeding ε times the displacement norm. |
| Filter `𝓝[>] 0` in `HasApproxFDerivAt` | standing | r decreases to zero through positive radii. |
| Fixed function g, point x, and limit l=0 in `HasApproxLimit` | source | Definition 1.27 applied to the normalized difference quotient, with limit zero. |
| Universal `ε : ℝ` in `HasApproxLimit` | source | Every positive tolerance of Definition 1.27. |
| `0 < ε` in `HasApproxLimit` | source | Source positivity condition. |
| Radius binder `r : ℝ` in `HasApproxLimit` | source | Shrinking positive radii. |
| Point binder y in the approximate-limit bad set | source | Tests `ε ≤ ‖g y - 0‖`. |
| Filter `𝓝[>] 0` in `HasApproxLimit` | standing | The same one-sided radius limit. |
| y bound in the displayed difference quotient | source | Variable approaching x. |
| The branches `y=x` and `y≠x` | typing | Explicit extension of the punctured quotient, explained below. |
| Euclidean Lebesgue volume, closed balls and norms | standing | Source conventions; sphere boundaries have zero measure in positive dimension. |

The project predicates have only the explicit arguments and quantifiers listed above. There are no structure fields, no hidden regularity assumptions, and no argument-free Prop in their closure.

**Independent equivalence proof.** Write R(y)=||f(y)-f(x)-L(y-x)|| and D(y)=||y-x||. At y=x both bad sets are empty: R(x)=D(x)=0 and g(x)=0. At every other point D>0 and ||g||=R/D. For ε>0, `{R>εD}` is contained in `{||g||>=ε}`, and `{||g||>=ε}` is contained in `{R>(ε/2)D}`. Intersect with a ball, divide by its positive finite volume, and squeeze the density ratios. This proves both directions with no regularity or measurability of f. With n=0 the domain has one point, g is identically zero, L is the unique zero linear map, and both bad sets are empty; the volume of the point is one, so this is a genuine trivial case, not a zero denominator. With m=0 the codomain is zero and again both bad sets are empty. Thus the admitted finite-dimensional endpoint generalization is true.

**Definition body: PASS.** `HasApproxFDerivAt` uses the strict bad-set inequality from equation (star), while `HasApproxLimit` uses the non-strict inequality of Definition 1.27. Quantification over all positive ε makes the difference harmless by the half-ε argument. The bodies express actual density convergence in ENNReal and do not use real-valued truncation.

**Carrier/type: PASS.** Both domain and codomain are explicit Euclidean spaces. All finite-dimensional linear maps are continuous, and the vector approximate limit to zero means exactly the scalar norm approximate limit to zero. This is not an unjustified generalization to a Banach target.

**Representative independence: PASS with the correct scope.** These are predicates on pointwise functions, not quotient classes. The approximate limit is unaffected by changing a function on a null set. The derivative predicate at a fixed x intentionally uses f(x); changing that value can change the predicate, exactly as in the source. No claimed descent to an Lp quotient needs to be proved. Modifications away from x on null sets preserve the density tests in positive dimension.

**Characterization: PASS.** The argument proves an iff with the source quotient criterion, not merely consistency or one implication. For example an affine f(y)=A y+b with L=A satisfies both conditions; in dimension one f(y)=|y| at x=0 and L=0 fails both (the quotient is one off zero and its positive-level bad set has full density). This checks that the predicates are nontrivial.

**Arbitrary choice and junk values: PASS.** The explicit value g(x)=0 is a declared convention for the punctured quotient. In n>0 a singleton is null, so any finite choice there would give the same approximate limit. In n=0 the convention is expressly stated and the preceding proof confirms equivalence. Off x the inverse is of a strictly positive number. Balls of positive radius have positive finite volume; no nonintegrable Bochner integral or total derivative is involved. The predicates contain no `Classical.choose` or zero fallback for nonexistence of a derivative.

**Witnesses, readability and strength.** There is no existential constant or witness: the same f,L,x occur on both sides. The statement is the advertised definitional equivalence, not a surrogate for an existence or a.e. differentiability theorem. The note's claim that these definitions remain outside Spec is stale: they now live in `Spec/Lp/Approximate.lean`, as documented in `docs/SPEC_CHANGES.md`; this administrative sentence does not change its mathematical Statement. No compact-support, duality, or weak-L1-compactness trap occurs.

**Mechanical warnings.** The read-only coherence output for this batch reports no warning for this declaration and no no-argument Prop warning. Both local predicate bodies were inspected rather than trusted as opaque names. No build or audit-recording command was run, and no other comparison was read.
