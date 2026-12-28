# Dual representation of the one-dimensional Sobolev space

## Premises reconstructed from the original before inspecting the challenge

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
§8.2, pp. 202–203, takes an open interval in the real line, possibly unbounded,
with Lebesgue measure. An element of the real Sobolev space is an almost-everywhere
class in $L^p(I)$ with a weak derivative in the same space. The derivative is unique
up to equality almost everywhere. The test identity uses all compactly supported
$C^1$ functions in the interior, equivalently all compactly supported smooth tests
(Remark 1). Use the sum norm $\|v\|_p+\|v'\|_p$ for the dual norm in question.

In §8.3, Proposition 8.14 and Remark 21, pp. 219–220, take $1\le p<\infty$ and its
Hölder conjugate $q$, including $q=\infty$ at $p=1$. For each continuous real linear
functional $F$ on $W^{1,p}(I)$ there are $f_0,f_1\in L^q(I)$ with
$F(v)=\int_I f_0v+\int_I f_1v'$ simultaneously for all $v$. The norm-preserving
extension of the functional from the derivative graph to the sum-norm product
gives a representing pair with $\max(\|f_0\|_q,\|f_1\|_q)=\|F\|$. Proposition
8.14 states this equality for the zero-trace space and Remark 21 transfers the
first assertion to the full space. The bounded-interval refinement for the
zero-trace space does not transfer. No boundary condition is imposed here.
The pair may depend on $F$ and need not be unique. Conversely an arbitrarily
prescribed pair determines exactly one functional by this formula and its norm
is at most the maximum, by Hölder. This converse follows directly from the
pairing, whether or not that pair minimizes the bound.

## Binder comparison

The representation and converse below are the two full-space declarations named by the
note. The graph fields and the integral variables are shared by both declarations.

| Binder or hypothesis | Classification |
|---|---|
| Both, `I : Opens ℝ`, including disconnected open sets | ruled (docs/SPEC_CHANGES.md, 2 December 2026, interval Sobolev carrier) |
| `Opens.carrier`, the underlying subset of the real line | standing |
| `Opens.is_open'`, the proof of openness of that subset | standing |
| Both, `p : ℝ≥0∞` | source |
| Both, `[Fact (1 ≤ p)]` | source |
| Representation, `hp_top : p ≠ ⊤` | source |
| Representation, given real continuous linear functional `F` on the graph | source |
| Representation, existential coefficient `f₀` in the conjugate space | source |
| Representation, existential coefficient `f₁` in the conjugate space | source |
| Representation, every graph element `v` in the two integrability assertions and formula | source |
| Converse, given `f₀` in the conjugate space, also when the conjugate is 1 | source |
| Converse, given `f₁` in the conjugate space, also when the conjugate is 1 | source |
| Converse, unique witness `F` defined by the two integrals | ruled (plan.md section 14, Endpoints, Hölder construction below) |
| Converse, every graph element `v` for that witness | source |
| Converse, every candidate `F` in the norm bound, including the uniqueness comparison | standing |
| Converse, hypothesis that the candidate satisfies the displayed representation | standing |
| Converse, every `v` in that hypothesis | source |
| Integration variables `x : ℝ` in both products and all copies of the formula, with Lebesgue measure restricted to the open set | standing |
| `IntervalJet` first coordinate, an $L^p(I)$ value class | source |
| `IntervalJet` second coordinate, an $L^p(I)$ derivative class on the graph | source |
| `IntervalJet` product exponent 1 giving the sum norm | source |
| `intervalSobolevGraph.carrier` uses every jet `x` satisfying the weak derivative identity | source |
| Graph test `φ : ℝ → ℝ`, extending an interior test by zero | standing |
| Graph test regularity `ContDiff ℝ 1 φ` | source |
| Graph test support `HasCompactSupport φ` | source |
| Graph test interior condition `tsupport φ ⊆ I` | source |
| Test identity's integration variable `t : ℝ` | standing |
| Graph membership equates the value paired with the test derivative to minus the derivative paired with the test | source |
| Submodule field `zero_mem'`, zero satisfies the identity | typing |
| Submodule field `add_mem'`, sums preserve the identity | typing |
| Submodule field `smul_mem'`, real multiples preserve the identity | typing |

The two converse coefficient binders use the arbitrary $L^{p'}$ input of Brezis,
Theorem 4.6, which includes both endpoints. The uniqueness and conditional bound
are the explicit consequences of that pairing. `Fact` packages just the displayed
inequality. The conjugate exponent and restricted measure are fixed by $p$ and
$I$. There is no independent exponent, measure choice or auxiliary constant.

## Source, note and formal targets

Brezis begins §8.2 with $I=(a,b)$. The note's phrase “as in Brezis” should be
read only as referring to openness. For example, $(0,1)\cup(2,3)$ is admitted
by the note and Lean and is outside the standing interval convention of Remark 21.
The Statement explicitly gives the open-set scope and the Fidelity section identifies
the R4 decision. The 2 December specification entry records its implementation for
`IntervalDual`. The generalization is valid even on disconnected or unbounded
open sets. Restricted Lebesgue measure is sigma-finite by exhaustion with bounded
intervals. For finite $p$, extend $F$ by real Hahn–Banach from the graph, with
its inherited norm, to the whole sum-norm product. Restrict the extension to each
coordinate and apply scalar $L^p$ duality there (including $L^1$ duality with
$L^\infty$ on this sigma-finite measure). The coordinate inclusions give the lower
bound for the norm of the extension by each coefficient norm. The triangle
inequality gives the reverse bound by their maximum. Hence one pair realizes
the exact norm of $F$ on the graph. This argument needs no connectivity.

Conversely, multiply either coordinate by its prescribed coefficient. Theorem
4.6 proves both products integrable and bounds the absolute value of their
summed integral by the coefficient maximum times the graph norm. This gives
a continuous real linear functional for every $1\le p\le\infty$. Agreement
on every jet implies equality of functionals and gives the conditional bound
for every candidate. For fixed $I,p,F$ the two forward witnesses are uniform
in $v$. In the reverse direction only $I,p,f_0,f_1$ determine the functional.
The estimate uses the coefficient norms of that particular pair. The note
correctly distinguishes the converse from the printed Remark 21.

The targets in `Challenges/AnalysisBase/Sobolev/IntervalDual.lean` and the two
declarations in `lean/AnalysisBase/Sobolev/IntervalDual.lean` have the same
binders and conclusions. The prose Statement states both targets. The generated
excerpt of the note displays only the forward declaration, but the converse is
listed in the front matter and the challenge configuration. Neither a zero-trace
condition nor a gradient-only conclusion has been imported from Proposition
8.14. In particular, on $(0,1)$, $v=1$ has zero weak derivative, while the
functional $v\mapsto\int v$ takes value 1 on it. The constant example belongs
to the full graph. Taking $p=2$ and coefficients $(1,0)$ gives this functional
norm 1, by the sum-norm bound and its value at the unit constant jet.

## Graph and analytical safeguards

**Body (PASS).** In `lean/AnalysisBase/Spec/Sobolev/Interval.lean`, the graph
is defined by the integration-by-parts identity for all compactly supported
$C^1$ tests whose closed support lies in $I$. Its three closure fields prove
linearity and impose no hypotheses on theorem inputs.

**Carrier (PASS).** `IntervalJet` is the exponent-one `WithLp` product of two
real Mathlib $L^p$ spaces on the same restricted volume. The graph is the subtype
of jets satisfying the test identity and inherits the sum norm.

**Representative independence (PASS).** Integrating products of representatives is invariant
under replacing any coordinate or coefficient almost everywhere on $I$.
Changing values outside $I$ has no effect. The global $C^1$ test is an ordinary
function. An interior compactly supported test extends by zero across the
boundary with the same regularity. The support restriction prevents boundary
terms.

**Characterization (PASS).** The identity is precisely the distributional
derivative test of §8.2. The derivative is unique almost everywhere on each
open interval component by testing the difference, and hence on $I$, which has
at most countably many components. Each Sobolev class yields its value-derivative
pair and each graph pair gives that class and its derivative.

**Arbitrary choices (PASS).** The definition selects no extension, density,
antiderivative or pointwise derivative for a
Sobolev class. The forward proof may choose among Hahn–Banach extensions and
representing pairs. Only existence of one norm-attaining pair enters the conclusion.

**Junk values and endpoints.** The forward conclusion explicitly gives
`Integrable` twice. In the converse and in the graph test it follows from
Hölder, with compact continuous tests and derivatives in the latter case.
The only `deriv` is applied to a $C^1$ test. No singular division, arbitrary
Banach target, or compactness assumption on an $L^1$-bounded sequence is used.
On the empty open set the graph and its dual are zero, giving the correct
degenerate norm equality. The preceding nonzero example rules out vacuity.

The failure of a forward $p=\infty$ assertion is visible on the graph itself.
On $(0,1)$, extend evaluation at 0 from $C[0,1]\subset L^\infty(0,1)$ by
Hahn–Banach to a bounded $L$ on $L^\infty$. This embedding is isometric, so
the endpoint value on its continuous subspace is well defined. Set $F(v)=L(v')$.
Let $g_n(x)=\max(1-nx,0)$ and $v_n(x)=\int_0^x g_n(t)\,dt$.
Then $F(v_n)=1$ for every positive integer $n$. But $v_n\to0$ uniformly
and $g_n\to0$ almost everywhere with $0\le g_n\le1$. For any $L^1$ pair
both integrals representing $F(v_n)$ would tend to zero. Thus the note draws
the endpoint distinction in the correct direction.

**Coherence.** The read-only `mfg.py coherence` run reported 1,069 notes and
zero problems. Its warnings concerned unrelated FGU and GPSM records and
426 upstream declarations without notes. None named either audited target or
reported a nullary proposition in its closure.

Verdict: PASS

The two full-space targets state the representation with the sharp norm and the
pointwise-unique converse with its bound. The source's interval case follows
with every printed hypothesis. The documented extension to open sets and the
endpoint of the converse have the proofs above.
