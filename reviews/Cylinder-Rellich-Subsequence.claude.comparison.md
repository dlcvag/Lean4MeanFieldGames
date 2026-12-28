# Fidelity audit (claude, claude-auditor-2): Cylinder-Rellich-Subsequence

Version audited: the note, challenge and library of branch `work/P-INFTY-CYLINDER-RELLICH`
at commit `46dd5efc`, where `hp : p ≠ ⊤` was removed from
`AnalysisBase.Sobolev.cylinder_rellich_subsequence`. This replaces the earlier Claude
comparison, which was of the finite-exponent version.

## Premises (from the sources, before the Lean)

Read from the PDFs in `literature/books/foundations/`.

**Brezis (2011), Theorem 9.16 (Rellich–Kondrachov), printed p. 285.** Standing assumption of
Chapter 9: $\Omega\subset\mathbb R^N$ open, $1\le p\le\infty$, $W^{1,p}(\Omega)$ the usual
space of $u\in L^p$ with weak first derivatives in $L^p$. Hypotheses: $\Omega$ bounded and of
class $C^1$. Conclusion: compact injections $W^{1,p}\subset L^q$ for $q\in[1,p^*)$ if $p<N$,
for $q\in[p,\infty)$ if $p=N$, and $W^{1,p}(\Omega)\subset C(\bar\Omega)$ if $p>N$; "In
particular, $W^{1,p}(\Omega)\subset L^p(\Omega)$ with compact injection for all $p$ (and all
$N$)", so $p=\infty$ is included. Proof of the case $p>N$ (including $p=\infty$): Corollary
9.14 (Morrey) and Ascoli–Arzelà. The case $p<N$ uses the extension operator and Theorem 4.26
(Kolmogorov–M. Riesz–Fréchet, printed pp. 111–113, stated for $1\le p<\infty$; its proof is a
uniformly small mollification error, Ascoli on the mollified family, and a finite cover).

**Evans (2010), §5.7, Theorem 1, printed p. 286.** $U\subset\mathbb R^n$ bounded open,
$\partial U$ of class $C^1$, $1\le p<n$: $W^{1,p}(U)\subset\subset L^q(U)$ for
$1\le q<p^*$. Compact embedding is defined on the same page sequentially: every bounded
sequence in $X$ has a subsequence converging in $Y$ to some limit. **Remark, printed p. 289:**
$W^{1,p}(U)\subset\subset L^p(U)$ for all $1\le p\le\infty$; for $n<p\le\infty$ this follows
from Morrey's inequality and Arzelà–Ascoli.

Quantifiers in the source: for every bounded sequence $(u_k)$ in $W^{1,p}(U)$ there exist a
subsequence and a limit $u\in L^p(U)$ with $\|u_{k_j}-u\|_{L^p}\to0$. No constant appears in
the conclusion; the subsequence and limit depend on the sequence. Nothing is claimed about the
regularity of the limit.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| `d : ℕ` (spatial dimension, may be 0) | source | The dimension $n$ (here $n=d+1$ space-time variables); $d=0$ gives a time interval, a bounded $C^1$ domain of $\mathbb R$ |
| `T : ℝ`, `hT : 0 < T` | source | Makes $(0,T)$ a nonempty bounded interval; boundedness of the domain is the source's hypothesis |
| Domain $(0,T)\times\mathbb T^d$ in place of a bounded $C^1$ open set of $\mathbb R^n$ | ruled | Section 14 of `plan.md` ("Sobolev spaces live on … space-time cylinders"; a finite cylinder is named as a use); proof sketch below |
| `cylinderMeasure d T` = Lebesgue on `Ioo 0 T` times Haar probability on the torus | ruled | Part of the same section 14 cylinder setting (decision D3, recorded in the Spec docstring); it is Lebesgue measure on the cylinder, so $L^p$ spaces and convergence are those of the source |
| `p : ℝ≥0∞`, `[Fact (1 ≤ p)]`, now with no `p ≠ ⊤` | source | Brezis's standing $1\le p\le\infty$ and Theorem 9.16 "for all $p$"; Evans's remark $1\le p\le\infty$ |
| `u : ℕ → SobolevGraph d T p` | source | A sequence in $W^{1,p}$ |
| `SobolevGraph` field: jet index `none` = value class in `CylinderLp d T p` | source | $u\in L^p$ |
| `SobolevGraph` field: jet index `some none` = weak time derivative in $L^p$, tested against C¹ periodic tests vanishing at $t=0$ and $t=T$ (`InteriorTime`) | source | Weak $\partial_t u\in L^p$ in the open cylinder; tests vanishing on both faces include the $C_c^\infty$ functions of the open cylinder, periodic in space |
| `SobolevGraph` fields: jet indices `some (some i)` = weak spatial derivatives in $L^p$, tested against all C¹ periodic tests with no face condition | source | Weak $\partial_{x_i}u\in L^p$; the torus has no spatial boundary, so a spatial integration by parts needs no vanishing at the time faces (Fubini on each time slice) |
| Norm on `SobolevGraph`: maximum of the $L^p$ norms of the $d+2$ components (inherited Pi norm) | typing | Equivalent to the usual $W^{1,p}$ norm (finite sum versus max), so bounded sets agree; stated in the note |
| `hu : Bornology.IsBounded (Set.range u)` | source | "bounded sequence in $W^{1,p}$" |
| Conclusion `∃ f : CylinderLp d T p, ∃ φ, StrictMono φ ∧ Tendsto (valueMap (u ∘ φ)) atTop (𝓝 f)` | source | Evans's sequential definition of compact embedding: a subsequence converging in $L^p$ norm to some limit in $L^p$; at $p=\infty$ the norm of `Lp ℝ ⊤` is the essential supremum for the cylinder measure |

## Section 14 proof sketch for the cylinder setting

Let $Q=(0,T)\times\mathbb T^d$ and $(u_n)$ bounded in the graph norm by $M$.

*Case $p=\infty$.* Lift to $(0,T)\times\mathbb R^d$, periodic in $x$. This set is convex, and a
function in $W^{1,\infty}$ of a convex open set with every partial derivative bounded by $M$ has
a representative that is Lipschitz with constant at most $\sqrt{d+1}\,M$ (mollify, use the mean
value theorem on segments, pass to the limit). The representatives extend to the compact
closed cylinder $[0,T]\times\mathbb T^d$, are bounded by $M$ and equi-Lipschitz, so
Arzelà–Ascoli gives a uniformly convergent subsequence. Uniform convergence of representatives
gives ess-sup convergence for the cylinder measure. So the $p=\infty$ statement is true.

*Case $1\le p<\infty$.* Reflect evenly in time across $t=T$ and extend $2T$-periodically: the
result is in $W^{1,p}$ of the torus $(\mathbb R/2T\mathbb Z)\times\mathbb T^d$ with norm at
most $2^{1/p}$ times the original (even reflection preserves $W^{1,p}$ across a flat face). On a
compact torus, $\|\tau_hf-f\|_p\le|h|\,\|\nabla f\|_p$, and the Kolmogorov–Riesz criterion
(Brezis Theorem 4.26, applied on one period cell) gives precompactness; restricting to $Q$ gives
the claim. This is the case already audited in the finite version.

## Definitions

- `cylinderMeasure`, `CylinderLp`: body and carrier are Mathlib's `Lp ℝ p` for the product
  measure; a.e. classes, so independent of representatives; no arbitrary choice.
- `weakGraph` / `SobolevGraph`: the kernel of the integration-by-parts functionals. At
  $p=\infty$ the pairing uses `conjExponent ⊤ = 1` and a bounded test lifted to $L^1$ (finite
  measure), so each functional is $\int D_iu\,\varphi+\int u\,\partial_i\varphi$, continuous on
  $L^\infty$; the graph at $\infty$ is exactly $W^{1,\infty}$ of the cylinder in the weak sense,
  not a degenerate space. Bounded sets in the graph are bounded sets in $W^{1,\infty}$.
- `valueMap`: projection onto the `none` coordinate, the value class.
- The tests are C¹ and spatially periodic; tests vanishing on the time faces include all
  $C_c^\infty$ functions of the open cylinder, so the weak time derivative is the
  distributional one. The definitions characterize what the sources mean.

## Constants and witnesses

The conclusion has no constant. `f` and `φ` depend on the whole sequence, as in the source.
`f` is only asserted to lie in $L^p$; the source makes no further claim in this sentence.

## Source against note

The note states the domain change (periodic cylinder, no boundary condition, $d=0$ allowed),
the measure normalization, the max norm, the same-exponent restriction (the sources' broader
target exponents are not claimed; this is disclosed in the Fidelity section, and the statement
says $L^p$ into $L^p$, true as written), and that strong convergence is of values only. The
endpoint is now included, which closes the gap the endpoints rule of section 14 required. The
note cites Brezis Theorem 9.16 (printed pp. 285–286) and Evans §5.7 Theorem 1 (p. 286) with the
remark on p. 289; I checked each locator against the PDF. Nothing is lost or generalized beyond
the ruled cylinder setting.

**Proof route.** The note says plainly that the endpoint proof follows the smoothing and
finite-net structure of Brezis Theorem 4.26 (printed pp. 111–113), which is stated for finite
exponents, adapted with essential-supremum estimates, and is not the Morrey plus Ascoli argument
of Theorem 9.16. Both are named. This is W8 option (a) of
`docs/proposals/P_INFTY_PROOF_PLANS.md`, put to the owner there and, per the instructions for
this audit, accepted on 7 December 2026. The route does not affect the statement.

## Note against Lean

Challenge `Challenges/AnalysisBase/Sobolev/CylinderRellich.lean` and library
`lean/AnalysisBase/Sobolev/CylinderRellich.lean` state `cylinder_rellich_subsequence`
identically: `hT : 0 < T`, `[Fact (1 ≤ p)]`, `u`, `hu`, the same conclusion, and no
`p ≠ ⊤`. Quantifiers, exponents ($1\le p\le\infty$ in both), endpoints ($p=1$ and $p=\infty$
both covered) and hypotheses agree with the note's Statement. The library proof dispatches on
`p = ⊤` in `cylinder_rellich_compact`, using `totallyBounded_valueMap_image_top` from the new
`CylinderRellichEndpoint.lean`.

`cylinder_rellich_strong_weak_limit` keeps `hp : 1 < p` and `hp_top : p ≠ ⊤`. That is a
separate note; its Fidelity section gives a counterexample at $p=\infty$ (time derivatives
with $\|\sum a_nr_n\|_\infty=\sum|a_n|$, an $\ell^1$ sequence, which has no weakly convergent
subsequence), so the endpoint rule is met there, and this note refers to it only for
$1<p<\infty$.

`docs/SPEC_CHANGES.md` has the entry of 7 December 2026 for the challenge: it removes `hp`,
says the statement only becomes stronger, keeps `hp_top` in the strong-weak target, and
describes the route and its distinction from Morrey plus Ascoli.

**File move.** I compared every declaration of the new `CylinderSmoothing.lean` with its text
in the previous `CylinderRellich.lean` (the parent commit, identical there to `main`): eighteen
moved declarations (`timeKernel`, `timeSmooth`, `spaceTimeSmooth`, `exists_torus_kernel`,
`norm_timeSmooth_canonicalRep_sub_le` and the others) have identical signatures. The only
change is `exists_finite_net_spaceTimeSmooth`, which lost its `hp_top : p ≠ ⊤` hypothesis (a
strict generalization of an internal lemma) and its `private`. No statement with a note
changed.

## Vacuity and junk values

- Hypotheses are satisfiable: `hT` with `T = 1`, and `hu` by the zero sequence or any constant
  sequence; nontrivially, by any bounded sequence of smooth periodic functions, which lie in
  the graph for every $p$ including $\infty$ (the Spec proves tests are essentially bounded).
- At $p=\infty$ the statement is not vacuous: `Lp ℝ ⊤ μ` with $\mu\ne0$ (Lebesgue on
  $(0,T)$ times a probability measure) is a nontrivial Banach space whose norm is the
  essential supremum, and convergence there is ess-sup convergence. It is not trivially true
  either: a bounded set in $L^\infty$ alone is not precompact, so the derivative bound is used.
- Junk values: integrals in the weak-derivative functionals are of products of $L^p$ classes
  with bounded continuous tests on a finite measure space, hence integrable; no `fderiv` of a
  non-differentiable function (tests are C¹); no division. No argument-free `Prop` in the
  closure.

## Readability and weak targets

Every hypothesis reads as standard mathematics: $T>0$, $1\le p\le\infty$, a bounded sequence in
$W^{1,p}$ of the cylinder. The target is the Rellich subsequence theorem itself in the
project's cylinder setting at the same exponent, not a lemma in its place; the same-exponent
restriction is disclosed.

## Concerns (not blocking)

- The generated "Formal status" block of the note still prints the old signature with
  `hp : p ≠ ⊤`. It is generated and will be refreshed by the export; the hand-written Statement
  and the Lean agree.
- The SPEC_CHANGES entry cites "ruling R12", which is in `pending_decisions.md` (the owner's
  rulings of 4 December 2026), next to W8 of the proposals file it names. Wording only.

Verdict: PASS
