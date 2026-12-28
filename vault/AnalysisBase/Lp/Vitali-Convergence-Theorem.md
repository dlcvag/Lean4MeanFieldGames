---
type: "theorem"
title: "Vitali's convergence theorem"
summary: "For finite exponents on a finite measure space, Lp convergence is equivalent to convergence in measure and uniform control of Lp norms on small sets."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.vitali_convergence_theorem"]
challenge: "Challenges.AnalysisBase.Lp.Vitali"
sources: ["Bog07", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $(X,\mathcal{A},\mu)$ be a finite measure space and let $1\le p<\infty$.
Let $f_n,g:X\to\mathbb{R}$ belong to $L^p(\mu)$ for every $n\in\mathbb{N}$;
thus they are almost everywhere strongly measurable and their $L^p$ norms are
finite. Then
$$
\Vert f_n-g\Vert_{L^p(\mu)}\longrightarrow 0
$$
if and only if $f_n\to g$ in measure and the sequence $(f_n)$ is
$p$-uniformly integrable.

Convergence in measure means that for every real $\eta>0$,
$\mu(\{x\in X:\eta\le |f_n(x)-g(x)|\})\to 0$.
Here $p$-uniform integrability means that for every real $\varepsilon>0$ there
is a real $\delta>0$ such that, for every $n\in\mathbb{N}$ and every measurable
$A\subseteq X$,
$$
\mu(A)\le\delta\quad\Longrightarrow\quad
\Vert f_n\Vert_{L^p(\mu|_A)}\le\varepsilon.
$$

Here $\mu|_A$ is the restriction of $\mu$ to $A$, so
$\Vert f_n\Vert_{L^p(\mu|_A)}=(\int_A |f_n|^p\,d\mu)^{1/p}$.
Measures of nonmeasurable sets in the convergence-in-measure condition are
understood as outer measures.

## Why it matters

It upgrades convergence in measure to strong convergence when mass cannot
concentrate on sets of small measure. This is useful for passing to limits in
nonlinear terms when a single integrable dominating function is unavailable.

## Proof idea

Split the domain into the set where $|f_n-g|$ is small and its complement.
The first part has a small $L^p$ norm because the total measure is finite;
the complement has small measure, so uniform integrability of the $f_n$ and
absolute continuity of the integral of $|g|^p$ control its contribution.
Conversely, $L^p$ convergence implies convergence in measure by the usual
level-set estimate. Approximation by $g$, together with the finitely many
initial terms, gives uniform control on small sets.
The Lean proof reverses Mathlib's `MeasureTheory.tendstoInMeasure_iff_tendsto_Lp_finite`.

## Fidelity

Bogachev (2007), Vol. I, Theorem 4.5.4, printed p. 268, treats $L^1$ on a
finite nonnegative measure space. For integrable $f_n$ and measurable $g$, it
equates convergence in measure plus uniform integrability with integrability
of $g$ plus $L^1$ convergence. His uniform integrability is defined by tail
integrals (Definition 4.5.1, p. 267); Proposition 4.5.3, pp. 267–268, identifies
it with a uniform $L^1$ bound together with uniform absolute continuity of
integrals. Lean covers every $1\le p<\infty$, assumes $g\in L^p$ in advance,
and uses small-set control without separately imposing a uniform global bound.
The weaker small-set predicate alone should not be identified with Bogachev's
definition; it occurs here together with convergence in measure.

Brezis (2011), Exercise 4.14(4), printed p. 122, assumes almost everywhere
convergence and uniformly small integrals of $|f_n|^p$ on small measurable sets,
and concludes both $g\in L^p$ and convergence in $L^p$. Lean assumes the limit's
membership, uses convergence in measure, and states an equivalence. The
small-set integral condition is equivalent to the norm condition here after
rescaling the tolerance by its $p$th power. Thus neither cited source is copied
verbatim as a statement.

The Lean statement concerns everywhere real-valued representatives with every
$f_n$ and the limit $g$ already in $L^p$, and uses the extended $L^p$ norm `eLpNorm`.
The `MemLp` hypotheses guarantee almost everywhere strong measurability and
finite norms, so the integrals in the Statement do not take nonintegrability
fallback values. Internally $p$ lies in $[0,\infty]$, with $1\le p$ and
$p\ne\infty$.

Here `UnifIntegrable` means uniform absolute continuity of the restricted norms;
`MeasureTheory.unifIntegrable_iff'` gives exactly the measurable-set formulation
in the Statement. Unlike Mathlib's `UniformIntegrable`, it includes no separate
uniform bound on the norms over the whole space. No project-specific definitions
occur.

The endpoint $p=\infty$ is excluded for a substantive reason. On $[0,1]$ with
Lebesgue measure, the constant sequence $f_n=g=1$ converges in $L^\infty$,
but its restricted $L^\infty$ norm is $1$ on every set of positive measure.
It therefore fails the small-set condition with $\varepsilon=1/2$.

## References

- [@Bog07, Vol. I, Theorem 4.5.4, p. 268] variant: Bogachev treats $L^1$ on a finite measure space, with $f$ only $\mu$-measurable and the equivalence between (i) convergence in measure with uniform integrability (Definition 4.5.1, p. 267, by tail integrals) and (ii) integrability of $f$ with $L^1$ convergence. Ours is every $1 \le p < \infty$, assumes $f_n$ and the limit $g$ already in $L^p$, and replaces uniform integrability by the small-set condition $\mu(A) \le \delta \Rightarrow \Vert f_n \Vert_{L^p(\mu|_A)} \le \varepsilon$ with no separate global bound; Proposition 4.5.3 (pp. 267-268) relates the two for $p = 1$. Anchor: "The next important result is called the".
- [@brezisFunctionalAnalysisSobolev2010, Exercise 4.14, part 4, p. 122] variant: Brezis assumes almost everywhere convergence and uniformly small integrals $\int_A |f_n|^p < \varepsilon$ on measurable sets with $|A| < \delta$, and asks to prove $f \in L^p$ and $f_n \to f$ in $L^p$ (one direction). Ours assumes $g \in L^p$, uses convergence in measure in place of almost everywhere convergence, and states an equivalence. Anchor: "Vitali".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Vitali`

**Lean:** `AnalysisBase.Lp.vitali_convergence_theorem`, in `AnalysisBase.Lp.Vitali`

```lean
AnalysisBase.Lp.vitali_convergence_theorem.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] {p : ENNReal} (hp : 1 ≤ p)
  (hp_top : p ≠ ⊤) {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ (n : ℕ), MeasureTheory.MemLp (f n) p μ)
  (hg : MeasureTheory.MemLp g p μ) :
  Filter.Tendsto (fun n => MeasureTheory.eLpNorm (f n - g) p μ) Filter.atTop (nhds 0) ↔
    MeasureTheory.TendstoInMeasure μ f Filter.atTop g ∧ MeasureTheory.UnifIntegrable f p μ
```

**Proof record:** [[Vitali-Convergence-Theorem.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
