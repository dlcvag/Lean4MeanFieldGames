---
type: "theorem"
title: "Poincaré's inequality on balls with exponent $p^*$ for Sobolev functions"
summary: "On a ball, the $L^{p^*}$ average of a $W^{1,p}$ function minus its mean is controlled by the radius times the $L^p$ average of its gradient, with a constant depending only on the dimension and $p$."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.ball_sobolev_poincare"]
challenge: "Challenges.AnalysisBase.Sobolev.BallSobolevPoincare"
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $N=n+1\ge 2$ and let $1\le p< N$. Put $p^*=\dfrac{Np}{N-p}$. There is a constant
$C\in[0,\infty)$, depending only on $n$ and $p$, such that for every $x\in\mathbb R^N$, every $r>0$
and every $u\in W^{1,p}(B(x,r))$, where $B(x,r)$ is the open ball,
$$
\left(\frac1{|B(x,r)|}\int_{B(x,r)}|u-u_{x,r}|^{p^*}\,dy\right)^{1/p^*}
\le C\,r\left(\frac1{|B(x,r)|}\int_{B(x,r)}|\nabla u|^{p}\,dy\right)^{1/p},
\qquad u_{x,r}=\frac1{|B(x,r)|}\int_{B(x,r)}u\,dz.
$$
Here $\mathbb R^N$ is the ambient Euclidean space of [[Lipschitz-Boundary]], $W^{1,p}(B(x,r))$ is
the Sobolev space of [[Sobolev-Spaces-Open-Sets]], $\nabla u$ is the weak gradient, $|\cdot|$ the Euclidean norm, and both sides are read in
$[0,\infty]$, so the inequality asserts that the left side is finite. Equivalently, without
averages and for $1/q=1/p-1/N$: $\|u-u_{x,r}\|_{L^q(B(x,r))}\le C'\,\|\nabla u\|_{L^p(B(x,r))}$ with
$C'$ independent of $r$ (ball_poincare_sobolev_unnorm, stated for every finite $q\ge1$ with
$1/p=1/q+1/N$).

## Why it matters

It is the scale-invariant local Sobolev–Poincaré inequality. The step $L^{p^*}$ on the left, $L^p$
on the right, with the factor $r$, is what turns a bound on the gradient at a Lebesgue point into
the $o(r)$ bound of [[Lp-Differentiability-Sobolev]].

## Proof idea

The Lean proof does not follow the book's two steps, $(\star)$ and the Claim. It reduces to the
library inequality for Lipschitz domains, [[Lipschitz-Domain-Poincare-Sobolev]], on the unit ball,
and then scales.

1. A ball has a Lipschitz boundary (`hasLipschitzBoundary_ball`: the ball is a $C^2$ domain, and a
   $C^2$ collar gives Lipschitz charts). It is bounded and connected, being convex.
2. For a bounded connected open set with Lipschitz boundary,
   `exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary` gives
   $\|u-u_\Omega\|_{L^q(\Omega)}\le C\|\nabla u\|_{L^p(\Omega)}$ whenever
   $1/p\le1/q+1/N$ and $q<\infty$. That library theorem is proved in two parts, not by the book's
   argument. For $q=p$ it is Evans's compactness argument: if the inequality failed, a sequence
   normalised in $W^{1,p}$ would have gradients tending to $0$, a subsequence would converge in
   $L^p$ by the Rellich compactness theorem of [[Lipschitz-Domain-Rellich]], and the limit would
   have zero gradient on a connected domain, hence be constant and equal to its mean, a
   contradiction. This constant is not explicit. For $q\neq p$ the function $u-u_\Omega$ is put in
   the Sobolev embedding $W^{1,p}(\Omega)\hookrightarrow L^q(\Omega)$
   ([[Lipschitz-Domain-Sobolev-Embedding]], which uses the extension of
   [[Lipschitz-Domain-Extension]] and the whole-space Gagliardo–Nirenberg–Sobolev inequality), and
   the $W^{1,p}$ norm of $u-u_\Omega$ is bounded by the case $q=p$.
3. Apply this on the unit ball with $q=p^*$ (for which $1/p=1/q+1/N$ holds with equality).
4. Transport to $B(x,r)$ by $\Phi(y)=x+ry$. The map $u\mapsto u\circ\Phi$ is a continuous linear map
   $W^{1,p}(B(x,r))\to W^{1,p}(B(0,1))$ (`w1p_compL`), with gradient $r(\nabla u)\circ\Phi$, volume
   scaled by $r^N$, and the mean carried to the mean. Because $1/q=1/p-1/N$ the powers of $r$
   cancel in the unnormalised inequality. Dividing by the measures, with
   $|B(x,r)|^{1/N}=r|B(0,1)|^{1/N}$, gives the factor $r$ and the constant
   $C\,|B(0,1)|^{1/N}$.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition, §4.5.2,
Theorem 4.9, printed p. 165 (proof pp. 165–166). Differences:

- The dimension is written $N=n+1$, so that $N\ge2$, which $1\le p<N$ forces; the book writes $n$.
- The ball is open here ($W^{1,p}$ is taken on the open ball $B(x,r)$, as in the book's
  $W^{1,p}(B^0(x,r))$); averages are over the open ball, which has the same measure as the closed
  ball. The Lean ball in the type is `⟨Metric.ball x r, Metric.isOpen_ball⟩`.
- The statement is in `lintegral` form with the real mean $u_{x,r}$ from Mathlib's set average
  `⨍`. The mean is the true average because $u\in L^p(B)\subseteq L^1(B)$ on a bounded set. The
  left side is read in $[0,\infty]$, so finiteness is part of the claim (the real-valued Bochner
  integral of a non-integrable function would be $0$).
- The constant is in $[0,\infty)$ (`C ≠ ⊤`, in `ℝ≥0∞`), where the book has a real $C_2$.
- $W^{1,p}$ is the library carrier `W1p volume Ω p`, with gradient valued in $\mathbb R^N$ by the
  Riesz identification, so $|\nabla u|$ is the Euclidean norm.
- The proof departs from the book: the book proves $(\star)$ from Lemma 4.1 and then the Claim by
  scaling, extension (Theorem 4.7) and Sobolev (Theorem 4.8); the Lean proof instead uses the
  library's Poincaré–Sobolev inequality with mean on a bounded connected Lipschitz domain, which is
  proved by compactness and the Sobolev embedding (see Proof idea). No approximation by $C^1$
  functions is needed, since the library statement is for $W^{1,p}$. The statement proved is the
  book's.
- The proof of Theorem 6.2 in the book cites this result as "Theorem 4.9, (ii)", though Theorem 4.9
  has no parts (misprint 5 of `paper_registry/misprints/EvansGariepy2015.md`).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BallSobolevPoincare`

**Lean:** `AnalysisBase.Sobolev.ball_sobolev_poincare`, in `AnalysisBase.Sobolev.BallPoincareSobolevAvg`

```lean
AnalysisBase.Sobolev.ball_sobolev_poincare {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hpn : p < ↑n + 1)
  [Fact (1 ≤ ENNReal.ofReal p)] :
  ∃ C,
    C ≠ ⊤ ∧
      ∀ (x : AnalysisBase.Domains.Ambient (n + 1)) {r : ℝ},
        0 < r →
          ∀
            (u :
              ↥(AnalysisBase.Sobolev.W1p MeasureTheory.volume
                  { carrier := Metric.ball x r, is_open' := ⋯ } (ENNReal.ofReal p))),
            (⨍⁻ (y : AnalysisBase.Domains.Ambient (n + 1)) in Metric.ball x r,
                  ‖↑↑(TauCeti.W1p.value u) y -
                        ⨍ (z : AnalysisBase.Domains.Ambient (n + 1)) in Metric.ball x r,
                          ↑↑(TauCeti.W1p.value u) z‖ₑ ^
                    ((↑n + 1) * p / (↑n + 1 - p)) ∂MeasureTheory.volume) ^
                ((↑n + 1 - p) / ((↑n + 1) * p)) ≤
              C * ENNReal.ofReal r *
                (⨍⁻ (y : AnalysisBase.Domains.Ambient (n + 1)) in Metric.ball x r,
                    ‖↑↑(TauCeti.W1p.gradient u) y‖ₑ ^ p ∂MeasureTheory.volume) ^
                  (1 / p)
```

**Proof record:** [[Ball-Sobolev-Poincare.proof]]

## Lean dependencies

- [[Lipschitz-Boundary]]
- [[Sobolev-Spaces-Open-Sets]]
<!-- generated:end -->
