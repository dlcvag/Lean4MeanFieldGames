---
type: "theorem"
title: "Sobolev inequality on the torus with a subquadratic lower-order term"
summary: "For d ≥ 3 and 0 < r < 2 there is C > 0 such that every u in W^{1,2}(T^d) satisfies ‖u‖_{L^{2*}} ≤ C(‖Du‖_{L²} + ‖u‖_{L^r}), where 2* = 2d/(d-2) (GPV Proposition 4.10)."
tags: ["analysis", "sobolev-spaces", "torus"]
aliases: []
lean: ["PDEBase.FokkerPlanck.torus_sobolev_subquadratic_power_bound"]
challenge: "Challenges.PDEBase.FokkerPlanck.IntegrabilityEstimates"
sources: ["GPV"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ with $d \ge 3$, $2^* = \frac{2d}{d-2}$, and $0 < r < 2$. There is $C > 0$ such that every $u$ in the Sobolev space $W^{1,2}(\mathbb{T}^d)$ ([[Torus-Sobolev-Space]]) satisfies
$$
\|u\|_{L^{2^*}(\mathbb{T}^d)} \le C\Bigl(\Bigl(\sum_{i=1}^d \|\partial_i u\|_{L^2(\mathbb{T}^d)}^2\Bigr)^{1/2} + \|u\|_{L^r(\mathbb{T}^d)}\Bigr),
$$
where $\partial_i u$ are the weak partial derivatives and the norms are taken with respect to the Haar probability measure of the torus ([[Torus-Measure]]). For $r < 1$, $\|u\|_{L^r}$ is the quasi-norm $(\int|u|^r)^{1/r}$.

## Why it matters

On the torus the Sobolev inequality needs a lower-order term, and this version lets that term be any $L^r$ norm with $r < 2$, even $r < 1$. The Fokker–Planck iteration applies it to $f = m^{(\beta+1)/2}$ with $r = 2/(\beta+1)$, where $\int f^r = \int m$ is the conserved mass ([[Fokker-Planck-Divergence-Integrability]]).

## Proof idea

The subcritical Sobolev embedding on the torus ([[Torus-Sobolev-Embedding-Subcritical]], $p = 2 < d$) gives $\|u\|_{L^{2^*}} \le C_0(\|Du\|_{L^2} + \|u\|_{L^2})$. Hölder interpolation between $L^r$ and $L^{2^*}$ gives $\|u\|_{L^2} \le \|u\|_{L^r}^{\theta}\|u\|_{L^{2^*}}^{1-\theta}$ for the $\theta \in (0, 1)$ with $\frac12 = \frac{\theta}{r} + \frac{1-\theta}{2^*}$, valid for all $0 < r < 2$. By the weighted arithmetic–geometric mean inequality, $C_0\|u\|_{L^2} \le \frac12\|u\|_{L^{2^*}} + C_1\|u\|_{L^r}$, and the $L^{2^*}$ term is absorbed (it is finite).

## Fidelity

1. Source: Gomes, Pimentel and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (2016), §4.4.1, Proposition 4.10, printed pp. 38–39.
2. Differences from the source:
   - The book states the result for any dimension, without fixing $d$; $2^*$ is the Sobolev exponent, which needs $d > 2$. The Lean takes $d \ge 3$.
   - **The route departs from the book.** The book argues by contradiction with the Rellich–Kondrachov theorem and Fatou's lemma. The Lean proves it directly from the Sobolev embedding, Hölder interpolation and absorption, which gives the constant constructively.
   - $W^{1,2}(\mathbb{T}^d)$ is the library's space of $L^2$ functions on Mathlib's torus with $L^2$ weak gradient ([[Torus-Sobolev-Space]]), and the integrals are with respect to the Haar probability measure, so $\mathbb{T}^d$ has measure $1$ as in the book. The norm of $Du$ is the Euclidean norm of the vector of the $L^2$ norms of the partial derivatives, which is $\|Du\|_{L^2}$. The norms are extended nonnegative reals (`eLpNorm`); $C$ enters as `ENNReal.ofReal C`.
3. Vacuity check: every $u \in W^{1,2}$ lies in $L^2 \subseteq L^r$ (finite measure, $r < 2$), so the right-hand side is finite, and the left-hand side is a genuine statement that $u \in L^{2^*}$ with a bound; nothing is junk. $C$ is chosen before $u$. The class is nonempty and the inequality is not trivial: for a constant $u = c$ both sides are $|c|$ up to the factor $C \ge 1$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.IntegrabilityEstimates`

**Lean:** `PDEBase.FokkerPlanck.torus_sobolev_subquadratic_power_bound`, in `PDEBase.FokkerPlanck.IntegrabilityEstimates`

```lean
PDEBase.FokkerPlanck.torus_sobolev_subquadratic_power_bound {d : ℕ} (hd : 3 ≤ d) {r : ℝ}
  (hr0 : 0 < r) (hr2 : r < 2) :
  ∃ C,
    0 < C ∧
      ∀ (u : ↥(AnalysisBase.Sobolev.Torus.W1p d 2)),
        MeasureTheory.eLpNorm (↑↑(AnalysisBase.Sobolev.Torus.value u))
            (ENNReal.ofReal (2 * ↑d / (↑d - 2))) (AnalysisBase.Domains.torusMeasure d) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal √(∑ i, ‖(AnalysisBase.Sobolev.Torus.gradient i) u‖ ^ 2) +
              MeasureTheory.eLpNorm (↑↑(AnalysisBase.Sobolev.Torus.value u)) (ENNReal.ofReal r)
                (AnalysisBase.Domains.torusMeasure d))
```

**Proof record:** [[Torus-Sobolev-Subquadratic-Power-Bound.proof]]

## Lean dependencies

- [[Torus-Measure]]
- [[Torus-Sobolev-Space]]
<!-- generated:end -->
