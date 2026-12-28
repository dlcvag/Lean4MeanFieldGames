---
type: "theorem"
title: "Clipped Hamilton-Jacobi source preserves half-line conjugate"
summary: "Clipping a scalar source from below at the vacuum threshold f(0) preserves the extended-real half-line Fenchel conjugate and collapses vacuum complementarity to an equation."
tags: ["mfg", "potential-mfg", "convexity"]
aliases: []
lean: ["MFG.Potential.clipped_source_preserves_conjugate_and_identifies_coupling"]
challenge: "Challenges.MFG.Potential.Defect"
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["antigravity"]
---

## Statement

Let $f, F : \mathbb{R} \to \mathbb{R}$ be such that $f$ is strictly increasing on $[0, \infty)$ and $F$ has right derivative $f(m)$ within $[0, \infty)$ at every $m \ge 0$. Let $\tilde{F} : \mathbb{R} \to [-\infty, +\infty]$ be the [[Half-Line-Extension|half-line extension]] given by $\tilde{F}(m) = F(m)$ for $m \ge 0$ and $\tilde{F}(m) = +\infty$ for $m < 0$, and let $\tilde{F}^*(\beta)$ denote its [[Fenchel-Conjugate|Fenchel conjugate]] evaluated at $x \mapsto \beta x$. For every $\alpha \in \mathbb{R}$:

1. $\alpha \le \max(\alpha, f(0))$.
2. $\tilde{F}^*(\max(\alpha, f(0))) = \tilde{F}^*(\alpha)$ in $[-\infty, +\infty]$.
3. For every $m \ge 0$ such that $\tilde{F}^*(\alpha) < +\infty$ and $(\tilde{F}^*(\alpha))_{\mathbb{R}} + F(m) - \alpha m = 0$, one has $\max(\alpha, f(0)) = f(m)$.

## Why it matters

In potential mean-field games with vacuum regions, a subsolution $u$ only satisfies $-\partial_t u + H(x, \nabla u) \le f(x, 0)$ where $m = 0$. Clipping the source from below at $f(x, 0)$ leaves the primal conjugate energy unchanged while upgrading vacuum complementarity to the single identity $\max(\alpha, f(0)) = f(m)$, which is used to identify the coupling and construct clipped subsolutions.

## Proof idea

For any $\beta \le f(0)$, the supporting inequality on $[0, \infty)$ implies $\beta n - F(n) \le -F(0)$ for all $n \ge 0$, with equality at $n = 0$, so $\tilde{F}^*(\beta) = -F(0)$ in $[-\infty, +\infty]$. Splitting on whether $f(0) \le \alpha$ or $\alpha \le f(0)$ gives the conjugate invariance. For the third conclusion, [[Coupling-Fenchel-Defect-and-Vacuum-Complementarity]] gives either $m > 0$ with $\alpha = f(m) > f(0)$ or $m = 0$ with $\alpha \le f(0)$, and in both cases $\max(\alpha, f(0)) = f(m)$.

## Fidelity

Source: Gomes and Ricciardi (`gomesTimeDependentFirstOrder2024`, ESAIM: COCV **32** (2026), Paper No. 20), §2.2, eq. (2.11) and Remark 2.3, pp. 6–7, and §6, proof of Theorem 2.6 (construction of the clipped source $\max(\alpha, f(x, 0))$), pp. 26–28.

Differences from the source: stated pointwise for an arbitrary scalar $\alpha \in \mathbb{R}$ rather than specialized to $\alpha = -\partial_t u + H(x, \nabla u)$, without spatial dependence or $F(0) = 0$ normalization. The conjugate equality holds in `EReal` without requiring finiteness of $\tilde{F}^*(\alpha)$. The third conjunct is stated as a one-way implication from zero defect to $\max(\alpha, f(0)) = f(m)$.

Vacuity check: the second conjunct is an exact equality in `EReal` with no `.toReal` coercion. The third conjunct assumes both $0 \le m$ and $\tilde{F}^*(\alpha) < +\infty$, so $\tilde{F}^*(\alpha)$ is finite (bounded below by $\alpha m - F(m)$) and `.toReal` is genuine. All hypotheses are satisfied by e.g. $f(m) = m$, $F(m) = m^2 / 2$, $\alpha = -1$, $m = 0$.

Blocking note: this declaration is not in a challenge file because its signature references `MFG.Potential.halfLineExtend`, which is defined in `lean/MFG/Potential/Defect.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Potential.Defect`

**Lean:** `MFG.Potential.clipped_source_preserves_conjugate_and_identifies_coupling`, in `MFG.Potential.Defect`

```lean
MFG.Potential.clipped_source_preserves_conjugate_and_identifies_coupling {f F : ℝ → ℝ}
  (hf_mono : StrictMonoOn f (Set.Ici 0))
  (hF_deriv : ∀ (m : ℝ), 0 ≤ m → HasDerivWithinAt F (f m) (Set.Ici 0) m) (α : ℝ) :
  α ≤ max α (f 0) ∧
    AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend F)
          (max α (f 0) • ContinuousLinearMap.id ℝ ℝ) =
        AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend F)
          (α • ContinuousLinearMap.id ℝ ℝ) ∧
      ∀ (m : ℝ),
        0 ≤ m →
          AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend F)
                (α • ContinuousLinearMap.id ℝ ℝ) <
              ⊤ →
            (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend F)
                        (α • ContinuousLinearMap.id ℝ ℝ)).toReal +
                    F m -
                  α * m =
                0 →
              max α (f 0) = f m
```

**Proof record:** [[Clipped-Hamilton-Jacobi-Source-Preserves-Half-Line-Conjugate.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Half-Line-Extension]]
<!-- generated:end -->
