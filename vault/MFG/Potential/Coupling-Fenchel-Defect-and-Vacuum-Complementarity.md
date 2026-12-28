---
type: "theorem"
title: "Coupling Fenchel defect and vacuum complementarity"
summary: "The half-line Fenchel defect of a strictly increasing coupling primitive is nonnegative and vanishes precisely under vacuum complementarity."
tags: ["mfg", "potential-mfg", "convexity"]
aliases: []
lean: ["MFG.Potential.coupling_fenchel_defect_nonneg_and_eq_zero_iff"]
challenge: "Challenges.MFG.Potential.Defect"
sources: ["gomesTimeDependentFirstOrder2024", "Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $f, F : \mathbb{R} \to \mathbb{R}$ be such that $f$ is strictly increasing on $[0, \infty)$ and $F$ has right derivative $f(m)$ within $[0, \infty)$ at every $m \ge 0$. Define the [[Half-Line-Extension|half-line extension]] $\tilde{F} : \mathbb{R} \to [-\infty, +\infty]$ by $\tilde{F}(m) = F(m)$ for $m \ge 0$ and $\tilde{F}(m) = +\infty$ for $m < 0$, and let $\tilde{F}^*(\alpha)$ denote its [[Fenchel-Conjugate|Fenchel conjugate]] evaluated at the continuous linear functional $x \mapsto \alpha x$. For any $\alpha, m \in \mathbb{R}$ with $m \ge 0$ and $\tilde{F}^*(\alpha) < +\infty$, letting $(\tilde{F}^*(\alpha))_{\mathbb{R}}$ be the real value of $\tilde{F}^*(\alpha)$, one has
$$
0 \le (\tilde{F}^*(\alpha))_{\mathbb{R}} + F(m) - \alpha m,
$$
and equality
$$
(\tilde{F}^*(\alpha))_{\mathbb{R}} + F(m) - \alpha m = 0
$$
holds if and only if either $m > 0$ and $\alpha = f(m)$, or $m = 0$ and $\alpha \le f(0)$.

## Why it matters

This pointwise equivalence is the coupling-side half of the primal–dual gap in potential mean-field games. It captures both the active regime $m > 0$, where the Hamilton–Jacobi source $\alpha = -\partial_t u + H(x, \nabla u)$ matches $f(m)$, and the vacuum regime $m = 0$, where equality relaxes to the inequality $\alpha \le f(0)$.

## Proof idea

Strict monotonicity of $f$ on $[0, \infty)$ makes $F$ strictly convex on $[0, \infty)$, yielding the supporting inequality $F(m) + f(m)(n - m) \le F(n)$ for all $m, n \ge 0$. Since $m \ge 0$ and $\tilde{F}^*(\alpha) < +\infty$, the conjugate $\tilde{F}^*(\alpha)$ is a finite real number $r \ge \alpha n - F(n)$ for all $n \ge 0$, which immediately gives nonnegativity. If the defect vanishes, then $m$ maximizes $n \mapsto \alpha n - F(n)$ over $[0, \infty)$: at an interior maximum $m > 0$ the derivative vanishes so $\alpha = f(m)$, while at $m = 0$ taking the right difference quotient limit gives $\alpha \le f(0)$. Conversely, either branch of vacuum complementarity combines with the supporting inequality to bound $\alpha n - F(n) \le \alpha m - F(m)$ for all $n \ge 0$, forcing $r = \alpha m - F(m)$.

## Fidelity

Sources: Gomes and Ricciardi (`gomesTimeDependentFirstOrder2024`, ESAIM: COCV **32** (2026), Paper No. 20), §2.2, eqs. (2.8)–(2.11) and Remark 2.3, pp. 6–7, and §6, proof of Theorem 2.6, pp. 26–28; Ekeland and Témam (`Ekeland`, SIAM 1999), Ch. I, §4–5, Propositions 4.1 and 5.1, pp. 17–22.

Differences from the sources: the Lean theorem isolates the scalar pointwise statement without spatial dependence, without normalizing $F(0) = 0$ (any additive constant in $F$ cancels identically in $\tilde{F}^*(\alpha) + F(m)$), and without coercivity or global smoothness hypotheses on $f$, instead assuming `StrictMonoOn f (Ici 0)`, `HasDerivWithinAt F (f m) (Ici 0) m` for all $m \ge 0$, and finiteness `conjugate (halfLineExtend F) (α • ContinuousLinearMap.id ℝ ℝ) < ⊤`.

Vacuity check: because $m \ge 0$, the half-line conjugate is bounded below by the finite real number $\alpha m - F(m) > -\infty$, and `hconj` bounds it strictly below $+\infty$, so `.toReal` is always evaluated on a finite real value and never returns the totalized default $0$. Differentiability is given by explicit `HasDerivWithinAt` rather than `fderiv`. All hypotheses are jointly satisfied, for example by $f(m) = m$, $F(m) = m^2 / 2$, $\alpha = 1$, $m = 1$.

Blocking note: this declaration is not in a challenge file because its signature references `MFG.Potential.halfLineExtend`, which is defined in `lean/MFG/Potential/Defect.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Potential.Defect`

**Lean:** `MFG.Potential.coupling_fenchel_defect_nonneg_and_eq_zero_iff`, in `MFG.Potential.Defect`

```lean
MFG.Potential.coupling_fenchel_defect_nonneg_and_eq_zero_iff {f F : ℝ → ℝ}
  (hf_mono : StrictMonoOn f (Set.Ici 0))
  (hF_deriv : ∀ (m : ℝ), 0 ≤ m → HasDerivWithinAt F (f m) (Set.Ici 0) m) {α m : ℝ} (hm : 0 ≤ m)
  (hconj :
    AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend F)
        (α • ContinuousLinearMap.id ℝ ℝ) <
      ⊤) :
  0 ≤
      (AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend F)
              (α • ContinuousLinearMap.id ℝ ℝ)).toReal +
          F m -
        α * m ∧
    ((AnalysisBase.Convex.conjugate (MFG.Potential.halfLineExtend F)
                (α • ContinuousLinearMap.id ℝ ℝ)).toReal +
            F m -
          α * m =
        0 ↔
      0 < m ∧ α = f m ∨ m = 0 ∧ α ≤ f 0)
```

**Proof record:** [[Coupling-Fenchel-Defect-and-Vacuum-Complementarity.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Half-Line-Extension]]
<!-- generated:end -->
