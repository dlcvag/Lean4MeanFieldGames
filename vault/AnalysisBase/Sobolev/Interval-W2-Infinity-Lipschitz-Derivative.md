---
type: "theorem"
title: "The derivative of a $C^1$ function in $W^{2,\\infty}(a,b)$ is Lipschitz"
summary: "If f is C¹ on [a,b] and f, a weak derivative g and a weak second derivative h all lie in L^∞(a,b), then the derivative of f within [a,b] is Lipschitz on [a,b] with constant ‖h‖_{L^∞(a,b)}."
tags: ["analysis", "sobolev-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Sobolev.lipschitzOnWith_derivWithin_of_weak_second_deriv"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalLipschitzDeriv"
task: "SOBOLEV-INTERVAL-W2INF-LIPSCHITZ-DERIV"
sources: []
authored_by: ["claude"]
---

## Statement

Let $b>a$ and let $f:\mathbb{R}\to\mathbb{R}$ be $C^1$ on $[a,b]$. Let $g,h:\mathbb{R}\to\mathbb{R}$ be such that $f,g,h\in L^\infty(a,b)$ and, in the sense of [[Interval-Sobolev-Space]] on $(a,b)$ (written with interval integrals),
$$
\int_a^b f\varphi' = -\int_a^b g\varphi,\qquad \int_a^b g\varphi' = -\int_a^b h\varphi
$$
for every $\varphi\in C^1(\mathbb{R})$ with compact support contained in $(a,b)$. Thus $f\in W^{2,\infty}(a,b)$ with $f'=g$ and $f''=h$ weakly. Then the derivative of $f$ within $[a,b]$ (one-sided at the endpoints) is Lipschitz on $[a,b]$ with constant $\|h\|_{L^\infty(a,b)}$, the essential supremum of $h$ on $(a,b)$ (a finite number, since $h\in L^\infty$).

## Why it matters

In finite-difference and Hamilton–Jacobi error analysis one knows only that a solution lies in $W^{2,\infty}$ on an interval and is $C^1$ up to the endpoints, and needs a classical Lipschitz bound on the derivative up to the boundary. This is that bridge, with the optimal constant.

## Proof idea

By integration by parts (test functions vanish at $a$ and $b$), the classical derivative $F=f'$ is a weak derivative of $f$, so $F=g$ almost everywhere by uniqueness of weak derivatives. Hence $h$ is a weak derivative of $F$, which is bounded and continuous on $[a,b]$. The continuous representative theorem for $W^{1,\infty}(a,b)$ gives $F(x)-F(y)=\int_y^x h$ for all $x,y\in[a,b]$, and $|\int_y^x h|\le\|h\|_\infty|x-y|$.

## Fidelity

No printed source states this form, so this is a project lemma (it bridges $W^{2,\infty}(a,b)$ regularity, as used in numerical analysis of Hamilton–Jacobi–Bellman equations, to a pointwise Lipschitz bound). The Lean statement does not use a membership predicate for $W^{2,\infty}$: it assumes the existence of $g$ and $h$ with the two weak-derivative identities and $L^\infty$ bounds as printed above, which is exactly $f\in W^{2,\infty}(a,b)$ with $f$ itself, not just a representative, being $C^1$ on $[a,b]$. The constant is `(eLpNorm h ⊤ (volume.restrict (Ioo a b))).toNNReal`, the $L^\infty(a,b)$ norm of $h$. No hypothesis is vacuous: for instance $f(x)=x^2$, $g=2x$, $h=2$ satisfies all of them.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalLipschitzDeriv`

**Lean:** `AnalysisBase.Sobolev.lipschitzOnWith_derivWithin_of_weak_second_deriv`, in `AnalysisBase.Sobolev.IntervalLipschitzDeriv`

```lean
AnalysisBase.Sobolev.lipschitzOnWith_derivWithin_of_weak_second_deriv {a b : ℝ} (hab : a < b)
  {f g h : ℝ → ℝ} (hf1 : ContDiffOn ℝ 1 f (Set.Icc a b))
  (hf : MeasureTheory.MemLp f ⊤ (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hg : MeasureTheory.MemLp g ⊤ (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hh : MeasureTheory.MemLp h ⊤ (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hfg :
    ∀ (φ : ℝ → ℝ),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
            ∫ (x : ℝ) in a..b, f x * deriv φ x = -∫ (x : ℝ) in a..b, g x * φ x)
  (hgh :
    ∀ (φ : ℝ → ℝ),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
            ∫ (x : ℝ) in a..b, g x * deriv φ x = -∫ (x : ℝ) in a..b, h x * φ x) :
  LipschitzOnWith (MeasureTheory.eLpNorm h ⊤ (MeasureTheory.volume.restrict (Set.Ioo a b))).toNNReal
    (derivWithin f (Set.Icc a b)) (Set.Icc a b)
```

**Proof record:** [[Interval-W2-Infinity-Lipschitz-Derivative.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
