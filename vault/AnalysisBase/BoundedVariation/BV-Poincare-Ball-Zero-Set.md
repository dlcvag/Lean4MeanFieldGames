---
type: "theorem"
title: "BV Sobolev–Poincaré inequality with a positive zero set"
summary: "A zero set occupying a fixed positive fraction of a ball lets variation control the critical norm without subtracting a mean."
tags: ["analysis", "bounded-variation", "sobolev-inequalities"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_poincare_ball_zero_set"]
challenge: "Challenges.AnalysisBase.BoundedVariation.SobolevInequalities"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$ with $d\ge2$, let $E=\mathbb R^d$ have its Euclidean norm and
Lebesgue measure $\mathcal L^d$, and set $p=d/(d-1)$. Use the variational supremum
$V_\Omega(f)$ of [[Bounded-Variation]]. For every real $\alpha$ with $0<\alpha\le1$,
there is a real constant $C_3>0$, depending only on $d$ and $\alpha$, with the following
property. For every $x\in E$, every real $r>0$, and every function $f:E\to\mathbb R$
that is locally integrable on the open ball
$B=B(x,r)=\{y\in E:\Vert y-x\Vert < r\}$, if $V_B(f)<\infty$ and
$$
\alpha\,\mathcal L^d(B)\le
\mathcal L^d\bigl(B\cap\{y\in E:f(y)=0\}\bigr),
$$
then
$$
\Vert f\Vert_{L^p(B)}\le C_3 V_B(f).
$$
The norm uses restricted Lebesgue measure without normalization. The constant is
independent of the center, radius, and function.

## Why it matters

A positive zero set fixes the additive constant that prevents a general bound of a
function by its variation on a ball. This form is useful for truncations and local
estimates in which a function is known to vanish on a substantial part of the domain.

## Proof idea

Use the integrated pairwise oscillation estimate underlying [[BV-Poincare-Ball]].
For $Z=B\cap\{f=0\}$ and every $z\in Z$, the norm of $f-f(z)$ is the norm of $f$.
Integrating only over $Z$ therefore bounds
$\mathcal L^d(Z)\Vert f\Vert_{L^p(B)}$ by a dimensional constant times
$\mathcal L^d(B)V_B(f)$. Apply the lower bound on the volume of $Z$ and cancel
$\alpha\mathcal L^d(B)$, which is positive and finite. This proof chooses a constant
proportional to $1/\alpha$; the theorem asserts only existence.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition
(2015), §5.6.1, Theorem 5.10(iii), has its statement on printed p. 216 and proof on
p. 217 (PDF pp. 232–233). The source assumes $f\in BV_{\mathrm{loc}}(\mathbb R^d)$
and $0<\alpha\le1$. Lean keeps the range of $\alpha$, but requires only local
integrability and finite variation on the chosen ball. Those conditions follow
from the source's assumptions and Definition 5.2 on printed p. 194, while imposing
no regularity outside the ball. The statement above records exactly these local
hypotheses. Unlike [[BV-Poincare-Ball]], this declaration has no separate integrability
conclusion; its conclusion is the norm bound alone.

The source's closed ball $B(x,r)$ is used for the norm and zero-set volume, and its
open interior $B^0(x,r)$ for $\Vert Df\Vert(B^0(x,r))$ (notation, printed p. 293).
Lean uses the open ball
throughout, and writes the latter quantity as the divergence-test supremum $V_B(f)$
of [[Bounded-Variation]]. The sphere is Lebesgue-null, so changing the ball in the
norm and zero-set volume has no effect. The exponent and the permitted dependence
of the constant on $d$ and $\alpha$ agree. The source proof gives a different
admissible expression for the constant, but neither theorem statement fixes it.
Lean makes the constant's positivity explicit; the source's constant can be enlarged
to ensure this. It also makes $d\ge2$ explicit, the range inherited in the source
from the exponent-one Sobolev inequality (Theorem 4.8, printed p. 162). The source
writes the zero-set condition as a volume ratio; multiplying by the positive finite
ball volume gives Lean's condition exactly.

Lean uses ambient real-valued representatives, not equivalence classes. Local
integrability makes the divergence pairings integrable and the zero set within the
ball measurable up to a null set; a separate measurability premise is unnecessary.
The norm, volume, and variation are extended nonnegative quantities, with
`ENNReal.ofReal` embedding the positive real constants. Finite variation makes the
bound finite, $d\ge2$ gives the usual finite critical exponent, and $r>0$ gives
positive finite ball volume. The endpoint $\alpha=1$ is included. The finite-variation
and $\alpha\le1$ premises are retained exactly even though the implementation's
estimate does not need to use them to establish the extended-value inequality.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.SobolevInequalities`

**Lean:** `AnalysisBase.BoundedVariation.bv_poincare_ball_zero_set`, in `AnalysisBase.BoundedVariation.SobolevInequalities`

```lean
AnalysisBase.BoundedVariation.bv_poincare_ball_zero_set {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
  (hα_pos : 0 < α) (hα_le : α ≤ 1) :
  ∃ C₃,
    0 < C₃ ∧
      ∀ (x : AnalysisBase.BoundedVariation.E d) {r : ℝ},
        0 < r →
          ∀ {f : AnalysisBase.BoundedVariation.E d → ℝ},
            MeasureTheory.LocallyIntegrableOn f (Metric.ball x r) MeasureTheory.volume →
              AnalysisBase.BoundedVariation.variation (Metric.ball x r) f < ⊤ →
                ENNReal.ofReal α * MeasureTheory.volume (Metric.ball x r) ≤
                    MeasureTheory.volume (Metric.ball x r ∩ {y | f y = 0}) →
                  MeasureTheory.eLpNorm f (↑d / (↑d - 1))
                      (MeasureTheory.volume.restrict (Metric.ball x r)) ≤
                    ENNReal.ofReal C₃ * AnalysisBase.BoundedVariation.variation (Metric.ball x r) f
```

**Proof record:** [[BV-Poincare-Ball-Zero-Set.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
