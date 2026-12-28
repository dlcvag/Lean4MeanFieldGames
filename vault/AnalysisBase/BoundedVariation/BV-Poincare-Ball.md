---
type: "theorem"
title: "BV Sobolev–Poincaré inequality on balls"
summary: "Local integrability and finite variation on a ball imply integrability and a critical norm bound after subtracting the mean."
tags: ["analysis", "bounded-variation", "sobolev-inequalities"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.bv_poincare_ball"]
challenge: "Challenges.AnalysisBase.BoundedVariation.SobolevInequalities"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $d\in\mathbb N$ with $d\ge2$, let $E=\mathbb R^d$ have its Euclidean norm and
Lebesgue measure $\mathcal L^d$, and set $p=d/(d-1)$. Use the variational supremum
$V_\Omega(f)$ of [[Bounded-Variation]]. There is a real constant $C_2>0$, depending
only on $d$, with the following property. For every $x\in E$, every real $r>0$, and
every function $f:E\to\mathbb R$ that is locally integrable on the open ball
$B=B(x,r)=\{y\in E:\Vert y-x\Vert < r\}$ and satisfies $V_B(f)<\infty$, one has
$f\in L^1(B)$ and
$$
\Vert f-f_B\Vert_{L^p(B)}\le C_2 V_B(f),
\qquad
f_B=\frac{1}{\mathcal L^d(B)}\int_B f(z)\,dz.
$$
The norm uses restricted Lebesgue measure without normalization; only the mean $f_B$
is normalized. The same constant works for all centers, radii, and functions.

## Why it matters

Subtracting the mean removes the constant functions that variation cannot control.
The bound gives critical integrability of oscillations on balls and provides local
estimates without requiring integrability or BV regularity outside the ball.

## Proof idea

First prove a smooth Sobolev estimate on the unit ball by a smooth extension and the
global compactly supported inequality. Combine it with an integrated difference
estimate along line segments, then rescale to arbitrary balls. Mollification on
smaller balls, followed by exhaustion, yields an estimate of
$\int_B\Vert f-f(z)\Vert_{L^p(B)}\,dz$ by a dimensional constant times
$\mathcal L^d(B)V_B(f)$. Its finiteness supplies one $z$ for which $f-f(z)\in L^p(B)$,
hence $f\in L^1(B)$. The mean is now well defined. Bound the deviation from the mean
by twice the deviation from any $f(z)$, integrate in $z$, and cancel the ball's volume.

## Fidelity

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition
(2015), §5.6.1, Theorem 5.10(ii), has its statement on printed p. 216 and proof on
p. 217 (PDF pp. 232–233). The source assumes $f\in BV_{\mathrm{loc}}(\mathbb R^d)$.
Lean instead assumes local integrability and finite variation only on the chosen ball;
the ambient function has no conditions outside it. These hypotheses are implied by
the source's assumptions, using Definition 5.2 on printed p. 194, but allow a more
local formulation. Lean also explicitly concludes integrability on the whole ball.
This is already available under the source's global local-BV assumption, whereas
under Lean's weaker local assumptions it is a substantive part of the theorem.

The source denotes the closed ball by $B(x,r)$ and its interior by $B^0(x,r)$
(notation, printed p. 293). Its
norm and mean use the closed ball, and its right-hand side is
$\Vert Df\Vert(B^0(x,r))$. Lean uses the open ball throughout and the divergence-test
supremum $V_B(f)$ from [[Bounded-Variation]] for the variation there. The sphere has
zero Lebesgue measure, so the norm and mean are unchanged; the variation remains on
the open ball, as in the source. The exponent and the constant's dependence only on
dimension agree. Neither statement asserts a best constant. Lean explicitly requires
a positive constant, which can always be obtained by enlarging the source's constant.
It also states $d\ge2$ explicitly, the dimension range inherited in the source from
the Sobolev inequality at exponent one (Theorem 4.8, printed p. 162).

Lean uses ambient representatives and extended nonnegative norms and variation, with
`ENNReal.ofReal` embedding $C_2$. The hypotheses make the right-hand side finite and
the exponent equal to the usual $d/(d-1)$. Local integrability makes every compactly
supported divergence pairing integrable. Positive radius gives positive finite ball
volume, and the explicit integrability conclusion ensures that the formal average
is the genuine normalized integral, rather than a default value for a nonintegrable
function. No differentiability of $f$ or separate measurability hypothesis is added.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.SobolevInequalities`

**Lean:** `AnalysisBase.BoundedVariation.bv_poincare_ball`, in `AnalysisBase.BoundedVariation.SobolevInequalities`

```lean
AnalysisBase.BoundedVariation.bv_poincare_ball {d : ℕ} (hd : 2 ≤ d) :
  ∃ C₂,
    0 < C₂ ∧
      ∀ (x : AnalysisBase.BoundedVariation.E d) {r : ℝ},
        0 < r →
          ∀ {f : AnalysisBase.BoundedVariation.E d → ℝ},
            MeasureTheory.LocallyIntegrableOn f (Metric.ball x r) MeasureTheory.volume →
              AnalysisBase.BoundedVariation.variation (Metric.ball x r) f < ⊤ →
                MeasureTheory.IntegrableOn f (Metric.ball x r) MeasureTheory.volume ∧
                  MeasureTheory.eLpNorm
                      (fun y =>
                        f y - ⨍ (z : AnalysisBase.BoundedVariation.E d) in Metric.ball x r, f z)
                      (↑d / (↑d - 1)) (MeasureTheory.volume.restrict (Metric.ball x r)) ≤
                    ENNReal.ofReal C₂ * AnalysisBase.BoundedVariation.variation (Metric.ball x r) f
```

**Proof record:** [[BV-Poincare-Ball.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
