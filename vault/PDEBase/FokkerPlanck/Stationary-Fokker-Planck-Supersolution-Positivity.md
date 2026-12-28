---
type: "theorem"
title: "Positivity dichotomy for stationary Fokker–Planck supersolutions"
summary: "A nonnegative C2 supersolution of the stationary Fokker–Planck equation ε Δm - div(m b) ≤ 0 with C1 drift on a connected open set is either identically zero there or strictly positive everywhere there."
tags: ["pde", "fokker-planck", "maximum-principle"]
aliases: []
lean: ["PDEBase.FokkerPlanck.stationary_fokker_planck_supersolution_pos_or_zero"]
challenge: "Challenges.PDEBase.FokkerPlanck.StationaryPositivity"
sources: ["evansPartialDifferentialEquations2010", "GilTru"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, $\varepsilon > 0$, and let $U \subseteq \mathbb{R}^d$ be open and preconnected. Let $m : \mathbb{R}^d \to \mathbb{R}$ be $C^2$ on $U$ with $m \ge 0$ on $U$, and let $b : \mathbb{R}^d \to \mathbb{R}^d$ be $C^1$ on $U$. Suppose that for every $x \in U$
$$
\varepsilon \sum_{i=1}^d \partial_{x_i}\partial_{x_i} m(x) - \sum_{i=1}^d \partial_{x_i}\bigl(b_i\, m\bigr)(x) \le 0,
$$
that is, $\varepsilon \Delta m - \operatorname{div}(m b) \le 0$ on $U$, where $\partial_{x_i}$ is the classical coordinate derivative of [[Smooth-Periodic-Function]]. Then either $m(x) = 0$ for every $x \in U$, or $m(x) > 0$ for every $x \in U$.

## Why it matters

It is the strong minimum principle in the form a density needs: a stationary distribution of a diffusion with drift cannot vanish at one point without vanishing everywhere. The whole-space and periodic results [[Stationary-Fokker-Planck-Positivity-Viscosity]], [[Stationary-Fokker-Planck-Positivity]], [[Stationary-Fokker-Planck-Periodic-Lower-Bound]] and [[Stationary-Fokker-Planck-Periodic-Integral-Positivity]] are consequences, and it is the stationary counterpart of [[Fokker-Planck-Positivity-Preservation]].

## Proof idea

Expand $\operatorname{div}(m b) = (\operatorname{div} b)\, m + b \cdot \nabla m$. Dividing by $\varepsilon$, the inequality reads $\Delta m + (-\varepsilon^{-1} b) \cdot \nabla m \le \varepsilon^{-1}(\operatorname{div} b)\, m$. Since $m \ge 0$, the right side is at most $c_+ m$ with $c_+ = \max(\varepsilon^{-1}\operatorname{div} b, 0) \ge 0$, which is continuous on $U$, hence locally bounded, as is $b$. If $m(a) = 0$ at some $a \in U$, then $a$ is a minimum of $m$ on $U$ with nonpositive value, and the strong minimum principle for $-\Delta - \beta \cdot \nabla + c$ with $c \ge 0$ (Evans, §6.4.2, Theorem 4, through the TauCeti interface `PDEBase.Elliptic.strong_minimum_principle_laplacian_drift_mass`) makes $m$ constant, hence $0$, on $U$. Otherwise $m > 0$ on $U$.

## Fidelity

1. Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.4.2, Theorem 4 (strong maximum principle with $c \ge 0$, printed p. 350), applied to the nondivergence form of the stationary Fokker–Planck operator; the strong minimum principle for linear elliptic operators is also Gilbarg–Trudinger, Theorem 3.5. Neither source states this result for the Fokker–Planck equation: it is a corollary written for this library (proposal `docs/proposals/STATIONARY-FOKKER-PLANCK-POSITIVITY.md`). The time-dependent counterpart is Gomes–Pimentel–Voskanyan, *Regularity Theory for Mean-Field Game Systems*, Proposition 4.3.
2. Differences from the source:
   - Evans states Theorem 4 for a bounded connected open set and a general uniformly elliptic operator with $u \in C^2(U) \cap C(\bar U)$. Here the principal part is $\varepsilon \Delta$, $U$ may be unbounded (only openness and preconnectedness are used), and no regularity up to the boundary is assumed.
   - The zeroth-order coefficient $\varepsilon^{-1}\operatorname{div} b$ has no sign; the sign condition $c \ge 0$ of Evans is obtained by replacing it by its positive part, which is legitimate because $m \ge 0$.
   - The statement is for supersolutions ($\le 0$); equality is the case of the corollaries. $U$ may be empty, and $d = 0$ is allowed; both cases are trivially true.
3. Vacuity check: $m$ is $C^2$ and $b$ is $C^1$ on the open set $U$, so every `partialDeriv` in `hpde` at a point of $U$ is a genuine derivative (the Fréchet derivative at an interior point), not Lean's junk value $0$. No integral or division appears. The hypotheses are satisfiable (for example $m = 1$, $b = 0$ on $U = \mathbb{R}^d$, or $m(x) = e^{-\|x\|^2/2}$, $b(x) = -x$, $\varepsilon = 1$), and both alternatives of the conclusion occur ($m = 0$ and $m = 1$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.StationaryPositivity`

**Lean:** `PDEBase.FokkerPlanck.stationary_fokker_planck_supersolution_pos_or_zero`, in `PDEBase.FokkerPlanck.StationaryPositivity`

```lean
PDEBase.FokkerPlanck.stationary_fokker_planck_supersolution_pos_or_zero {d : ℕ} {ε : ℝ} (hε : 0 < ε)
  {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUconn : IsPreconnected U)
  {m : EuclideanSpace ℝ (Fin d) → ℝ} {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  (hm : ContDiffOn ℝ 2 m U) (hb : ContDiffOn ℝ 1 b U) (hm_nonneg : ∀ x ∈ U, 0 ≤ m x)
  (hpde :
    ∀ x ∈ U,
      ε * ∑ i, AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m) x -
          ∑ i, AnalysisBase.Domains.partialDeriv i (fun y => (b y).ofLp i * m y) x ≤
        0) :
  (∀ x ∈ U, m x = 0) ∨ ∀ x ∈ U, 0 < m x
```

**Proof record:** [[Stationary-Fokker-Planck-Supersolution-Positivity.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
<!-- generated:end -->
