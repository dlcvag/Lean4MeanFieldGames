---
type: "theorem"
title: "First-order energy estimate for a stationary mean-field game"
summary: "Testing the stationary mean-field game system with the Lasry–Lions multipliers bounds the weighted Dirichlet energy and coupling integral by C_F + 2 M_V."
tags: ["mfg", "stationary-existence", "a-priori-estimates", "energy-estimate"]
aliases: []
lean: ["MFG.StationaryExistence.stationary_first_order_energy_bound"]
challenge: "Challenges.MFG.StationaryExistence.FirstOrderEnergy"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 0$ be an integer, let $\epsilon, \overline{H}, C_F, M_V \in \mathbb{R}$, let $V, u, m$ be [[Smooth-Periodic-Function|smooth $\mathbb{Z}^d$-periodic functions]] on $\mathbb{R}^d$, and let $F : \mathbb{R} \to \mathbb{R}$ be continuous on $(0, \infty)$. Write $\partial_i$ for the [[Smooth-Periodic-Function|coordinate partial derivative]] and $(0, 1]^d$ for the [[Torus-Measure|unit cell]] with Lebesgue measure. Assume that $m(x) > 0$ and $\lvert V(x) \rvert \le M_V$ for all $x \in \mathbb{R}^d$, that
$$
\int_{(0,1]^d} m(x) \, dx = 1,
$$
that $(u, m, \overline{H})$ satisfies the stationary mean-field game system
$$
-\epsilon \sum_{i=1}^d \partial_i (\partial_i u)(x) + \frac{1}{2} \sum_{i=1}^d \bigl(\partial_i u(x)\bigr)^2 + V(x) = F\bigl(m(x)\bigr) + \overline{H}
$$
and
$$
-\epsilon \sum_{i=1}^d \partial_i (\partial_i m)(x) - \sum_{i=1}^d \partial_i \bigl(m \cdot \partial_i u\bigr)(x) = 0
$$
for all $x \in \mathbb{R}^d$, and that the coupling satisfies
$$
\int_{(0,1]^d} F\bigl(m(x)\bigr) \, dx \le C_F + \frac{1}{2} \int_{(0,1]^d} m(x) F\bigl(m(x)\bigr) \, dx.
$$
Then
$$
\int_{(0,1]^d} \left( \frac{1}{2} \sum_{i=1}^d \bigl(\partial_i u(x)\bigr)^2 \bigl(1 + m(x)\bigr) + \frac{1}{2} m(x) F\bigl(m(x)\bigr) \right) dx \le C_F + 2 M_V.
$$

## Why it matters

This is the fundamental first-order Lasry–Lions energy estimate for stationary mean-field games on the torus. It gives uniform $L^2$ control of $Du$ and $\sqrt{m}\,Du$ together with the coupling energy $\int m F(m)$, independent of the viscosity $\epsilon$, and is the main ingredient in bounding the ergodic constant in [[Stationary-MFG-Ergodic-Constant-Bound]].

## Proof idea

Multiply the Hamilton–Jacobi equation by $m - 1$ and the Fokker–Planck equation by $-u$, add the two identities, and integrate over the periodic unit cell $(0, 1]^d$. Periodic integration by parts cancels the two second-order terms $-\epsilon \Delta u (m - 1)$ and $\epsilon \Delta m \cdot u$ against each other, transforms the divergence term $-\operatorname{div}(m Du) u$ into $m \lvert Du \rvert^2$, and eliminates $\overline{H}(m - 1)$ because $\int_{(0,1]^d} m = 1$. This yields the Lasry–Lions identity
$$
\int_{(0,1]^d} \left( \frac{1}{2} \lvert Du \rvert^2 (1 + m) + m F(m) \right) dx = \int_{(0,1]^d} \bigl( V (m - 1) + F(m) \bigr) dx.
$$
Using $\lvert V(x) \rvert \le M_V$ and $\lvert m(x) - 1 \rvert \le m(x) + 1$ (since $m > 0$) bounds $\int_{(0,1]^d} V (m - 1) \, dx \le 2 M_V$, and applying the coupling growth inequality absorbs $\frac{1}{2} \int m F(m)$ into the left-hand side.

## Fidelity

This is the local-coupling case of Gomes, Pimentel, and Voskanyan (`GPV`, 2016), Section 6.2, Proposition 6.3, printed p. 62.

**Restricted case.** The source's standing assumptions (p. 61) allow the coupling to be local, $F(m(x))$ with a scalar function $F$, or nonlocal, an operator $F : \mathcal{P}(\mathbb{T}^d) \to C^\infty(\mathbb{T}^d)$. This note proves only the local case with $F : \mathbb{R} \to \mathbb{R}$, so it proves less than the source: the nonlocal coupling is not covered. The scalar $F$ is the setting the formalization works in, as it keeps the statement elementary; the nonlocal case would need a separate statement. This note therefore does not count as the source's result.

Differences from the source:
- Functions on $\mathbb{T}^d$ are represented as smooth $\mathbb{Z}^d$-periodic lifts (`SmoothPeriodic d`) and integrals are taken over the half-open unit cell `euclideanCell d` with Lebesgue measure.
- Smoothness of $F$ on $(0, \infty)$ is relaxed to continuity (`ContinuousOn F (Set.Ioi 0)`), with $F$ totalized as `F : ℝ → ℝ`.
- The viscosity $\epsilon \in \mathbb{R}$ is unconstrained (the integration-by-parts cancellation of the Laplacian terms does not require $\epsilon \ge 0$), and $F \ge 0$ is not needed here.
- The right-hand side constant is explicit as $C_F + 2 M_V$ rather than an unspecified constant $C$, and $d \ge 0$ includes $d = 0$.

Vacuity checks:
- Because $u$ and $m$ are `SmoothPeriodic d`, every `partialDeriv` in `hHJ`, `hFP`, and the conclusion is applied to a globally smooth function and is a genuine classical derivative.
- Because `ContinuousOn F (Set.Ioi 0)` and `∀ x, 0 < m x` hold with $m$ continuous, both $x \mapsto F(m(x))$ and $x \mapsto m(x) F(m(x))$ are continuous on $\mathbb{R}^d$, as are all other integrands; hence every Bochner integral over the bounded cell `euclideanCell d` is genuine and cannot default to $0$ from non-integrability.
- The hypotheses are satisfiable for every $d \ge 0$, $\epsilon \in \mathbb{R}$, $M_V \ge 0$, and $C_F \ge 0$ (for example, $u = 0$, $m = 1$, $V = 0$, $F = 0$, $\overline{H} = 0$). For $d = 0$, `euclideanCell 0` has measure $1$, the coordinate sums are $0$, $m(0) = 1$, and the bound reduces non-vacuously to $\frac{1}{2} F(1) \le C_F + 2 M_V$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.StationaryExistence.FirstOrderEnergy`

**Lean:** `MFG.StationaryExistence.stationary_first_order_energy_bound`, in `MFG.StationaryExistence.FirstOrderEnergy`

```lean
MFG.StationaryExistence.stationary_first_order_energy_bound {d : ℕ} {ε Hbar CF MV : ℝ}
  (V u m : AnalysisBase.Domains.SmoothPeriodic d) (F : ℝ → ℝ) (hF_cont : ContinuousOn F (Set.Ioi 0))
  (hm_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m.toFun x)
  (hm_mass :
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m.toFun x = 1)
  (hHJ :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -ε *
              ∑ i,
                AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i u.toFun)
                  x +
            1 / 2 * ∑ i, AnalysisBase.Domains.partialDeriv i u.toFun x ^ 2 +
          V.toFun x =
        F (m.toFun x) + Hbar)
  (hFP :
    ∀ (x : EuclideanSpace ℝ (Fin d)),
      -ε *
            ∑ i,
              AnalysisBase.Domains.partialDeriv i (AnalysisBase.Domains.partialDeriv i m.toFun) x -
          ∑ i,
            AnalysisBase.Domains.partialDeriv i
              (fun y => m.toFun y * AnalysisBase.Domains.partialDeriv i u.toFun y) x =
        0)
  (hV_bdd : ∀ (x : EuclideanSpace ℝ (Fin d)), |V.toFun x| ≤ MV)
  (hF_cond :
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, F (m.toFun x) ≤
      CF +
        1 / 2 *
          ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
            m.toFun x * F (m.toFun x)) :
  ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
      (1 / 2 * ∑ i, AnalysisBase.Domains.partialDeriv i u.toFun x ^ 2) * (1 + m.toFun x) +
        1 / 2 * (m.toFun x * F (m.toFun x)) ≤
    CF + 2 * MV
```

**Proof record:** [[Stationary-MFG-First-Order-Energy-Bound.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
