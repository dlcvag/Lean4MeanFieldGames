---
type: "theorem"
title: "Two-sided bound on the ergodic constant of a stationary mean-field game"
summary: "Combining the upper bound and first-order energy estimate bounds the absolute value of the ergodic constant by 2 C_F + 3 M_V."
tags: ["mfg", "stationary-existence", "a-priori-estimates", "ergodic-constant"]
aliases: []
lean: ["MFG.StationaryExistence.abs_ergodicConstant_le"]
challenge: "Challenges.MFG.StationaryExistence.FirstOrderEnergy"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 0$ be an integer, let $\epsilon \ge 0$, let $\overline{H}, C_F, M_V \in \mathbb{R}$, let $V, u, m$ be [[Smooth-Periodic-Function|smooth $\mathbb{Z}^d$-periodic functions]] on $\mathbb{R}^d$, and let $F : \mathbb{R} \to \mathbb{R}$ be continuous on $(0, \infty)$ with $F(s) \ge 0$ for all $s > 0$. Write $\partial_i$ for the [[Smooth-Periodic-Function|coordinate partial derivative]] and $(0, 1]^d$ for the [[Torus-Measure|unit cell]] with Lebesgue measure. Assume that $m(x) > 0$ and $\lvert V(x) \rvert \le M_V$ for all $x \in \mathbb{R}^d$, that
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
\lvert \overline{H} \rvert \le 2 C_F + 3 M_V.
$$

## Why it matters

A uniform two-sided a priori bound on $\overline{H}$ (independent of $\epsilon \ge 0$) is required for compactness and passage to the limit when constructing solutions to stationary mean-field game systems and studying the vanishing-viscosity limit.

## Proof idea

By [[Stationary-MFG-First-Order-Energy-Bound]] and nonnegativity of $\frac{1}{2}\lvert Du \rvert^2 (1 + m)$, we have $\frac{1}{2}\int_{(0,1]^d} m F(m) \, dx \le C_F + 2 M_V$, which together with the coupling growth inequality gives $0 \le \int_{(0,1]^d} F(m) \, dx \le 2 C_F + 2 M_V$ (in particular $C_F + M_V \ge 0$). Integrating the Hamilton–Jacobi equation over $(0, 1]^d$, using $\int_{(0,1]^d} \Delta u \, dx = 0$, $\frac{1}{2} \lvert Du \rvert^2 \ge 0$, and $\int_{(0,1]^d} V \, dx \ge -M_V$, gives the lower bound $\overline{H} \ge -M_V - (2 C_F + 2 M_V) = -(2 C_F + 3 M_V)$. On the other hand, [[Stationary-MFG-Ergodic-Constant-Upper-Bound]] gives $\overline{H} \le \sup V \le M_V \le 2 C_F + 3 M_V$.

## Fidelity

This is the local-coupling case of Gomes, Pimentel, and Voskanyan (`GPV`, 2016), Section 6.2, Corollary 6.4, printed pp. 62–63.

**Restricted case.** The source's standing assumptions (p. 61) allow the coupling to be local, $F(m(x))$ with a scalar function $F$, or nonlocal, an operator $F : \mathcal{P}(\mathbb{T}^d) \to C^\infty(\mathbb{T}^d)$. This note proves only the local case with $F : \mathbb{R} \to \mathbb{R}$, so it proves less than the source: the nonlocal coupling is not covered. The scalar $F$ is the setting the formalization works in, as it keeps the statement elementary; the nonlocal case would need a separate statement. This note therefore does not count as the source's result.

Differences from the source:
- Functions on $\mathbb{T}^d$ are represented as `SmoothPeriodic d`, integrals are over `euclideanCell d`, and $F$ is totalized as `F : ℝ → ℝ` with smoothness relaxed to `ContinuousOn F (Set.Ioi 0)`.
- The bound is given with the explicit constant $2 C_F + 3 M_V$ in place of a generic constant $C$, and $d \ge 0$ includes $d = 0$.
- Nonnegativity of $C_F$ and $M_V$ is not assumed separately: `|V 0| ≤ MV` forces $M_V \ge 0$, and $0 \le \int F(m) \le 2 C_F + 2 M_V$ forces $C_F + M_V \ge 0$.

Vacuity checks:
- As in [[Stationary-MFG-First-Order-Energy-Bound]], smoothness of $u, m \in \text{SmoothPeriodic } d$ guarantees genuine classical derivatives, and `ContinuousOn F (Set.Ioi 0)` together with `∀ x, 0 < m x` guarantees genuine integrability of all integrands on `euclideanCell d`.
- The hypotheses are satisfiable for every $d \ge 0$, $\epsilon \ge 0$, $M_V \ge 0$, and $C_F \ge 0$ (for example, $u = 0$, $m = 1$, $V = 0$, $F = 0$, $\overline{H} = 0$).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.StationaryExistence.FirstOrderEnergy`

**Lean:** `MFG.StationaryExistence.abs_ergodicConstant_le`, in `MFG.StationaryExistence.FirstOrderEnergy`

```lean
MFG.StationaryExistence.abs_ergodicConstant_le {d : ℕ} {ε Hbar CF MV : ℝ} (hε : 0 ≤ ε)
  (V u m : AnalysisBase.Domains.SmoothPeriodic d) (F : ℝ → ℝ) (hF_cont : ContinuousOn F (Set.Ioi 0))
  (hm_pos : ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m.toFun x)
  (hm_mass :
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, m.toFun x = 1)
  (hF_nonneg : ∀ s > 0, 0 ≤ F s)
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
  |Hbar| ≤ 2 * CF + 3 * MV
```

**Proof record:** [[Stationary-MFG-Ergodic-Constant-Bound.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Measure]]
<!-- generated:end -->
