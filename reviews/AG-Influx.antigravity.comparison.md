# Fidelity Audit: `AG-Influx`

Verdict: PASS

Rechecked on 9 December 2026: the Lean definition `CrowdCollision.influx` is unchanged; the note's Statement and Fidelity sections were updated to state explicitly the intended domain ($m, v$ continuous, $r > 0$) and the total-definition convention outside it. Every row of the binder table and every definition verdict still holds.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §3 (lines 437–440), with §2 conventions $a^+ := \max\{a, 0\}$ (line 384) and the circle parametrization $y = x + r e(\theta)$, $\nu(y) = e(\theta)$, $ds = r\,d\theta$ (lines 388–391).

- For density $m$, velocity $v$, center $x \in \Omega$, and radius $r > 0$,
  $$F_r(x) := \int_{\partial B_r(x)} m(y)\bigl(-(v(y) - v(x))\cdot \nu(y)\bigr)^+ \, ds = \int_0^{2\pi} m(x + r e(\theta))\bigl(-(v(x + r e(\theta)) - v(x))\cdot e(\theta)\bigr)^+ r \, d\theta.$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.influx` has four parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(m : ℝ × ℝ → ℝ)` | `source` | Crowd density $m$ (line 439). |
| `(v : ℝ × ℝ → ℝ × ℝ)` | `source` | Velocity field $v$ (line 439). |
| `(x : ℝ × ℝ)` | `source` | Circle center $x$ (line 438). |
| `(r : ℝ)` | `source` | Circle radius $r$ (line 438; theorems assume $0 < r < \rho$). |

## 3. Definition verdicts

- **Body:** `∫ θ in (0 : ℝ)..2 * π, m (x + r • ePlane θ) * max (-dotPlane (v (x + r • ePlane θ) - v x) (ePlane θ)) 0 * r` matches the parametrized circle integral verbatim (using the Euclidean circle parametrization `x + r • ePlane θ`, independent of the sup-norm metric on `ℝ × ℝ`).
- **Carrier / type:** Returns `ℝ`.
- **Well-definedness independently of representatives:** Explicit parametrized integral of `(m, v, x, r)`; no representatives involved.
- **Characterization vs. consistency:** Exact characterization of $F_r(x)$ for $r > 0$ and continuous $m, v$ on $\partial B_r(x)$.
- **Arbitrary choice / junk values:** No `Classical.choose`. If the integrand is not interval-integrable on $[0, 2\pi]$, the interval integral returns `0`; for $r \le 0$ the expression is not a boundary flux. All theorems using `influx` restrict to $0 < r < \rho$ with continuous $m, v$ on the circle.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Influx.md` and `CrowdCollision.influx` match §2–3 faithfully.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Influx`.
