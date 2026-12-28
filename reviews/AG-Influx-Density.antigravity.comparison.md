# Fidelity Audit: `AG-Influx-Density`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §3, Lemma 3.1 (`eq:Fr_asymptotics`, line 446), with §2 conventions $a^- := \max\{-a, 0\}$ (line 384) and $e(\theta) := (\cos\theta, \sin\theta)$ (line 391).

- For a velocity field $v \in C^{1,\alpha}_{\mathrm{loc}}(\Omega; \mathbb{R}^2)$ and $x \in \Omega$, the angular integral in `eq:Fr_asymptotics` is
  $$\int_0^{2\pi} \bigl(e(\theta)^\top Dv(x) e(\theta)\bigr)^- \, d\theta.$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.influxDensity` has two parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(v : ℝ × ℝ → ℝ × ℝ)` | `source` | Velocity field $v$ (Lemma 3.1, line 446). |
| `(x : ℝ × ℝ)` | `source` | Point $x \in \Omega$ (Lemma 3.1, line 446). |

## 3. Definition verdicts

- **Body:** `∫ θ in (0 : ℝ)..2 * π, max (-dotPlane (fderiv ℝ v x (ePlane θ)) (ePlane θ)) 0` matches $\int_0^{2\pi} (e(\theta)^\top Dv(x) e(\theta))^- \, d\theta$ verbatim.
- **Carrier / type:** Returns `ℝ`.
- **Well-definedness independently of representatives:** Pointwise function of `v` and `x`; no representatives involved.
- **Characterization vs. consistency:** Exact characterization of the angular integral in `eq:Fr_asymptotics` whenever `v` is differentiable at `x`.
- **Arbitrary choice / junk values:** No `Classical.choose`. Where `v` is not differentiable at `x`, `fderiv ℝ v x = 0`, giving `0` (transparently documented in the Statement and Fidelity sections; all theorems using `influxDensity` assume `v` is $C^1$ on an open set containing `x`). Since `fderiv ℝ v x` is a continuous linear map, the integrand is always continuous on $[0, 2\pi]$, so the interval integral is always genuine.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Influx-Density.md` and `CrowdCollision.influxDensity` match `eq:Fr_asymptotics` verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Influx-Density`.
