---
type: "theorem"
title: "Sublevel Lp bound for log(1/m) via Jensen's inequality"
summary: "On a probability space, for p > 1 and a positive unit-mass density m with 1/m integrable, the integral of (log(1/m))^p on {m ≤ 1} is bounded by C + C (log ∫ 1/m)^p."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.exists_setIntegral_log_inv_rpow_le", "AnalysisBase.Lp.exists_setIntegral_log_inv_rpow_le_of_log_integral_inv_le"]
challenge: "Challenges.AnalysisBase.Lp.RegularityInequalities"
sources: ["GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $p > 1$.
- There exists a constant $C > 0$ (depending only on $p$) such that for every probability space $(\alpha, \mu)$ and every integrable, $\mu$-almost-everywhere positive function $m : \alpha \to \mathbb{R}$ with $\int_\alpha m \, d\mu = 1$ and $1 / m$ integrable, the function $(\ln(1 / m))^p$ is integrable on $\{x \mid m(x) \le 1\}$ and
$$
\int_{\{m \le 1\}} \left(\ln \frac{1}{m}\right)^p d\mu \le C + C \left(\ln \int_\alpha \frac{1}{m} \, d\mu\right)^p.
$$
- For every $K \ge 0$, there exists a constant $C > 0$ (depending only on $p$ and $K$) such that for every probability space $(\alpha, \mu)$, every $D \ge 0$, every $\gamma > 1$, and every integrable, $\mu$-almost-everywhere positive $m : \alpha \to \mathbb{R}$ with $\int_\alpha m \, d\mu = 1$, $1 / m$ integrable, and $\ln \int_\alpha (1 / m) \, d\mu \le K + K D^{2(\gamma - 1)}$, the function $(\ln(1 / m))^p$ is integrable on $\{x \mid m(x) \le 1\}$ and
$$
\int_{\{m \le 1\}} \left(\ln \frac{1}{m}\right)^p d\mu \le C + C D^{2 p (\gamma - 1)}.
$$

## Why it matters

Combined with [[Log-Density-Lp-Split-Bound]], this converts an $L^1$ bound on $1 / m$ into $L^p$ control of $\ln m$ for every $p > 1$, which is a key step in proving regularity for logarithmic mean-field games.

## Proof idea

By [[ConcaveOn-Log-Rpow]], $z \mapsto (\ln z)^p$ is concave on $[1 / A, \infty)$ for $A = e^{1 - p} \in (0, 1)$. On $\{m \le 1\}$, bound $(\ln(1 / m))^p \le (\ln \max(1 / m, 1 / A))^p$, apply Jensen's inequality on the probability space $(\alpha, \mu)$ to the integrable function $\max(1 / m, 1 / A) \ge 1 / A$, and bound $\int \max(1 / m, 1 / A) \le 1 / A + \int (1 / m)$. The second statement follows by substituting $\ln \int (1 / m) \le K + K D^{2(\gamma - 1)}$ and using $(a + b)^p \le 2^{p - 1}(a^p + b^p)$.

## Fidelity

This formalizes Gomes, Pimentel, and Voskanyan (2016), Lemma 9.4, printed pp. 84–85. The book states Lemma 9.4 for solutions of the logarithmic MFG system only to substitute an upper bound on $\ln \int (1 / m)$ from Lemma 9.1; here the probability-space Jensen estimate and its polynomial corollary are stated abstractly on any probability space. On $\{m > A\}$, replacing $1 + (1/m - 1)\mathbf{1}_{m \le A}$ with $\max(1/m, 1/A)$ keeps values inside the concavity ray $[1/A, \infty)$ everywhere.

Vacuity check: integrability of $m$ and $1/m$, a.e. positivity of $m$, unit mass, and the probability-measure assumption are explicit, and integrability of $(\ln(1/m))^p$ on $\{m \le 1\}$ is proved in the conclusion.

## References

- [@GPV, proof of Lemma 9.4, pp. 84-85] variant: the printed Lemma 9.4 is for a solution $(u,m)$ of the logarithmic MFG system (9.1)-(9.2) on $\mathbb{T}^d$, bounding $\int_{m \le 1} (\ln \tfrac1m)^p$ by $C + C \Vert Du \Vert_\infty^{2p(\gamma-1)}$. Ours extracts the Jensen step of its proof as an abstract statement on any probability space, with $\ln \int 1/m$ in place of the Lemma 9.1 bound, and then the substitution of a polynomial bound on it as the second part. The book concavifies $z \mapsto (\ln z)^p$ below $1/A$ by a linear extension $\Psi$ and splits cases on the average of $1/m$ over $\{m \le A\}$, and ours uses $\max(1/m, 1/A)$ and no case split. Anchor: "Jensen's inequality implies".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RegularityInequalities`

**Lean:** `AnalysisBase.Lp.exists_setIntegral_log_inv_rpow_le`, in `AnalysisBase.Lp.RegularityInequalities`

```lean
AnalysisBase.Lp.exists_setIntegral_log_inv_rpow_le.{u_1} {α : Type u_1} [MeasurableSpace α] {p : ℝ}
  (hp : 1 < p) :
  ∃ C > 0,
    ∀ (μ : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure μ] (m : α → ℝ),
      MeasureTheory.Integrable m μ →
        (∀ᵐ (x : α) ∂μ, 0 < m x) →
          ∫ (x : α), m x ∂μ = 1 →
            MeasureTheory.Integrable (fun x => 1 / m x) μ →
              MeasureTheory.IntegrableOn (fun x => Real.log (1 / m x) ^ p) {x | m x ≤ 1} μ ∧
                ∫ (x : α) in {x | m x ≤ 1}, Real.log (1 / m x) ^ p ∂μ ≤
                  C + C * Real.log (∫ (x : α), 1 / m x ∂μ) ^ p
```

**Proof record:** [[Log-Inverse-Density-Sublevel-Lp-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
