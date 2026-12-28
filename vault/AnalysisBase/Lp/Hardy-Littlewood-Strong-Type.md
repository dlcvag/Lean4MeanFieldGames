---
type: "theorem"
title: "Hardy–Littlewood strong (p, p) maximal inequality, qualitative form"
summary: "For d ≥ 1 and 1 < p ≤ ∞, there exists C > 0 depending only on p and d such that the centered closed-ball Hardy–Littlewood maximal operator is bounded on Lᵖ(ℝᵈ)."
tags: ["lp-spaces", "maximal-function", "hardy-littlewood", "interpolation"]
aliases: ["Hardy-Littlewood-Strong-Type", "Folland Corollary 6.35"]
lean: ["AnalysisBase.Lp.hardy_littlewood_strong_type"]
challenge: "Challenges.AnalysisBase.Lp.MaximalFunction"
sources: ["FollandRealAnalysis"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 1$ and let $p \in (1, \infty]$. Then there exists a real constant $C > 0$ (depending only on $p$ and $d$) such that for every $f \in L^p(\mathbb{R}^d)$, the centered closed-ball Hardy–Littlewood maximal function

$$M f(x) = \sup_{r \in \mathbb{Q}_{> 0}} \frac{1}{\mu(\overline{B}(x, r))} \int_{\overline{B}(x, r)} \|f(y)\|_e \, d\mu(y)$$

belongs to $L^p(\mathbb{R}^d)$ and satisfies

$$\|M f\|_{L^p(\mathbb{R}^d)} \le C \, \|f\|_{L^p(\mathbb{R}^d)}.$$

## Why it matters

Strong $L^p$ boundedness of the Hardy–Littlewood maximal operator controls mollifiers, Poisson kernels, and singular integrals in $L^p(\mathbb{R}^d)$ for all $1 < p \le \infty$.

## Proof idea

For $p = \infty$, every ball average is bounded by $\|f\|_{L^\infty}$, so $C = 1$ works. For $1 < p < \infty$, split $f = f_L + f_H$ at each threshold $t > 0$ into $\lvert f \rvert \le t$ and $\lvert f \rvert > t$. Since $M f_L \le t$, subadditivity yields $\{2 t < M f\} \subseteq \{t < M f_H\}$, and the weak $(1, 1)$ bound on $f_H$ gives $t \, \mu(\{2 t < M f\}) \le 5^d \int_{\{\|f\| > t\}} \|f\|_e$. Substituting into the rescaled layer-cake formula for $\int (M f)^p$ yields $\|M f\|_{L^p} \le C \|f\|_{L^p}$ with $C = (2^p p \, 5^d / (p - 1))^{1/p}$.

## Fidelity

- **Source:** G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed. (Wiley, 1999), Chapter 6, Section 6.4, Corollary 6.35, printed p. 206 (the case $p=\infty$, $\|Hf\|_\infty \le \|f\|_\infty$, is immediate from the definition). Folland's Theorem 3.17 on p. 96 is only the weak type $(1,1)$ estimate, not this one; an earlier version of this note cited a nonexistent "Theorem 3.17(b)".
- **Disclosed restriction (constant).** Folland's Corollary 6.35 gives $\|Hf\|_p \le C_n \, \frac{p}{p-1} \|f\|_p$ for $1 < p < \infty$, with an explicit dependence on $p$ and a constant $C_n$ that depends only on the dimension. The Lean statement is weaker: for each fixed $p$ with $1 < p \le \infty$ it asserts only `∃ C, 0 < C ∧ …`, so $C$ may depend on $p$ and $d$ in an unspecified way, and the factor $p/(p-1)$ is not stated. The proof idea gives the explicit constant $C = (2^p p \, 5^d/(p-1))^{1/p} \le 2 \cdot 5^d \, p/(p-1)$, but the Lean statement does not record it. This is a restricted case of the source in the sense of section 7 of `plan.md`.
- **Differences:** Covers the full range $1 < p \le \infty$ via `p : ℝ≥0∞` with `1 < p`, expressing `M f` inline in `ℝ≥0∞` over positive rational radii. Folland's $Hf$ uses open balls and all real radii $r > 0$. The two maximal functions are equal at every point: spheres have measure zero, so the averages over the open and the closed ball agree, and the average is continuous in $r$ (Folland, Lemma 3.16), so the supremum over rational radii is the supremum over all radii.
- **Vacuity check:** Keeping `M f` in `ℝ≥0∞` (without `.toReal` truncation) ensures `MemLp (M f) p volume` genuinely certifies almost everywhere finiteness as well as $L^p$-integrability.

## References

- [@FollandRealAnalysis, Corollary 6.35, p. 206] variant: Folland states $\Vert Hf\Vert_p\le C_n\frac{p}{p-1}\Vert f\Vert_p$ for $1<p<\infty$ with $C_n$ depending only on the dimension and $H$ taken over open balls and all real radii; this note takes closed balls and positive rational radii, covers $p=\infty$ as well, and asserts only some constant $C(p,d)>0$, so the explicit dependence on $p$ is not recorded. Folland allows complex-valued f, whereas ours takes real-valued f. Anchor: "There is a constant".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.MaximalFunction`

**Lean:** `AnalysisBase.Lp.hardy_littlewood_strong_type`, in `AnalysisBase.Lp.MaximalFunction`

```lean
AnalysisBase.Lp.hardy_littlewood_strong_type {d : ℕ} [NeZero d] {p : ENNReal} (hp : 1 < p) :
  ∃ C,
    0 < C ∧
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
        MeasureTheory.MemLp f p MeasureTheory.volume →
          MeasureTheory.MemLp
              (fun x =>
                ⨆ r,
                  (MeasureTheory.volume (Metric.closedBall x ↑↑r))⁻¹ *
                    ∫⁻ (y : EuclideanSpace ℝ (Fin d)) in Metric.closedBall x ↑↑r, ‖f y‖ₑ)
              p MeasureTheory.volume ∧
            MeasureTheory.eLpNorm
                (fun x =>
                  ⨆ r,
                    (MeasureTheory.volume (Metric.closedBall x ↑↑r))⁻¹ *
                      ∫⁻ (y : EuclideanSpace ℝ (Fin d)) in Metric.closedBall x ↑↑r, ‖f y‖ₑ)
                p MeasureTheory.volume ≤
              ENNReal.ofReal C * MeasureTheory.eLpNorm f p MeasureTheory.volume
```

**Proof record:** [[Hardy-Littlewood-Strong-Type.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
