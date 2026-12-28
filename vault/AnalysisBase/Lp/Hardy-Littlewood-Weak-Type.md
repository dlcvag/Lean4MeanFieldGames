---
type: "theorem"
title: "Hardy–Littlewood Weak (1, 1) Maximal Inequality"
summary: "For f ∈ L¹(ℝᵈ) (d ≥ 1), the centered closed-ball Hardy–Littlewood maximal function is a.e. strongly measurable and satisfies t · vol{M f > t} ≤ 5ᵈ ‖f‖_{L¹} for all t ∈ [0, ∞]."
tags: ["lp-spaces", "maximal-function", "hardy-littlewood", "vitali-covering"]
aliases: ["Hardy-Littlewood-Weak-Type", "Folland Theorem 3.17"]
lean: ["AnalysisBase.Lp.hardy_littlewood_weak_type"]
challenge: "Challenges.AnalysisBase.Lp.MaximalFunction"
sources: ["FollandRealAnalysis"]
authored_by: ["antigravity"]
---

## Statement

Let $d \ge 1$ and let $f \in L^1(\mathbb{R}^d)$ with respect to Lebesgue measure $\mu$. Define the centered closed-ball Hardy–Littlewood maximal function $M f : \mathbb{R}^d \to [0, \infty]$ by

$$M f(x) = \sup_{r \in \mathbb{Q}_{> 0}} \frac{1}{\mu(\overline{B}(x, r))} \int_{\overline{B}(x, r)} \|f(y)\|_e \, d\mu(y).$$

Then:

1. $M f$ is almost everywhere strongly measurable with respect to $\mu$;
2. for every $t \in [0, \infty]$,
   $$t \, \mu\bigl(\{x \in \mathbb{R}^d \mid t < M f(x)\}\bigr) \le 5^d \|f\|_{L^1(\mathbb{R}^d)}.$$

## Why it matters

The weak $(1, 1)$ maximal inequality is the endpoint estimate behind strong $L^p$ boundedness of the Hardy–Littlewood maximal operator, the Lebesgue differentiation theorem, and Calderón–Zygmund regularity estimates.

## Proof idea

Replacing $f$ by an a.e. equal measurable representative leaves every ball integral unchanged, so $M f$ is a countable supremum of measurable functions (indexed by positive rationals) and hence almost everywhere strongly measurable. For $0 < t < \infty$, every $x$ with $t < M f(x)$ admits a closed ball $\overline{B}(x, r_x)$ with $t \, \mu(\overline{B}(x, r_x)) < \int_{\overline{B}(x, r_x)} \|f\|_e$, and the radii $r_x$ are uniformly bounded since $f \in L^1$. Applying the Vitali 5-covering lemma extracts a countable pairwise disjoint subfamily whose 5-fold dilates cover $\{t < M f\}$, giving $t \, \mu(\{t < M f\}) \le 5^d \sum_k t \, \mu(\overline{B}_k) \le 5^d \int_{\mathbb{R}^d} \|f\|_e$.

## Fidelity

- **Source:** G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed. (Wiley, 1999), Chapter 3, Section 3.4, Theorem 3.17 (The Maximal Theorem, which has no parts), printed p. 96. Folland states it for the centered operator over open balls with an unspecified constant $C$ depending only on the dimension (its proof gives $3^n$); this note uses closed balls and the constant $5^d$.
- **Not Evans–Gariepy.** An earlier version of this note also cited Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (CRC Press, 2015), Theorem 1.32, printed p. 43. That was wrong: Theorem 1.32 is on printed p. 53 and is the Lebesgue–Besicovitch differentiation theorem for a Radon measure (small-ball averages of a locally integrable $f$ tend to $f(x)$ almost everywhere), not a weak-$(1,1)$ maximal estimate. It involves the limit as the radius tends to $0$, while $Mf$ takes the supremum over all radii. Evans–Gariepy is therefore not a source of this statement and is no longer cited.
- **Independent corroboration.** Sawano–Di Fazio–Hakim, *Morrey Spaces*, volume I, Theorem `thm:1208-2` (the file `literature/books/SawanoDiFazioHakim2020/Sawano-di-Fazio-Hakim-textbook-Morrey-260514-vol1.tex`) states the weak-$(1,1)$ estimate for the uncentered maximal function with constant $3^n$, which dominates the centered operator used here; it is not in the bibliography and is named only as a check, not as a source.
- **Differences:** The supremum is taken over positive rational radii `r : {r : ℚ // 0 < r}` on closed balls (which coincides with the supremum over all $r > 0$ by regularity of Lebesgue measure) and written inline in `ℝ≥0∞` without introducing a custom public definition. The Vitali constant is $5^d$.
- **Vacuity check:** `[NeZero d]` ensures $d \ge 1$ so closed balls scale by $r^d$ with positive finite volume; all cases $t = 0$, $t = \infty$, and $0 < t < \infty$ are handled cleanly.

## References

- [@FollandRealAnalysis, Theorem 3.17, p. 96] variant: Folland states the weak $(1,1)$ estimate for the centered maximal function over open balls with an unspecified constant $C$ depending only on the dimension; this note uses closed balls with positive rational radii, the constant $5^d$, all $t\in[0,\infty]$, and adds almost everywhere strong measurability of $Mf$. Folland allows complex-valued f, whereas ours takes real-valued f. Anchor: "The Maximal Theorem".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.MaximalFunction`

**Lean:** `AnalysisBase.Lp.hardy_littlewood_weak_type`, in `AnalysisBase.Lp.MaximalFunction`

```lean
AnalysisBase.Lp.hardy_littlewood_weak_type {d : ℕ} [NeZero d] {f : EuclideanSpace ℝ (Fin d) → ℝ}
  (hf : MeasureTheory.MemLp f 1 MeasureTheory.volume) :
  MeasureTheory.AEStronglyMeasurable
      (fun x =>
        ⨆ r,
          (MeasureTheory.volume (Metric.closedBall x ↑↑r))⁻¹ *
            ∫⁻ (y : EuclideanSpace ℝ (Fin d)) in Metric.closedBall x ↑↑r, ‖f y‖ₑ)
      MeasureTheory.volume ∧
    ∀ (t : ENNReal),
      t *
          MeasureTheory.volume
            {x |
              t <
                ⨆ r,
                  (MeasureTheory.volume (Metric.closedBall x ↑↑r))⁻¹ *
                    ∫⁻ (y : EuclideanSpace ℝ (Fin d)) in Metric.closedBall x ↑↑r, ‖f y‖ₑ} ≤
        ENNReal.ofReal (5 ^ d) * MeasureTheory.eLpNorm f 1 MeasureTheory.volume
```

**Proof record:** [[Hardy-Littlewood-Weak-Type.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
