---
type: "theorem"
title: "Dual representation of W^{1,p}(I)"
summary: "For open I ⊆ ℝ and 1 ≤ p < ∞, every F ∈ (W^{1,p}(I))^* is represented by f₀, f₁ ∈ L^{p'}(I) as F(v) = ∫_I f₀ v + ∫_I f₁ v' with ‖F‖ = max(‖f₀‖, ‖f₁‖), and conversely every pair in L^{p'}(I) defines a unique F with ‖F‖ ≤ max(‖f₀‖, ‖f₁‖)."
tags: ["analysis", "sobolev", "functional-analysis", "duality"]
aliases: []
lean: ["AnalysisBase.Sobolev.intervalSobolevGraph_strongDual_representation", "AnalysisBase.Sobolev.existsUnique_intervalSobolevGraph_functional"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalDual"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $I \subseteq \mathbb{R}$ be an open set, let $1 \le p \le \infty$, and let $p'$ be the Hölder conjugate exponent of $p$. Consider the [[Interval-Sobolev-Spaces|interval Sobolev graph]] $W^{1,p}(I)$ equipped with the sum norm $\lVert v \rVert_{W^{1,p}(I)} = \lVert v \rVert_{L^p(I)} + \lVert v' \rVert_{L^p(I)}$.
1. If $p < \infty$, then for every continuous linear functional $F \in (W^{1,p}(I))^*$ there exist $f_0, f_1 \in L^{p'}(I)$ such that, for every $(v, v') \in W^{1,p}(I)$, both $f_0 v$ and $f_1 v'$ are integrable on $I$,
   $$
   F(v, v') = \int_I f_0(x)\,v(x)\,dx + \int_I f_1(x)\,v'(x)\,dx,
   $$
   and
   $$
   \lVert F \rVert = \max\bigl(\lVert f_0 \rVert_{L^{p'}(I)}, \lVert f_1 \rVert_{L^{p'}(I)}\bigr).
   $$
2. Conversely, for any $1 \le p \le \infty$ and any $f_0, f_1 \in L^{p'}(I)$, there exists a unique continuous linear functional $F \in (W^{1,p}(I))^*$ satisfying the integral formula above for all $(v, v') \in W^{1,p}(I)$, and any such $F$ satisfies $\lVert F \rVert \le \max(\lVert f_0 \rVert_{L^{p'}(I)}, \lVert f_1 \rVert_{L^{p'}(I)})$.

## Why it matters

This extends the dual representation of [[Interval-Sobolev-Zero-Dual]] from $W_0^{1,p}(I)$ to the full Sobolev space $W^{1,p}(I)$, covering continuous linear functionals that may involve boundary traces (such as inhomogeneous Neumann data).

## Proof idea

The proof is identical to [[Interval-Sobolev-Zero-Dual]]: apply Hahn–Banach to extend $F$ with the same norm from the closed subspace $W^{1,p}(I)$ to $L^p(I) \times_1 L^p(I)$, then represent the two coordinate functionals via $L^p$–$L^{p'}$ duality for $1 \le p < \infty$. The converse follows from Hölder's inequality.

## Fidelity

This formalizes Brezis (2011), Chapter 8, Section 8.3, Remark 21, printed p. 220, together with the converse direction for all $1 \le p \le \infty$. The challenge `Challenges.AnalysisBase.Sobolev.IntervalDual` states the target independently.

Vacuity check: the hypotheses are satisfiable (e.g., $I = (0, 1)$, $p = 2$, $F = 0$). The representation theorem explicitly asserts `Integrable` for both $f_0 v$ and $f_1 v'$ on $I$, preventing default-zero Bochner integrals. No `deriv` or division appears in either signature.

**Why $p=\infty$ is excluded from the representation.** Part 1 is for $p<\infty$ only (section 14 of `plan.md` asks for the reason). The dual of $L^\infty(I)$ is not $L^1(I)$, so a continuous functional on a space with $L^\infty$ components is in general not given by integration against $L^1$ densities: the Hahn–Banach proof extends $F$ to the $L^p\times L^p$ product and reads off its two coordinate functionals, which for $p=\infty$ lie in $(L^\infty)^*$ and need not have densities. The converse, part 2, holds for every $1\le p\le\infty$, since integration against an $L^{p'}$ density is a continuous functional by Hölder's inequality. The source's Remark 21, printed p. 220, states the representation for $1\le p<\infty$, so part 1 covers exactly the printed range, including $p=1$.

The carrier $I$ is an open set, `I : Opens ℝ`, as in Brezis, by the owner's decision R4 of 2 December 2026 (`pending_decisions.md`). An earlier version allowed an arbitrary set $I \subseteq \mathbb{R}$, and theorems that needed openness assumed it separately.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalDual`

**Lean:** `AnalysisBase.Sobolev.intervalSobolevGraph_strongDual_representation`, in `AnalysisBase.Sobolev.IntervalDual`

```lean
AnalysisBase.Sobolev.intervalSobolevGraph_strongDual_representation {I : TopologicalSpace.Opens ℝ}
  {p : ENNReal} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
  (F : StrongDual ℝ ↥(AnalysisBase.Sobolev.intervalSobolevGraph I p)) :
  ∃ f₀ f₁,
    (∀ (v : ↥(AnalysisBase.Sobolev.intervalSobolevGraph I p)),
        MeasureTheory.Integrable (fun x => ↑↑f₀ x * ↑↑(WithLp.fst ↑v) x)
            (MeasureTheory.volume.restrict ↑I) ∧
          MeasureTheory.Integrable (fun x => ↑↑f₁ x * ↑↑(WithLp.snd ↑v) x)
              (MeasureTheory.volume.restrict ↑I) ∧
            F v =
              (∫ (x : ℝ) in ↑I, ↑↑f₀ x * ↑↑(WithLp.fst ↑v) x) +
                ∫ (x : ℝ) in ↑I, ↑↑f₁ x * ↑↑(WithLp.snd ↑v) x) ∧
      ‖F‖ = max ‖f₀‖ ‖f₁‖
```

**Proof record:** [[Interval-Sobolev-Dual.proof]]

## Lean dependencies

- [[Interval-Sobolev-Spaces]]
<!-- generated:end -->
