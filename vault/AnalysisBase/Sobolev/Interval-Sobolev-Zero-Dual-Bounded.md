---
type: "theorem"
title: "Gradient-only dual representation of $W_0^{1,p}(a, b)$ on a bounded interval"
summary: "On a bounded open interval (a, b) with 1 ≤ p < ∞, every F ∈ (W₀^{1,p}(a, b))^* is represented with f₀ = 0 as F(v) = ∫_a^b f₁ v' for some f₁ ∈ L^{p'}(a, b) whose L^{p'} norm equals the dual norm of F with respect to ‖v'‖_{L^p}."
tags: ["analysis", "sobolev", "functional-analysis", "duality"]
aliases: []
lean: ["AnalysisBase.Sobolev.intervalSobolevZero_strongDual_representation_bounded"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalDual"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $a < b$, let $1 \le p < \infty$, and let $p'$ be the Hölder conjugate exponent of $p$. For every continuous linear functional $F$ on the [[Interval-Sobolev-Spaces|zero-boundary interval Sobolev space]] $W_0^{1,p}(a, b)$, there exists $f_1 \in L^{p'}(a, b)$ such that:
1. for every $(v, v') \in W_0^{1,p}(a, b)$, the product $f_1 v'$ is integrable on $(a, b)$ and
   $$
   F(v, v') = \int_{(a, b)} f_1(x)\,v'(x)\,dx;
   $$
2. $\lVert f_1 \rVert_{L^{p'}(a, b)}$ is the least nonnegative real number $M$ satisfying $\lvert F(v, v') \rvert \le M \lVert v' \rVert_{L^p(a, b)}$ for all $(v, v') \in W_0^{1,p}(a, b)$.

## Why it matters

On a bounded interval $(a, b)$, Poincaré's inequality makes $\lVert v' \rVert_{L^p(a, b)}$ an equivalent norm on $W_0^{1,p}(a, b)$, allowing every element of $W^{-1,p'}(a, b)$ to be written purely as a distributional derivative $-f_1'$ with $f_1 \in L^{p'}(a, b)$ and exact gradient-dual norm $\lVert f_1 \rVert_{L^{p'}(a, b)}$.

## Proof idea

By Poincaré's inequality on $(a, b)$, the map $(v, v') \mapsto v'$ is an injective continuous linear map from $W_0^{1,p}(a, b)$ onto a closed subspace $V \subseteq L^p(a, b)$ with continuous inverse. Transport $F$ to a continuous linear functional on $V$ whose operator norm is the least $M \ge 0$ with $\lvert F(v, v') \rvert \le M \lVert v' \rVert_{L^p}$, extend it by Hahn–Banach to $L^p(a, b)$ with the same norm, and apply $L^p$–$L^{p'}$ duality to obtain $f_1 \in L^{p'}(a, b)$ realizing both the integral formula and the least-bound identity.

## Fidelity

This formalizes the final bounded-interval clause of Brezis (2011), Chapter 8, Section 8.3, Proposition 8.14, printed p. 220. As noted in the proposal, when $f_0 = 0$ is imposed, $\lVert f_1 \rVert_{L^{p'}}$ equals the dual norm of $F$ with respect to the gradient norm $\lVert v' \rVert_{L^p}$ (not the sum norm $\lVert v \rVert_{L^p} + \lVert v' \rVert_{L^p}$); Lean expresses this cleanly via `IsLeast {M : ℝ | 0 ≤ M ∧ ∀ v, |F v| ≤ M * ‖v.snd‖} ‖f₁‖`, avoiding any `sSup` junk values. The challenge `Challenges.AnalysisBase.Sobolev.IntervalDual` states the target independently.

Vacuity check: the hypotheses are satisfiable (e.g., $a = 0$, $b = 1$, $p = 2$, $F = 0$). Integrability of $f_1 v'$ on $(a, b)$ is explicitly asserted alongside the integral formula. No `deriv` or division appears in the signature.

**Why $p=\infty$ is excluded.** The statement is for $1\le p<\infty$ (section 14 of `plan.md` asks for the reason). Brezis defines $W_0^{1,p}(I)$ only for $p<\infty$, as the closure of $C^1_c(I)$ in the norm (printed p. 217), and Proposition 8.14 is for $1\le p<\infty$ (p. 219). Independently, the dual of $L^\infty$ is not $L^1$, so a continuous functional need not be given by an $L^{p'}$ density with $p'=1$ when $p=\infty$, and the proof of the representation does not extend.

The carrier $I$ is an open set, `I : Opens ℝ`, as in Brezis, by the owner's decision R4 of 2 December 2026 (`pending_decisions.md`). An earlier version allowed an arbitrary set $I \subseteq \mathbb{R}$, and theorems that needed openness assumed it separately.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalDual`

**Lean:** `AnalysisBase.Sobolev.intervalSobolevZero_strongDual_representation_bounded`, in `AnalysisBase.Sobolev.IntervalDual`

```lean
AnalysisBase.Sobolev.intervalSobolevZero_strongDual_representation_bounded {a b : ℝ} (hab : a < b)
  {p : ENNReal} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
  (F :
    StrongDual ℝ
      ↥(AnalysisBase.Sobolev.intervalSobolevZero { carrier := Set.Ioo a b, is_open' := ⋯ } p)) :
  ∃ f₁,
    (∀
        (v :
          ↥(AnalysisBase.Sobolev.intervalSobolevZero { carrier := Set.Ioo a b, is_open' := ⋯ } p)),
        MeasureTheory.Integrable (fun x => ↑↑f₁ x * ↑↑(WithLp.snd ↑v) x)
            (MeasureTheory.volume.restrict (Set.Ioo a b)) ∧
          F v = ∫ (x : ℝ) in Set.Ioo a b, ↑↑f₁ x * ↑↑(WithLp.snd ↑v) x) ∧
      IsLeast
        {M |
          0 ≤ M ∧
            ∀
              (v :
                ↥(AnalysisBase.Sobolev.intervalSobolevZero { carrier := Set.Ioo a b, is_open' := ⋯ }
                    p)),
              |F v| ≤ M * ‖WithLp.snd ↑v‖}
        ‖f₁‖
```

**Proof record:** [[Interval-Sobolev-Zero-Dual-Bounded.proof]]

## Lean dependencies

- [[Interval-Sobolev-Spaces]]
<!-- generated:end -->
