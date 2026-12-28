---
type: "theorem"
title: "Euclidean isoperimetric inequality for bounded sets of finite perimeter"
summary: "In dimension d >= 2, there is a positive constant C_1 depending only on d such that every bounded Borel set of finite perimeter satisfies |S|^{1 - 1/d} <= C_1 V_{R^d}(1_S)."
tags: ["analysis", "bounded-variation"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.isoperimetric_inequality"]
challenge: "Challenges.AnalysisBase.BoundedVariation.IsoperimetricInequalities"
sources: ["evansgariepy2015"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$ satisfy $d \ge 2$, let $E = \mathbb{R}^d$ carry its Euclidean norm, Borel $\sigma$-algebra, and Lebesgue measure $\mathcal{L}^d$, and let $V_E$ denote the variational supremum on $E$ from [[Bounded-Variation]]. For $S \subseteq E$, let $\mathbf{1}_S : E \to \mathbb{R}$ denote its characteristic function. There exists a real constant $C_1 > 0$, depending only on $d$, such that for every bounded Borel measurable set $S \subseteq E$ with $V_E(\mathbf{1}_S) < \infty$,
$$\mathcal{L}^d(S)^{1 - 1/d} \le C_1 \, V_E(\mathbf{1}_S)$$
in $[0, \infty]$.

## Why it matters

The global isoperimetric inequality controls the volume of a set in $\mathbb{R}^d$ by its distributional perimeter, bridging geometric perimeter bounds and $L^{d/(d-1)}$ Sobolev estimates for discontinuous functions.

## Proof idea

Because $S$ is bounded and Borel measurable, $\mathbf{1}_S \in L^1(E)$, and since $V_E(\mathbf{1}_S) < \infty$, we have $\mathbf{1}_S \in BV(E)$. Applying [[BV-Sobolev-Inequality]] at the critical exponent $p = d/(d - 1)$ with $1/p = 1 - 1/d$ yields $\|\mathbf{1}_S\|_{L^p(E)} = \mathcal{L}^d(S)^{1 - 1/d} \le C_1 V_E(\mathbf{1}_S)$.

## Fidelity

Evans and Gariepy (2015), Section 5.6.2, Theorem 5.11(i), printed p. 217. Three differences from the source are recorded: (1) the dimension bound $d \ge 2$ (`hd : 2 ≤ d`), inherited from the BV Sobolev inequality (Theorem 5.10(i), printed p. 216, and Theorem 4.8, printed p. 162), is made explicit; (2) the constant $C_1 > 0$ is existentially quantified rather than referencing the named constant $C_1$ from Theorem 5.10(i); and (3) $\mathcal{L}^d$ is Mathlib's Borel `volume` (`MeasurableSet S` means Borel measurable rather than Lebesgue measurable; since every Lebesgue measurable set differs from a Borel set by a null set without changing `volume S` or $V_E(\mathbf{1}_S)$, this is standard for Borel representatives), and perimeter $\|\partial S\|(\mathbb{R}^d)$ is written directly as `variation univ (S.indicator (fun _ => (1 : ℝ)))` from [[Bounded-Variation]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.IsoperimetricInequalities`

**Lean:** `AnalysisBase.BoundedVariation.isoperimetric_inequality`, in `AnalysisBase.BoundedVariation.IsoperimetricInequalities`

```lean
AnalysisBase.BoundedVariation.isoperimetric_inequality {d : ℕ} (hd : 2 ≤ d) :
  ∃ C₁,
    0 < C₁ ∧
      ∀ (S : Set (AnalysisBase.BoundedVariation.E d)),
        MeasurableSet S →
          Bornology.IsBounded S →
            AnalysisBase.BoundedVariation.variation Set.univ (S.indicator fun x => 1) < ⊤ →
              MeasureTheory.volume S ^ (1 - 1 / ↑d) ≤
                ENNReal.ofReal C₁ *
                  AnalysisBase.BoundedVariation.variation Set.univ (S.indicator fun x => 1)
```

**Proof record:** [[Isoperimetric-Inequality.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
