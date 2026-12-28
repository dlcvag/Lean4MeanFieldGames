---
type: "theorem"
title: "Non-Reflexivity of $L^1(\\Omega)$"
summary: "For n ≥ 1 and any nonempty open subset Ω ⊆ ℝⁿ, the real Lebesgue space L¹(Ω) is not reflexive."
tags: ["lp-spaces", "functional-analysis", "reflexivity", "non-reflexivity"]
aliases: ["L1-Not-Reflexive", "Friedman Corollary 4.14.7"]
lean: ["AnalysisBase.Lp.not_reflexive_l1_open"]
challenge: "Challenges.AnalysisBase.Lp.L1NotReflexive"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $n \in \mathbb{N}$ satisfy $0 < n$, and let $\Omega \subseteq \mathbb{R}^n$ be a nonempty open subset. Then the real Lebesgue space $L^1(\Omega)$ (equipped with Lebesgue measure restricted to $\Omega$) is not reflexive: the canonical evaluation map

$$\kappa : L^1(\Omega) \to (L^1(\Omega))^{\star\star}$$

is not surjective.

## Why it matters

Unlike $L^p(\Omega)$ for $1 < p < \infty$, bounded sequences in $L^1(\Omega)$ need not have weakly convergent subsequences in $L^1(\Omega)$ because mass can concentrate to a Dirac measure. This failure of reflexivity motivates moving to spaces of Radon measures or using Dunford–Pettis uniform integrability criteria in PDE and mean field games.

## Proof idea

Pick $x_0 \in \Omega$ and $r > 0$ such that the open ball $B(x_0, r) \subseteq \Omega$, and set $B_k = B(x_0, r / (k + 1))$. The normalized indicator functions $u_k = \lvert B_k \rvert^{-1} \mathbf{1}_{B_k}$ form a bounded sequence in $L^1(\Omega)$ with $\|u_k\|_{L^1} = 1$ and $\int_\Omega u_k = 1$. If $L^1(\Omega)$ were reflexive, a subsequence would converge weakly to some $u_0 \in L^1(\Omega)$, giving $\int_\Omega u_0 = 1$ by testing against $1$ while $\int_{\Omega \setminus B_m} u_0 = 0$ for every $m$ by testing against $\mathbf{1}_{B_m^c}$. Since $0 < n$, $\{x_0\}$ has Lebesgue measure zero, so dominated convergence forces $\int_\Omega u_0 = 0$, a contradiction.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 4, Section 4.14, Corollary 4.14.7, printed p. 181.
- **Differences:** Friedman states that $L^1(\Omega)$ is not reflexive for an open set $\Omega \subseteq \mathbb{R}^n$ (with $n \ge 1$ implicit from Section 1.7, p. 16). In Lean, both `0 < n` and `Ω.Nonempty` are stated explicitly because `L¹(Set.univ)` on `EuclideanSpace ℝ (Fin 0)` is one-dimensional and reflexive, and `L¹(∅)` is the zero space and reflexive. The Lean theorem fixes real scalars (`Lp ℝ 1 (volume.restrict Ω)`) and expresses reflexivity as surjectivity of `NormedSpace.inclusionInDoubleDual ℝ`.
- **Vacuity check:** Both hypotheses `0 < n` and `Ω.Nonempty` (together with `IsOpen Ω`) are necessary and easily satisfied (for example `n = 1`, `Ω = Set.univ`), and no degenerate convention (`fderiv`, division by zero, or non-integrable Bochner integral) appears in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.L1NotReflexive`

**Lean:** `AnalysisBase.Lp.not_reflexive_l1_open`, in `AnalysisBase.Lp.L1NotReflexive`

```lean
AnalysisBase.Lp.not_reflexive_l1_open {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
  (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
  ¬Function.Surjective
      ⇑(NormedSpace.inclusionInDoubleDual ℝ
          ↥(MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict Ω)))
```

**Proof record:** [[L1-Not-Reflexive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
