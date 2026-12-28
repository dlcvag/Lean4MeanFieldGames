---
type: "theorem"
title: "Mass conservation for the finite-state Kolmogorov equation"
summary: "Total mass is constant along any solution of the forward Kolmogorov ODE driven by zero-row-sum rate matrices."
tags: ["mfg", "finite-state", "kolmogorov", "project-lemma"]
aliases: []
lean: ["MFG.FiniteState.kolmogorov_sum_eq_initial"]
challenge: "Challenges.MFG.FiniteState.Kolmogorov"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $Q : \mathbb{R} \to \iota \to \iota \to \mathbb{R}$, let $m_0 : \iota \to \mathbb{R}$, let $T \in \mathbb{R}$ with $0 \le T$, and let $m : \mathbb{R} \to \iota \to \mathbb{R}$ be a [[Finite-State-Kolmogorov-Solution|finite-state Kolmogorov solution]] on $[0, T]$ with rate family $Q$ and initial data $m_0$. Suppose that $\sum_{i \in \iota} Q_{ji}(t) = 0$ for every $t \in [0, T]$ and every $j \in \iota$. Then for every $t \in [0, T]$,
$$
\sum_{i \in \iota} m_i(t) = \sum_{i \in \iota} m_{0,i}.
$$

## Why it matters

Mass conservation is the first half of probability-simplex invariance for the forward Kolmogorov equation and ensures that solutions of autonomous potential MFGs remain in the constant-mass affine hyperplane along which the potential $\Phi$ is differentiated.

## Proof idea

Differentiate $S(s) = \sum_{i \in \iota} m_i(s)$ within $[0, T]$ using the Kolmogorov ODE and exchange the finite sums to obtain $S'(s) = \sum_{j \in \iota} m_j(s) \sum_{i \in \iota} Q_{ji}(s) = 0$. Since $S$ is continuous on $[0, T]$ with zero derivative on the interior, $S$ is both nondecreasing and nonincreasing on $[0, T]$, hence constant and equal to $S(0) = \sum_{i \in \iota} m_{0,i}$.

## Fidelity

The setting is that of Gomes, Mohr and Souza (2013), arXiv:1203.3173v1, Section 2 (context only). The preprint introduces the Kolmogorov equation (1) in Section 2.1 (printed p. 4) and says there that the distribution stays in the simplex, without proof; it does not state mass conservation for signed solutions with merely zero-row-sum rates. Gomes, Pimentel and Voskanyan (2016), Section 4.1, Proposition 4.1, is the continuous-state analogue (context only). Only zero row sums of $Q(t)$ are required (not off-diagonal nonnegativity, nor continuity of $Q$). No source prints this result; it is a project lemma.

Vacuity check: $0 \le T$ guarantees $[0, T]$ is nonempty; `IsKolmogorovSolution` uses `HasDerivWithinAt` on `Icc 0 T` so differentiability is genuine. At $T = 0$, $t = 0$ and the conclusion reduces to $m(0) = m_0$. No integral or division appears. Omitted from challenges because `MFG.FiniteState.IsKolmogorovSolution` currently resides in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.FiniteState.Kolmogorov`

**Lean:** `MFG.FiniteState.kolmogorov_sum_eq_initial`, in `MFG.FiniteState.Kolmogorov`

```lean
MFG.FiniteState.kolmogorov_sum_eq_initial.{u_1} {ι : Type u_1} [Fintype ι] {Q : ℝ → ι → ι → ℝ}
  {m₀ : ι → ℝ} {T : ℝ} {m : ℝ → ι → ℝ} (hT : 0 ≤ T)
  (hSol : MFG.FiniteState.IsKolmogorovSolution Q m₀ T m)
  (hRow : ∀ t ∈ Set.Icc 0 T, ∀ (j : ι), ∑ i, Q t j i = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
  ∑ i, m t i = ∑ i, m₀ i
```

**Proof record:** [[Kolmogorov-Mass-Conservation.proof]]

## Lean dependencies

- [[Finite-State-Kolmogorov-Solution]]
<!-- generated:end -->
