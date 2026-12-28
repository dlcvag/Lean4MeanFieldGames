---
type: "theorem"
title: "Positivity preservation for the finite-state Kolmogorov equation"
summary: "Solutions of the forward Kolmogorov ODE driven by Markov rate matrices remain componentwise nonnegative if initially nonnegative."
tags: ["mfg", "finite-state", "kolmogorov", "project-lemma"]
aliases: []
lean: ["MFG.FiniteState.kolmogorov_nonneg"]
challenge: "Challenges.MFG.FiniteState.Kolmogorov"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $Q : \mathbb{R} \to \iota \to \iota \to \mathbb{R}$, let $m_0 : \iota \to \mathbb{R}$, let $T \in \mathbb{R}$ with $0 \le T$, and let $m : \mathbb{R} \to \iota \to \mathbb{R}$ be a [[Finite-State-Kolmogorov-Solution|finite-state Kolmogorov solution]] on $[0, T]$ with rate family $Q$ and initial data $m_0$. Suppose that $m_{0,i} \ge 0$ for every $i \in \iota$, and that $Q(t)$ is a [[Markov-Transition-Rate-Matrix|Markov transition rate matrix]] for every $t \in [0, T]$. Then $m_i(t) \ge 0$ for every $t \in [0, T]$ and every $i \in \iota$.

## Why it matters

Positivity preservation removes any need to assume componentwise nonnegativity a priori along Kolmogorov trajectories: it yields simplex invariance together with mass conservation, and allows continuous-time verification to assume nonnegativity only on the initial data $m_0$.

## Proof idea

Consider the negative-mass functional $g(s) = \sum_{i \in \iota} \min(m_i(s), 0) \le 0$. If $g(t) < 0$ for some $t \in (0, T]$, introduce a small linear barrier $\delta = -g(t) / (2t) > 0$ and let $t_0$ be the last time in $[0, t]$ where $g(s) \ge -\delta s$. Then $t_0 < t$, and computing the right derivative of $s \mapsto \min(m_i(s), 0)$ at $t_0$ shows that the right derivative of $g$ at $t_0$ equals $\sum_{j \in \iota} m_j(t_0) \sum_{i \in J} Q_{ji}(t_0)$ for the active negative set $J$, which is nonnegative by off-diagonal nonnegativity and zero row sums of $Q(t_0)$. Thus $s \mapsto g(s) + \delta s$ has strictly positive right derivative at $t_0$, contradicting the maximality of $t_0$.

## Fidelity

The setting is that of Gomes, Mohr and Souza (2013), arXiv:1203.3173v1, Section 2 (context only). The preprint introduces the Kolmogorov equation (1) in Section 2.1 (printed p. 4) and says there that the distribution stays in the simplex, without proof; it proves no positivity statement. Gomes, Pimentel and Voskanyan (2016), Section 4.1, Proposition 4.3, is the continuous-state analogue (context only). No continuity or Lipschitz regularity of $t \mapsto Q(t)$ is required beyond the pointwise ODE in `IsKolmogorovSolution`. No source prints this result; it is a project lemma.

Vacuity check: `IsKolmogorovSolution` uses `HasDerivWithinAt` on `Icc 0 T`; the hypothesis `_hT : 0 ≤ T` is redundant with `ht : t ∈ Icc 0 T` (which implies `0 ≤ T`) and harmless. No integral appears; division by $2t$ in the proof occurs only when $t > 0$. Omitted from challenges because `MFG.FiniteState.IsKolmogorovSolution` and `MFG.FiniteState.IsMarkovRateMatrix` currently reside in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.FiniteState.Kolmogorov`

**Lean:** `MFG.FiniteState.kolmogorov_nonneg`, in `MFG.FiniteState.Kolmogorov`

```lean
MFG.FiniteState.kolmogorov_nonneg.{u_1} {ι : Type u_1} [Fintype ι] {Q : ℝ → ι → ι → ℝ} {m₀ : ι → ℝ}
  {T : ℝ} {m : ℝ → ι → ℝ} (_hT : 0 ≤ T) (hm₀ : ∀ (i : ι), 0 ≤ m₀ i)
  (hSol : MFG.FiniteState.IsKolmogorovSolution Q m₀ T m)
  (hQ : ∀ t ∈ Set.Icc 0 T, MFG.FiniteState.IsMarkovRateMatrix (Q t)) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
  (i : ι) : 0 ≤ m t i
```

**Proof record:** [[Kolmogorov-Positivity-Preservation.proof]]

## Lean dependencies

- [[Finite-State-Kolmogorov-Solution]]
- [[Markov-Transition-Rate-Matrix]]
<!-- generated:end -->
