---
type: "theorem"
title: "Increasing cutoff exhaustion of an open set"
summary: "An open set of Euclidean space has an increasing sequence of smooth compactly supported cutoffs with values in the unit interval that is eventually one near each compact subset."
tags: ["analysis", "bounded-variation", "project-lemma"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.exists_cutoff_exhaustion"]
challenge: "Challenges.AnalysisBase.BoundedVariation.CutoffExhaustion"
task: ""
sources: ["evansgariepy2015"]
authored_by: ["claude"]
---

## Statement

Let $\Omega\subseteq\mathbb R^d$ be open, where $\mathbb R^d$ is the Euclidean space of [[Bounded-Variation]]. There are $C^\infty$ functions $\chi_n:\mathbb R^d\to\mathbb R$, $n\in\mathbb N$, each with compact support contained in $\Omega$, such that $\chi_0=0$, $0\le\chi_n\le\chi_{n+1}\le1$ for all $n$, and for every compact $K\subseteq\Omega$ there are $N\in\mathbb N$ and an open set $W\supseteq K$ with $\chi_n=1$ on $W$ for every $n\ge N$.

## Why it matters

The differences $\chi_{n+1}-\chi_n$ are a locally finite smooth partition of unity of $\Omega$ with compact supports. It is how a function on $\Omega$ is cut into pieces that can be mollified or estimated one at a time, as in the approximation of functions of bounded variation by smooth functions.

## Proof idea

The partial sums $\chi_n=\sum_{i<n}\zeta_i$ of the partition of unity $\zeta_i$ of $\Omega$ constructed from an exhaustion by compact sets have all the properties: each partial sum is smooth with compact support in $\Omega$, increases with $n$, is at most $1$, and is locally eventually $1$ because near each point only finitely many $\zeta_i$ are nonzero and they sum to $1$. A compact set is covered by finitely many such neighbourhoods; the largest of their thresholds works.

## Fidelity

Standard: the smooth partition of unity subordinate to an exhaustion by compact sets, as used in the proof of local approximation by smooth functions in Evans–Gariepy, revised edition, Chapter 5. The Lean statement is a cut-down form that keeps only the cutoffs and not the partition weights; the weights are recovered as differences. The neighbourhood $W$ is allowed to depend on $K$, and so is $N$. No claim is made on the cutoffs' derivatives.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.CutoffExhaustion`

**Lean:** `AnalysisBase.BoundedVariation.exists_cutoff_exhaustion`, in `AnalysisBase.BoundedVariation.CutoffExhaustion`

```lean
AnalysisBase.BoundedVariation.exists_cutoff_exhaustion {d : ℕ}
  {Ω : Set (AnalysisBase.BoundedVariation.E d)} (hΩ : IsOpen Ω) :
  ∃ χ,
    (∀ (n : ℕ), ContDiff ℝ (↑⊤) (χ n) ∧ HasCompactSupport (χ n) ∧ tsupport (χ n) ⊆ Ω) ∧
      (∀ (x : AnalysisBase.BoundedVariation.E d), χ 0 x = 0) ∧
        (∀ (n : ℕ) (x : AnalysisBase.BoundedVariation.E d), 0 ≤ χ n x) ∧
          (∀ (n : ℕ) (x : AnalysisBase.BoundedVariation.E d), χ n x ≤ 1) ∧
            (∀ (n : ℕ) (x : AnalysisBase.BoundedVariation.E d), χ n x ≤ χ (n + 1) x) ∧
              ∀ (K : Set (AnalysisBase.BoundedVariation.E d)),
                IsCompact K → K ⊆ Ω → ∃ N W, IsOpen W ∧ K ⊆ W ∧ ∀ n ≥ N, ∀ x ∈ W, χ n x = 1
```

**Proof record:** [[Cutoff-Exhaustion.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->
