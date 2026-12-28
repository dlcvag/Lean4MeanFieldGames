---
type: "theorem"
title: "Unique fixed point of a contraction on the finite-state probability simplex"
summary: "A self-map of the finite-state probability simplex that is strictly contractive in the supremum metric has a unique fixed point in the simplex."
tags: ["mfg", "finite-state", "existence", "uniqueness", "fixed-point", "project-lemma"]
aliases: []
lean: ["MFG.FiniteState.existsUnique_probSimplex_fixedPoint_of_contractingWith"]
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\iota$ be a nonempty finite type, let $\Phi : (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R})$, and let $K \in \mathbb{R}$ with $0 \le K < 1$. Equip $\iota \to \mathbb{R}$ with its supremum metric $d(m_1, m_2) = \max_{i \in \iota} \lvert m_{1,i} - m_{2,i} \rvert$. Suppose that $\Phi$ maps the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$ into $\Delta(\iota)$ and that
$$
d(\Phi(m_1), \Phi(m_2)) \le K \, d(m_1, m_2)
$$
for all $m_1, m_2 \in \Delta(\iota)$. Then there exists a unique $m^* \in \Delta(\iota)$ such that $\Phi(m^*) = m^*$.

## Why it matters

Whenever a best-response or forward–backward fixed-point map on $\Delta(\iota)$ has been shown to be a contraction, as in short-time or small-coupling regimes, this gives existence and uniqueness of the corresponding finite-state equilibrium without monotonicity. The note does not show that any particular such map is a contraction.

## Proof idea

Since $\iota$ is nonempty, $\Delta(\iota)$ is nonempty; by [[ProbSimplex-Compact-And-Convex]], $\Delta(\iota)$ is compact, hence complete as a metric subspace of $\iota \to \mathbb{R}$. Restricting $\Phi$ to $\Delta(\iota)$ yields a `ContractingWith K` self-map of a nonempty complete metric space, so Banach's contraction mapping theorem (`ContractingWith.fixedPoint` and `ContractingWith.fixedPoint_unique`) gives a unique fixed point $m^* \in \Delta(\iota)$.

## Fidelity

Project lemma: no source prints this statement. It is Banach's fixed-point theorem applied to a self-map of the finite-state probability simplex that is assumed to be a strict contraction in the supremum metric, and it cites no source. The statement does not show that any equilibrium map of a finite-state MFG is a contraction. In Lean, `K : NNReal` enforces $0 \le K$ and `dist` on `ι → ℝ` is Mathlib's supremum metric `Pi.pseudoMetricSpace`.

Vacuity check: `[Nonempty ι]` ensures $\Delta(\iota)$ is nonempty; satisfiable for any constant map into $\Delta(\iota)$ with $K = 0$. No derivative, integral, or division appears. It has no challenge.

<!-- generated:start -->
## Formal status

**Label:** None
**Evidence:** no statement. **Origin:** local. **Review:** approved.

**Lean:** `MFG.FiniteState.existsUnique_probSimplex_fixedPoint_of_contractingWith`, in `MFG.FiniteState.Existence`

```lean
MFG.FiniteState.existsUnique_probSimplex_fixedPoint_of_contractingWith.{u_1} {ι : Type u_1}
  [Fintype ι] [Nonempty ι] {Φ : (ι → ℝ) → ι → ℝ} {K : NNReal}
  (hMap : Set.MapsTo Φ (MFG.FiniteState.ProbSimplex ι) (MFG.FiniteState.ProbSimplex ι)) (hK : K < 1)
  (hLip :
    ∀ m₁ ∈ MFG.FiniteState.ProbSimplex ι,
      ∀ m₂ ∈ MFG.FiniteState.ProbSimplex ι, dist (Φ m₁) (Φ m₂) ≤ ↑K * dist m₁ m₂) :
  ∃! m_star, m_star ∈ MFG.FiniteState.ProbSimplex ι ∧ Φ m_star = m_star
```

## Lean dependencies

- [[Finite-State-Probability-Simplex]]
<!-- generated:end -->
