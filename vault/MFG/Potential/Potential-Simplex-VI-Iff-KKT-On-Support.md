---
type: "theorem"
title: "Equivalence of simplex variational inequality and KKT support conditions"
summary: "The first-order variational inequality on the finite-state probability simplex is equivalent to equality of the gradient on the support and a lower bound off the support."
tags: ["mfg", "finite-state", "potential", "variational", "project-lemma"]
aliases: []
lean: ["MFG.Potential.potential_vi_iff_kkt_on_support"]
challenge: "Challenges.MFG.Potential.FiniteState"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $F : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, and let $m^*$ belong to the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$. Then
$$
\forall \nu \in \Delta(\iota), \quad 0 \le \sum_{i \in \iota} F_i(m^*)(\nu_i - m^*_i)
$$
if and only if both of the following hold, where $\lambda = \sum_{j \in \iota} m^*_j F_j(m^*)$:
- for every $i \in \iota$ with $m^*_i > 0$, $F_i(m^*) = \lambda$;
- for every $i \in \iota$ with $m^*_i = 0$, $\lambda \le F_i(m^*)$.

## Why it matters

This identifies the Lagrange multiplier $\lambda = \sum_j m^*_j F_j(m^*)$ for the unit-mass constraint on $\Delta(\iota)$ and converts the simplex variational inequality into the explicit complementarity conditions used in potential and Wardrop-type finite-state equilibria.

## Proof idea

Rewrite $\sum_i F_i(m^*)(\nu_i - m^*_i) = \sum_i \nu_i F_i(m^*) - \lambda$. Testing the variational inequality against each extreme point $\nu = e_i \in \Delta(\iota)$ gives $\lambda \le F_i(m^*)$ for all $i \in \iota$. Then $\sum_k m^*_k (F_k(m^*) - \lambda) = 0$ is a sum of nonnegative terms, forcing $F_i(m^*) = \lambda$ whenever $m^*_i > 0$. Conversely, if $F_i(m^*) \ge \lambda$ for all $i \in \iota$, multiplying by $\nu_i \ge 0$ and summing over $i$ gives $\sum_i \nu_i F_i(m^*) \ge \lambda \sum_i \nu_i = \lambda$.

## Fidelity

No source prints this result; it is a project lemma. The papers of the setting are kept as context only. Checked on 5 December 2026: Gomes (2011, Allerton, the author's manuscript in `literature/papers/Gomes2011/`) states no variational inequality on the simplex, and Gomes, Mohr and Souza (2010), pp. 315–316 of the published paper, treat the second derivatives and concavity of their operator $\mathcal G$ (Propositions 2–4), not this equivalence; the earlier citations of those pages were wrong. The arXiv preprint arXiv:1203.3173v1 of Gomes, Mohr and Souza (2013) was consulted: its potential games are in Section 5 (printed pp. 27–30), which does not state this equivalence, so the earlier Section 7 citation was wrong; the preprint's numbering may differ from the published version.

Vacuity check: pure finite-sum equivalence with no derivatives, integrals, or divisions; satisfiable on any nonempty finite type $\iota$ (when $\iota$ is empty, $m^* \in \Delta(\iota)$ is false). Omitted from challenges because `MFG.FiniteState.ProbSimplex` currently resides in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Potential.FiniteState`

**Lean:** `MFG.Potential.potential_vi_iff_kkt_on_support`, in `MFG.Potential.FiniteState`

```lean
MFG.Potential.potential_vi_iff_kkt_on_support.{u_1} {ι : Type u_1} [Fintype ι] {F : (ι → ℝ) → ι → ℝ}
  {m_star : ι → ℝ} (hm : m_star ∈ MFG.FiniteState.ProbSimplex ι) :
  (∀ ν ∈ MFG.FiniteState.ProbSimplex ι, 0 ≤ ∑ i, F m_star i * (ν i - m_star i)) ↔
    (∀ (i : ι), 0 < m_star i → F m_star i = ∑ j, m_star j * F m_star j) ∧
      ∀ (i : ι), m_star i = 0 → ∑ j, m_star j * F m_star j ≤ F m_star i
```

**Proof record:** [[Potential-Simplex-VI-Iff-KKT-On-Support.proof]]

## Lean dependencies

- [[Finite-State-Probability-Simplex]]
<!-- generated:end -->
