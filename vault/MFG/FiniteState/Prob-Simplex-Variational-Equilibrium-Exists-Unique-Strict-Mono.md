---
type: "theorem"
title: "Unique variational equilibrium on the probability simplex under strict monotonicity"
summary: "Every continuous strictly Lasry–Lions monotone operator on the finite-state probability simplex has a unique strong variational inequality equilibrium."
tags: ["mfg", "finite-state", "existence", "uniqueness", "variational", "monotonicity", "project-lemma"]
aliases: []
lean: ["MFG.FiniteState.existsUnique_probSimplex_variational_equilibrium_of_strictMono"]
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\iota$ be a nonempty finite type and let $A : (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R})$. Suppose that $A$ is continuous on the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$ and [[Finite-State-Strictly-Lasry-Lions-Monotone-On|strictly Lasry–Lions monotone]] on $\Delta(\iota)$. Then there exists a unique $m^* \in \Delta(\iota)$ such that
$$
0 \le \sum_{i \in \iota} A_i(m^*)(\nu_i - m^*_i)
$$
for all $\nu \in \Delta(\iota)$.

## Why it matters

Strengthening Lasry–Lions monotonicity to strict monotonicity upgrades existence of a simplex variational equilibrium to existence and uniqueness.

## Proof idea

Strict Lasry–Lions monotonicity implies Lasry–Lions monotonicity, so [[Prob-Simplex-Variational-Equilibrium-Exists]] yields an equilibrium $m^* \in \Delta(\iota)$. If $m \in \Delta(\iota)$ is another equilibrium with $m \neq m^*$, adding the two variational inequalities tested at each other gives $0 \le -\sum_i (A_i(m) - A_i(m^*))(m_i - m^*_i)$, contradicting strict Lasry–Lions monotonicity.

## Fidelity

Project lemma: no source prints this statement. Its existence half is [[Prob-Simplex-Variational-Equilibrium-Exists]], the finite-state case of the abstract existence theorem for monotone operators of Ferreira, Gomes, and Üçer (2025/2026), Section 2.4, Theorem 2.16 with the hemicontinuity upgrade of Remark 2.17, printed pp. 11–12 (arXiv draft). That source asserts existence only, assumes plain monotonicity, and says in its introduction that uniqueness requires a separate analysis it does not pursue; with $A \equiv 0$ on the two-state simplex every point of $\Delta(\iota)$ is an equilibrium, so its theorem gives no uniqueness. The hypothesis of strict Lasry–Lions monotonicity and the uniqueness conclusion are this project's addition, proved by the standard Lasry–Lions argument of testing two equilibria against each other and adding, as in the proof idea above.

Vacuity check: `[Nonempty ι]` ensures $\Delta(\iota)$ is nonempty; satisfiable for any continuous strictly monotone operator such as $A = \mathrm{id}$. No derivative, integral, or division appears. It has no challenge.

<!-- generated:start -->
## Formal status

**Label:** None
**Evidence:** no statement. **Origin:** local. **Review:** approved.

**Lean:** `MFG.FiniteState.existsUnique_probSimplex_variational_equilibrium_of_strictMono`, in `MFG.FiniteState.Existence`

```lean
MFG.FiniteState.existsUnique_probSimplex_variational_equilibrium_of_strictMono.{u_1} {ι : Type u_1}
  [Fintype ι] [Nonempty ι] {A : (ι → ℝ) → ι → ℝ}
  (hCont : ContinuousOn A (MFG.FiniteState.ProbSimplex ι))
  (hStrictMono : MFG.FiniteState.IsStrictlyLasryLionsMonotoneOn (MFG.FiniteState.ProbSimplex ι) A) :
  ∃! m_star,
    m_star ∈ MFG.FiniteState.ProbSimplex ι ∧
      ∀ ν ∈ MFG.FiniteState.ProbSimplex ι, 0 ≤ ∑ i, A m_star i * (ν i - m_star i)
```

## Lean dependencies

- [[Finite-State-Probability-Simplex]]
- [[Finite-State-Strictly-Lasry-Lions-Monotone-On]]
<!-- generated:end -->
