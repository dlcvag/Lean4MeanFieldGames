---
type: "theorem"
title: "Existence of a variational equilibrium on the finite-state probability simplex"
summary: "Every continuous Lasry–Lions monotone operator on the finite-state probability simplex admits a strong variational inequality equilibrium."
tags: ["mfg", "finite-state", "existence", "variational", "monotonicity"]
aliases: []
lean: ["MFG.FiniteState.exists_probSimplex_variational_equilibrium"]
challenge: "Challenges.MFG.FiniteState.Existence"
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a nonempty finite type and let $A : (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R})$. Suppose that $A$ is continuous on the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$ and [[Finite-State-Lasry-Lions-Monotone-On|Lasry–Lions monotone]] on $\Delta(\iota)$. Then there exists $m^* \in \Delta(\iota)$ such that
$$
0 \le \sum_{i \in \iota} A_i(m^*)(\nu_i - m^*_i)
$$
for all $\nu \in \Delta(\iota)$.

## Why it matters

This establishes existence of finite-state variational equilibria for monotone operators on the simplex directly via Minty's variational inequality machinery, without needing Brouwer's fixed-point theorem.

## Proof idea

Identify $\Delta(\iota)$ with the convex hull of the standard basis vectors $\{e_i : i \in \iota\}$ and represent $A$ as a monotone operator $A_{\mathrm{op}} : (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R})'$ via $A_{\mathrm{op}}(m)(w) = \sum_i A_i(m) w_i$. Apply `AnalysisBase.Monotone.exists_weak_vi_convexHull` to obtain a weak variational inequality solution $m^* \in \Delta(\iota)$. Continuity of $A$ on $\Delta(\iota)$ implies hemicontinuity of $A_{\mathrm{op}}$ on $\Delta(\iota)$, so Minty's lemma (`AnalysisBase.Monotone.strong_vi_of_weak_vi`) upgrades $m^*$ to a strong variational inequality solution.

## Fidelity

Finite-state simplex specialization of Ferreira, Gomes, and Üçer (2025/2026), Section 2.4, Theorem 2.16 and Remark 2.17, printed pp. 11–12 (arXiv draft). Here the ambient space is the finite-dimensional space $\iota \to \mathbb{R}$ and the constraint set is the compact simplex $\Delta(\iota)$, so no coercivity hypothesis is needed.

Vacuity check: `[Nonempty ι]` ensures $\Delta(\iota)$ is nonempty; satisfiable for any continuous monotone operator such as $A = 0$ or $A = \mathrm{id}$. No derivative, integral, or division appears. Omitted from challenges because `MFG.FiniteState.ProbSimplex` and `MFG.FiniteState.IsLasryLionsMonotoneOn` currently reside in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.FiniteState.Existence`

**Lean:** `MFG.FiniteState.exists_probSimplex_variational_equilibrium`, in `MFG.FiniteState.Existence`

```lean
MFG.FiniteState.exists_probSimplex_variational_equilibrium.{u_1} {ι : Type u_1} [Fintype ι]
  [Nonempty ι] {A : (ι → ℝ) → ι → ℝ} (hCont : ContinuousOn A (MFG.FiniteState.ProbSimplex ι))
  (hMono : MFG.FiniteState.IsLasryLionsMonotoneOn (MFG.FiniteState.ProbSimplex ι) A) :
  ∃ m_star ∈ MFG.FiniteState.ProbSimplex ι,
    ∀ ν ∈ MFG.FiniteState.ProbSimplex ι, 0 ≤ ∑ i, A m_star i * (ν i - m_star i)
```

**Proof record:** [[Prob-Simplex-Variational-Equilibrium-Exists.proof]]

## Lean dependencies

- [[Finite-State-Lasry-Lions-Monotone-On]]
- [[Finite-State-Probability-Simplex]]
<!-- generated:end -->
