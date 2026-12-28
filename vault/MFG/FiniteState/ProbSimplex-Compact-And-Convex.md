---
type: "theorem"
title: "Compactness and convexity of the finite-state probability simplex"
summary: "The finite-state probability simplex is a compact convex subset of the real-valued functions on the state space."
tags: ["mfg", "finite-state", "convexity", "project-lemma"]
aliases: []
lean: ["MFG.FiniteState.isCompact_and_convex_probSimplex"]
challenge: "Challenges.MFG.FiniteState.Kolmogorov"
sources: []
authored_by: ["antigravity"]
---

## Statement

For every finite type $\iota$, the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota) \subseteq (\iota \to \mathbb{R})$ is compact and convex.

## Why it matters

Compactness and convexity of $\Delta(\iota)$ underpin existence of potential minimizers, Minty variational equilibria, and Banach fixed points on the simplex.

## Proof idea

Every $m \in \Delta(\iota)$ satisfies $0 \le m_i \le 1$ for all $i \in \iota$, so $\Delta(\iota)$ is a subset of the compact product $[0, 1]^\iota$. Writing $\Delta(\iota)$ as the intersection of the closed half-spaces $\{m \mid 0 \le m_i\}$ and the closed hyperplane $\{m \mid \sum_i m_i = 1\}$ gives compactness. Convexity follows directly from linearity of the coordinate evaluations and the sum.

## Fidelity

It is an elementary fact (the probability simplex is closed, bounded and convex). The setting is that of Gomes, Mohr and Souza (2013), arXiv:1203.3173v1, Section 2 (context only). The preprint defines the simplex $S^d$ in Section 2 (printed p. 3) and uses its compactness and convexity without proof (for instance in the Brouwer fixed-point arguments of Sections 2.7 and 2.12). The 2010 paper of Gomes, Mohr and Souza is not in the project's literature and nothing in it has been checked. No source prints this result; it is a project lemma.

Vacuity check: holds for every `[Fintype ι]`, including empty $\iota$ (where $\Delta(\iota) = \emptyset$ is compact and convex). No derivative, integral, or division appears. Omitted from challenges because `MFG.FiniteState.ProbSimplex` currently resides in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.FiniteState.Kolmogorov`

**Lean:** `MFG.FiniteState.isCompact_and_convex_probSimplex`, in `MFG.FiniteState.Kolmogorov`

```lean
MFG.FiniteState.isCompact_and_convex_probSimplex.{u_1} (ι : Type u_1) [Fintype ι] :
  IsCompact (MFG.FiniteState.ProbSimplex ι) ∧ Convex ℝ (MFG.FiniteState.ProbSimplex ι)
```

**Proof record:** [[ProbSimplex-Compact-And-Convex.proof]]

## Lean dependencies

- [[Finite-State-Probability-Simplex]]
<!-- generated:end -->
