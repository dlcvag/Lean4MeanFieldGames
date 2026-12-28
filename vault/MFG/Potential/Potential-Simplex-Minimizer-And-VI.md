---
type: "theorem"
title: "Potential minimizer and simplex variational inequality"
summary: "A continuous potential on the finite-state probability simplex with directional derivative along chords attains its minimum at a point satisfying the first-order simplex variational inequality."
tags: ["mfg", "finite-state", "potential", "variational", "project-lemma"]
aliases: []
lean: ["MFG.Potential.exists_potential_minimizer_and_vi"]
challenge: "Challenges.MFG.Potential.FiniteState"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a nonempty finite type, let $\Phi : (\iota \to \mathbb{R}) \to \mathbb{R}$, and let $F : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$. Suppose that:
- $\Phi$ is continuous on the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$;
- for all $m, \nu \in \Delta(\iota)$, the function $s \mapsto \Phi(m + s(\nu - m))$ is differentiable within $[0, 1]$ at $0$ with derivative $\sum_{i \in \iota} F_i(m)(\nu_i - m_i)$.

Then there exists $m^* \in \Delta(\iota)$ such that $\Phi(m^*) \le \Phi(\nu)$ for all $\nu \in \Delta(\iota)$ and
$$
0 \le \sum_{i \in \iota} F_i(m^*)(\nu_i - m^*_i)
$$
for all $\nu \in \Delta(\iota)$.

## Why it matters

In potential finite-state mean-field games, equilibria arise as minimizers of an energy functional $\Phi$ over $\Delta(\iota)$. This theorem produces a global minimizer together with the first-order variational inequality, which [[Potential-Simplex-VI-Iff-KKT-On-Support]] translates into the support Karush–Kuhn–Tucker optimality conditions.

## Proof idea

Since $\iota$ is nonempty, $\Delta(\iota)$ is nonempty; by [[ProbSimplex-Compact-And-Convex]], $\Delta(\iota)$ is compact and convex. Compactness and continuity of $\Phi$ yield a minimizer $m^* \in \Delta(\iota)$. For any $\nu \in \Delta(\iota)$ and $s \in (0, 1)$, convexity keeps $m^* + s(\nu - m^*) \in \Delta(\iota)$, so the difference quotient $(\Phi(m^* + s(\nu - m^*)) - \Phi(m^*)) / s$ is nonnegative; letting $s \to 0^+$ gives $0 \le \sum_i F_i(m^*)(\nu_i - m^*_i)$.

## Fidelity

No source prints this result; it is a project lemma. The setting is that of Gomes (2011, Allerton, the author's manuscript in `literature/papers/Gomes2011/`) and Gomes, Mohr and Souza (2013), kept as context only: checked on 5 December 2026, the Allerton paper treats two-state mean field games through critical points of a convex functional of $u$ (its Section III), and states no minimizer of a potential over the simplex and no variational inequality. The arXiv preprint arXiv:1203.3173v1 of Gomes, Mohr and Souza (2013) was consulted: its potential games are in Section 5 (printed pp. 27–30), which has no minimizer or simplex variational inequality statement as such, so the earlier Section 7 citation was wrong; the preprint's numbering may differ from the published version. Rather than assuming unconstrained differentiability on $\mathbb{R}^\iota$ or an interior minimizer, the theorem uses directional derivatives along simplex chords and states the boundary-valid variational inequality.

Vacuity check: `[Nonempty ι]` ensures $\Delta(\iota)$ is nonempty; `HasDerivWithinAt` on `Icc 0 1` at `0` avoids `deriv = 0` vacuity. Satisfiable for any smooth potential such as $\Phi(m) = \frac{1}{2} \sum_i m_i^2$ with $F_i(m) = m_i$. Omitted from challenges because `MFG.FiniteState.ProbSimplex` currently resides in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Potential.FiniteState`

**Lean:** `MFG.Potential.exists_potential_minimizer_and_vi`, in `MFG.Potential.FiniteState`

```lean
MFG.Potential.exists_potential_minimizer_and_vi.{u_1} {ι : Type u_1} [Fintype ι] [Nonempty ι]
  {Φ : (ι → ℝ) → ℝ} {F : (ι → ℝ) → ι → ℝ} (hCont : ContinuousOn Φ (MFG.FiniteState.ProbSimplex ι))
  (hDiff :
    ∀ m ∈ MFG.FiniteState.ProbSimplex ι,
      ∀ ν ∈ MFG.FiniteState.ProbSimplex ι,
        HasDerivWithinAt (fun s => Φ (m + s • (ν - m))) (∑ i, F m i * (ν i - m i)) (Set.Icc 0 1)
          0) :
  ∃ m_star ∈ MFG.FiniteState.ProbSimplex ι,
    IsMinOn Φ (MFG.FiniteState.ProbSimplex ι) m_star ∧
      ∀ ν ∈ MFG.FiniteState.ProbSimplex ι, 0 ≤ ∑ i, F m_star i * (ν i - m_star i)
```

**Proof record:** [[Potential-Simplex-Minimizer-And-VI.proof]]

## Lean dependencies

- [[Finite-State-Probability-Simplex]]
<!-- generated:end -->
