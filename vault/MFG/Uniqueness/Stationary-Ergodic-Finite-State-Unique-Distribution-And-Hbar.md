---
type: "theorem"
title: "Uniqueness of distribution and effective Hamiltonian for stationary ergodic finite-state MFGs"
summary: "Under Hamiltonian convexity and strict Lasry–Lions monotonicity, any two stationary ergodic finite-state MFG solutions have the same distribution and effective Hamiltonian."
tags: ["mfg", "finite-state", "uniqueness", "stationary", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.stationary_ergodic_unique_distribution_and_hbar"]
challenge: "Challenges.MFG.Uniqueness.FiniteState"
sources: ["gomesContinuousTimeFinite2013", "GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $H : \iota \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $Q : \iota \to (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $F : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $u_1, m_1, u_2, m_2 : \iota \to \mathbb{R}$, and let $\overline{H}_1, \overline{H}_2 \in \mathbb{R}$. Suppose that:
- $(u_1, m_1, \overline{H}_1)$ and $(u_2, m_2, \overline{H}_2)$ are [[Stationary-Ergodic-Finite-State-MFG-Solution|stationary ergodic finite-state MFG solutions]] for $(H, Q, F)$;
- $\sum_{i \in \iota} Q_{ji}(p) = 0$ for every $j \in \iota$ and every $p : \iota \to \mathbb{R}$;
- for every $j \in \iota$ and all $p_1, p_2 : \iota \to \mathbb{R}$,
$$
H_j(p_2) - H_j(p_1) + \sum_{i \in \iota} Q_{ji}(p_1)(p_{2,i} - p_{1,i}) \ge 0;
$$
- $F$ is [[Finite-State-Strictly-Lasry-Lions-Monotone-On|strictly Lasry–Lions monotone]] on the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$.

Then $m_1 = m_2$ and $\overline{H}_1 = \overline{H}_2$.

## Why it matters

This establishes uniqueness of the equilibrium population distribution and the ergodic constant $\overline{H}$ in stationary ergodic finite-state mean-field games without requiring differentiability of $H$ or irreducibility of the Markov chain.

## Proof idea

In [[Stationary-Ergodic-Finite-State-Duality-Identity]], the convexity hypothesis and $m_1, m_2 \ge 0$ make both weighted Bregman divergence sums nonnegative, forcing $\sum_i (F_i(m_1) - F_i(m_2))(m_{1,i} - m_{2,i}) \le 0$. Strict Lasry–Lions monotonicity then forces $m_1 = m_2$. Substituting $m_1 = m_2$ back into the Hamilton–Jacobi equations gives $H_j(\Delta_j u_1) - H_j(\Delta_j u_2) = \overline{H}_1 - \overline{H}_2$ for all $j$; averaging against $m_2$ and $m_1$ and using the vanishing $Q$-weighted terms yields $\overline{H}_1 - \overline{H}_2 \ge 0$ and $\overline{H}_2 - \overline{H}_1 \ge 0$.

## Fidelity

The arXiv preprint arXiv:1203.3173v1 of Gomes, Mohr and Souza (2013) was used for this note, so the section, result and page numbers below are those of the preprint and may differ from the published version. The preprint has no Section 8 and does not print this statement. Its uniqueness of stationary solutions is Theorem 3(b) (Section 2.13, printed p. 15), which assumes the monotonicity Assumptions 2 and 3 and contractivity (Definition 2, printed p. 14) and concludes uniqueness of $(\bar\theta,\bar u)$ up to a constant in $\bar u$, with $\kappa$ determined. The hypotheses here (a subgradient inequality, strict Lasry–Lions monotonicity of $F$) and the conclusion (uniqueness of $m$ and of $\overline H$ only) are different, so the note is a project lemma. It is also the finite-state counterpart of Gomes, Pimentel, and Voskanyan (2016), Sections 1.1.4–1.1.5, printed pp. 12–13. The subgradient inequality expresses convexity of $H_j$ with $-Q_j(p_1) \in \partial H_j(p_1)$ without assuming differentiability. Uniqueness of $u$ (up to constants on the support of $m$) is not claimed here, as it requires additional strict convexity or irreducibility hypotheses.

Vacuity check: satisfiable on any nonempty finite type $\iota$ (e.g., $H = 0$, $Q = 0$, $F = \mathrm{id}$, $u_1 = u_2 = 0$, $m_1 = m_2 = \text{uniform}$, $\overline{H}_1 = \overline{H}_2 = -1/\lvert\iota\rvert$). No derivative, integral, or division appears. Omitted from challenges because `MFG.FiniteState.IsStationaryErgodicMFGSolution`, `MFG.FiniteState.IsStrictlyLasryLionsMonotoneOn`, and `MFG.FiniteState.ProbSimplex` currently reside in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.FiniteState`

**Lean:** `MFG.Uniqueness.stationary_ergodic_unique_distribution_and_hbar`, in `MFG.Uniqueness.FiniteState`

```lean
MFG.Uniqueness.stationary_ergodic_unique_distribution_and_hbar.{u_1} {ι : Type u_1} [Fintype ι]
  {H : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ} {F : (ι → ℝ) → ι → ℝ} {u₁ m₁ u₂ m₂ : ι → ℝ}
  {Hbar₁ Hbar₂ : ℝ} (hSol₁ : MFG.FiniteState.IsStationaryErgodicMFGSolution H Q F u₁ m₁ Hbar₁)
  (hSol₂ : MFG.FiniteState.IsStationaryErgodicMFGSolution H Q F u₂ m₂ Hbar₂)
  (hRow : ∀ (j : ι) (p : ι → ℝ), ∑ i, Q j p i = 0)
  (hConvex : ∀ (j : ι) (p₁ p₂ : ι → ℝ), H j p₂ - H j p₁ + ∑ i, Q j p₁ i * (p₂ i - p₁ i) ≥ 0)
  (hMono : MFG.FiniteState.IsStrictlyLasryLionsMonotoneOn (MFG.FiniteState.ProbSimplex ι) F) :
  m₁ = m₂ ∧ Hbar₁ = Hbar₂
```

**Proof record:** [[Stationary-Ergodic-Finite-State-Unique-Distribution-And-Hbar.proof]]

## Lean dependencies

- [[Finite-State-Probability-Simplex]]
- [[Finite-State-Strictly-Lasry-Lions-Monotone-On]]
- [[Stationary-Ergodic-Finite-State-MFG-Solution]]
<!-- generated:end -->
