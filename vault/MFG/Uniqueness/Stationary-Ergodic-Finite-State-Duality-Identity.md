---
type: "theorem"
title: "Stationary ergodic finite-state Lasry–Lions duality identity"
summary: "Cross-testing two stationary ergodic finite-state MFG solutions expresses the coupling monotonicity pairing plus weighted Hamiltonian Bregman divergences as zero."
tags: ["mfg", "finite-state", "uniqueness", "stationary", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.stationary_ergodic_duality_identity"]
challenge: "Challenges.MFG.Uniqueness.FiniteState"
sources: ["gomesContinuousTimeFinite2013", "GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $H : \iota \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $Q : \iota \to (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $F : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $u_1, m_1, u_2, m_2 : \iota \to \mathbb{R}$, and let $\overline{H}_1, \overline{H}_2 \in \mathbb{R}$. Suppose that $(u_1, m_1, \overline{H}_1)$ and $(u_2, m_2, \overline{H}_2)$ are both [[Stationary-Ergodic-Finite-State-MFG-Solution|stationary ergodic finite-state MFG solutions]] for $(H, Q, F)$, and that $\sum_{i \in \iota} Q_{ji}(p) = 0$ for every $j \in \iota$ and every $p : \iota \to \mathbb{R}$. Then
$$
\begin{aligned}
&\sum_{i \in \iota} (F_i(m_1) - F_i(m_2))(m_{1,i} - m_{2,i}) \\
&\quad + \sum_{j \in \iota} m_{1,j} \left(H_j(\Delta_j u_2) - H_j(\Delta_j u_1) + \sum_{i \in \iota} Q_{ji}(\Delta_j u_1)((\Delta_j u_2)_i - (\Delta_j u_1)_i)\right) \\
&\quad + \sum_{j \in \iota} m_{2,j} \left(H_j(\Delta_j u_1) - H_j(\Delta_j u_2) + \sum_{i \in \iota} Q_{ji}(\Delta_j u_2)((\Delta_j u_1)_i - (\Delta_j u_2)_i)\right) = 0,
\end{aligned}
$$
where $\Delta_j u$ is the [[Finite-State-Difference-Vector|finite-state difference vector]].

## Why it matters

This algebraic identity is the finite-state Lasry–Lions cross-testing calculation: every term on the left-hand side becomes nonnegative under Hamiltonian convexity and Lasry–Lions monotonicity, immediately forcing uniqueness of $m$ and $\overline{H}$ in [[Stationary-Ergodic-Finite-State-Unique-Distribution-And-Hbar]].

## Proof idea

Test the stationary Kolmogorov equation for $m_1$ against $u_2 - u_1$ and the equation for $m_2$ against $u_1 - u_2$ using the zero-row-sum weak generator identity to show that both $Q$-weighted difference sums vanish. Subtract the two Hamilton–Jacobi equations, multiply by $m_1 - m_2$, sum over $\iota$, and use $\sum_j m_{1,j} = \sum_j m_{2,j} = 1$ to cancel the $(\overline{H}_1 - \overline{H}_2)$ term.

## Fidelity

The arXiv preprint arXiv:1203.3173v1 of Gomes, Mohr and Souza (2013) was used for this note, so the section, result and page numbers below are those of the preprint and may differ from the published version. The preprint has no Section 8 and does not print this identity. The nearest printed computation is the time-dependent cross-testing identity in the proof of Lemma 1 (Section 2.9, printed pp. 10–11), which differentiates $(\theta-\tilde\theta)\cdot(u-\tilde u)$ for two solutions of (12). The stationary ergodic identity here is a project lemma. It is also the finite-state counterpart of Gomes, Pimentel, and Voskanyan (2016), Section 1.1.5, eqs. (1.23)–(1.24), printed p. 13. Only zero row sums of $Q$ are required here (no off-diagonal nonnegativity or convexity).

Vacuity check: pure finite-sum identity with no derivatives, integrals, or divisions; satisfiable on any nonempty finite type $\iota$ (e.g., $H = 0$, $Q = 0$, $F = 0$, $\overline{H}_1 = \overline{H}_2 = 0$). Omitted from challenges because `MFG.FiniteState.IsStationaryErgodicMFGSolution` and `MFG.FiniteState.stateDiff` currently reside in `lean/MFG/FiniteState/Basic.lean` outside `Spec/` and `Interface/`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.FiniteState`

**Lean:** `MFG.Uniqueness.stationary_ergodic_duality_identity`, in `MFG.Uniqueness.FiniteState`

```lean
MFG.Uniqueness.stationary_ergodic_duality_identity.{u_1} {ι : Type u_1} [Fintype ι]
  {H : ι → (ι → ℝ) → ℝ} {Q : ι → (ι → ℝ) → ι → ℝ} {F : (ι → ℝ) → ι → ℝ} {u₁ m₁ u₂ m₂ : ι → ℝ}
  {Hbar₁ Hbar₂ : ℝ} (hSol₁ : MFG.FiniteState.IsStationaryErgodicMFGSolution H Q F u₁ m₁ Hbar₁)
  (hSol₂ : MFG.FiniteState.IsStationaryErgodicMFGSolution H Q F u₂ m₂ Hbar₂)
  (hRow : ∀ (j : ι) (p : ι → ℝ), ∑ i, Q j p i = 0) :
  ∑ i, (F m₁ i - F m₂ i) * (m₁ i - m₂ i) +
        ∑ j,
          m₁ j *
            (H j (MFG.FiniteState.stateDiff u₂ j) - H j (MFG.FiniteState.stateDiff u₁ j) +
              ∑ i,
                Q j (MFG.FiniteState.stateDiff u₁ j) i *
                  (MFG.FiniteState.stateDiff u₂ j i - MFG.FiniteState.stateDiff u₁ j i)) +
      ∑ j,
        m₂ j *
          (H j (MFG.FiniteState.stateDiff u₁ j) - H j (MFG.FiniteState.stateDiff u₂ j) +
            ∑ i,
              Q j (MFG.FiniteState.stateDiff u₂ j) i *
                (MFG.FiniteState.stateDiff u₁ j i - MFG.FiniteState.stateDiff u₂ j i)) =
    0
```

**Proof record:** [[Stationary-Ergodic-Finite-State-Duality-Identity.proof]]

## Lean dependencies

- [[Finite-State-Difference-Vector]]
- [[Stationary-Ergodic-Finite-State-MFG-Solution]]
<!-- generated:end -->
