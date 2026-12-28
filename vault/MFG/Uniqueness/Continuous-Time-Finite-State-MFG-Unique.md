---
type: "theorem"
title: "Lasry–Lions uniqueness for continuous-time finite-state MFGs"
summary: "Under Markov transition rate matrices, convex Hamiltonians, strictly Lasry–Lions monotone running coupling, and monotone terminal cost, continuous-time finite-state MFG solutions are unique."
tags: ["mfg", "finite-state", "uniqueness"]
aliases: []
lean: ["MFG.Uniqueness.continuous_time_mfg_unique_of_lasryLions"]
challenge: "Challenges.MFG.Uniqueness.FiniteState"
sources: ["gomesContinuousTimeFinite2013", "GPV"]
authored_by: ["antigravity"]
---

## Statement

Let $\iota$ be a finite type, let $H_0 : \mathbb{R} \to \iota \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $Q : \mathbb{R} \to \iota \to (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $F : \mathbb{R} \to (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $m_0 : \iota \to \mathbb{R}$, let $u_T : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $T \in \mathbb{R}$ with $0 \le T$, and let $u_1, m_1, u_2, m_2 : \mathbb{R} \to \iota \to \mathbb{R}$. Suppose that:
- $(u_1, m_1)$ and $(u_2, m_2)$ are [[Continuous-Time-Finite-State-MFG-Solution|continuous-time finite-state MFG solutions]] on $[0, T]$ for the separated Hamiltonian $(t, i, p, m) \mapsto H_0(t, i, p) - F_i(t, m)$, rate family $(t, i, p, m) \mapsto Q_i(t, p)$, initial data $m_0$, and terminal cost $u_T$;
- for every $t \in [0, T]$, both $m_1(t)$ and $m_2(t)$ belong to the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$;
- for every $t \in [0, T]$ and every $p : \iota \to \mathbb{R}$, the matrix $(j, i) \mapsto Q_{ji}(t, p)$ is a [[Markov-Transition-Rate-Matrix|Markov transition rate matrix]];
- for every $t \in [0, T]$, every $j \in \iota$, and all $p_1, p_2 : \iota \to \mathbb{R}$,
$$
0 \le H_0(t, j, p_2) - H_0(t, j, p_1) + \sum_{i \in \iota} Q_{ji}(t, p_1)(p_{2,i} - p_{1,i});
$$
- for every $t \in [0, T]$, $F(t)$ is [[Finite-State-Strictly-Lasry-Lions-Monotone-On|strictly Lasry–Lions monotone]] on $\Delta(\iota)$;
- $u_T$ is [[Finite-State-Lasry-Lions-Monotone-On|Lasry–Lions monotone]] on $\Delta(\iota)$.

Then $m_1(t) = m_2(t)$ and $u_1(t) = u_2(t)$ for every $t \in [0, T]$.

The fourth hypothesis is stronger than convexity of $H_0(t,j,\cdot)$ as the finite-state Hamiltonian is usually written, and is explained in Fidelity.

## Why it matters

This is the continuous-time Lasry–Lions uniqueness theorem for finite-state mean-field games, establishing uniqueness of both the population trajectory and the value function on $[0, T]$ without assuming strict convexity of the Hamiltonian or regularity of $Q$ in time.

## Proof idea

For $T > 0$, differentiate $g(t) = \sum_i (u_{1,i}(t) - u_{2,i}(t))(m_{1,i}(t) - m_{2,i}(t))$ within $[0, T]$. Using the ODEs and the zero-row-sum weak generator identity gives $g'(t) = -(CF(t) + B_1(t) + B_2(t)) \le 0$, where $CF(t) \ge 0$ is the coupling monotonicity pairing and $B_1(t), B_2(t) \ge 0$ are the weighted Hamiltonian Bregman divergences. Since $g$ is nonincreasing on $[0, T]$ with $g(0) = 0$ and $g(T) \ge 0$ (by monotonicity of $u_T$), $g \equiv 0$ on $[0, T]$, so $g'(t) = 0$, forcing $CF(t) \le 0$ and hence $m_1(t) = m_2(t)$ by strict monotonicity of $F(t)$. With $m_1 = m_2$, both $u_1$ and $u_2$ solve the same backward Hamilton–Jacobi ODE with equal terminal data $u_1(T) = u_2(T)$; a barrier maximum-principle argument using off-diagonal nonnegativity of $Q$ and convexity of $H_0$ yields $u_1 \le u_2$ and by symmetry $u_1 = u_2$ on $[0, T]$.

## Fidelity

The arXiv preprint arXiv:1203.3173v1 of Gomes, Mohr and Souza (2013) was used for this note, so the section, result and page numbers below are those of the preprint and may differ from the published version. The preprint's uniqueness result is Theorem 2 (Section 2.10, printed p. 12): under the monotonicity Assumptions 1, 2 and 3 (Section 2.8, printed pp. 9–10), the initial-terminal problem (12)–(13) has a unique solution $(\theta,u)$, proved by the Lasry–Lions method. Its hypotheses differ from this note's: Assumption 2 asks for uniform concavity of $h$ in the non-degenerate directions, which gives strict control of $\Delta_iu$ and hence uniqueness of $u$ by a standard ODE argument, and Assumption 3 is a joint monotonicity of $h$ in $\theta$. This note instead assumes a subgradient inequality for $H_0$ with Markov rate matrices, strict Lasry–Lions monotonicity of the coupling and a maximum-principle argument for $u$. It is therefore a restricted/variant form of the same Lasry–Lions uniqueness theme and not Theorem 2 itself. It is the finite-state counterpart of Gomes, Pimentel, and Voskanyan (2016), Section 1.1.5, Theorem 1.3, printed p. 13. As recorded in Finding F1 of `docs/proposals/FINITE-STATE-MFG.md`, assuming `IsMarkovRateMatrix` (rather than only zero row sums) is essential for $u_1 = u_2$ at unpopulated states, and eliminates redundant strict-convexity, continuity, and integrability hypotheses. Note that $m_1(t), m_2(t) \in \Delta(\iota)$ are assumed explicitly (though they also follow from $m_0 \in \Delta(\iota)$ via `kolmogorov_mem_probSimplex`).

Vacuity check: `0 ≤ T` ensures $[0, T]$ is nonempty; `IsFiniteStateMFGSolution` uses `HasDerivWithinAt` on `Icc 0 T`; at $T = 0$ the conclusion reduces to $m_1(0) = m_2(0) = m_0$ and $u_1(0) = u_2(0) = u_T(m_0)$. Satisfiable on any nonempty finite type $\iota$ (e.g., $H_0 = 0$, $Q = 0$, $F(t, m) = m$, $u_T = 0$). The challenge `Challenges.MFG.Uniqueness.FiniteState` states this theorem. The definitions `MFG.FiniteState.IsFiniteStateMFGSolution`, `ProbSimplex`, `IsMarkovRateMatrix`, `IsStrictlyLasryLionsMonotoneOn` and `IsLasryLionsMonotoneOn` now reside in `lean/MFG/Spec/FiniteState/Basic.lean`, moved as logged in `docs/SPEC_CHANGES.md`.

**What the convexity hypothesis `hConvex` asks.** The hypothesis is not just convexity of the usual finite-state Hamiltonian. It says that for every state $j$, every time and all vectors $p_1,p_2$ on the whole space $\mathbb{R}^\iota$, the whole negative row $-Q_{j\cdot}(t,p_1)$, diagonal entry $Q_{jj}$ included, is a supporting slope of $H_0(t,j,\cdot)$ at $p_1$. In the usual control formulation $H_j$ depends only on the differences $p_i-p_j$ to the other states and the rates $Q_{ji}$ are optimal off-diagonal controls with $Q_{jj}=-\sum_{i\ne j}Q_{ji}$. For a Hamiltonian that does not depend on $p_j$, the inequality varied in $p_{2,j}$ in both directions forces $Q_{jj}=0$, and the Markov condition then forces the whole row to vanish. Example: two states, $H_i(p)=\tfrac12\max(-p_j,0)^2$ with $Q_{ij}=\max(-p_j,0)$ and $Q_{ii}=-Q_{ij}$ is convex with a Markov generator, but at $p_1=(0,-1)$ and $p_2=p_1+e_i$ the hypothesis reads $0\le-1$, so this model is not covered as written. The theorem applies when $H_0$ is extended to the whole space so that the full-row inequality holds, for example by $\hat H_j(p)=H_j(p-p_j\mathbf{1})$ for a Hamiltonian written in differences, or by $H_j(p)=-\sum_kQ_{jk}p_k$ for a fixed generator $Q$. The note's summary phrase "convex Hamiltonians" should be read in this sense, and the theorem is a restricted form of the result that this hypothesis would give for the usual Hamiltonian.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.FiniteState`

**Lean:** `MFG.Uniqueness.continuous_time_mfg_unique_of_lasryLions`, in `MFG.Uniqueness.FiniteState`

```lean
MFG.Uniqueness.continuous_time_mfg_unique_of_lasryLions.{u_1} {ι : Type u_1} [Fintype ι]
  {H₀ : ℝ → ι → (ι → ℝ) → ℝ} {Q : ℝ → ι → (ι → ℝ) → ι → ℝ} {F : ℝ → (ι → ℝ) → ι → ℝ} {m₀ : ι → ℝ}
  {uT : (ι → ℝ) → ι → ℝ} {T : ℝ} {u₁ m₁ u₂ m₂ : ℝ → ι → ℝ} (hT : 0 ≤ T)
  (hSol₁ :
    MFG.FiniteState.IsFiniteStateMFGSolution (fun t i p m => H₀ t i p - F t m i)
      (fun t i p x => Q t i p) m₀ uT T u₁ m₁)
  (hSol₂ :
    MFG.FiniteState.IsFiniteStateMFGSolution (fun t i p m => H₀ t i p - F t m i)
      (fun t i p x => Q t i p) m₀ uT T u₂ m₂)
  (hm₁ : ∀ t ∈ Set.Icc 0 T, m₁ t ∈ MFG.FiniteState.ProbSimplex ι)
  (hm₂ : ∀ t ∈ Set.Icc 0 T, m₂ t ∈ MFG.FiniteState.ProbSimplex ι)
  (hMarkov :
    ∀ t ∈ Set.Icc 0 T, ∀ (p : ι → ℝ), MFG.FiniteState.IsMarkovRateMatrix fun j i => Q t j p i)
  (hConvex :
    ∀ t ∈ Set.Icc 0 T,
      ∀ (j : ι) (p₁ p₂ : ι → ℝ), 0 ≤ H₀ t j p₂ - H₀ t j p₁ + ∑ i, Q t j p₁ i * (p₂ i - p₁ i))
  (hMonoF :
    ∀ t ∈ Set.Icc 0 T,
      MFG.FiniteState.IsStrictlyLasryLionsMonotoneOn (MFG.FiniteState.ProbSimplex ι) (F t))
  (hMonoT : MFG.FiniteState.IsLasryLionsMonotoneOn (MFG.FiniteState.ProbSimplex ι) uT) :
  (∀ t ∈ Set.Icc 0 T, m₁ t = m₂ t) ∧ ∀ t ∈ Set.Icc 0 T, u₁ t = u₂ t
```

**Proof record:** [[Continuous-Time-Finite-State-MFG-Unique.proof]]

## Lean dependencies

- [[Continuous-Time-Finite-State-MFG-Solution]]
- [[Finite-State-Lasry-Lions-Monotone-On]]
- [[Finite-State-Probability-Simplex]]
- [[Finite-State-Strictly-Lasry-Lions-Monotone-On]]
- [[Markov-Transition-Rate-Matrix]]
<!-- generated:end -->
