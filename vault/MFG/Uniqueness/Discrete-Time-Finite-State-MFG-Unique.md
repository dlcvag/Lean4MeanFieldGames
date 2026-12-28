---
type: "theorem"
title: "Lasry–Lions uniqueness for discrete-time finite-state MFGs with separated own-row costs"
summary: "Project lemma: for separated own-row costs, strict single-step minimizers and weakly Lasry–Lions monotone running and terminal couplings, discrete-time finite-state MFG solutions from a common initial probability vector have equal distributions and value functions; a variant of Gomes–Mohr–Souza (2010), Theorem 6."
tags: ["mfg", "finite-state", "uniqueness", "discrete-time", "project-lemma"]
aliases: []
lean: ["MFG.Uniqueness.discrete_time_mfg_unique_of_lasryLions"]
challenge: "Challenges.MFG.Uniqueness.FiniteState"
sources: ["gomesDiscreteTimeFinite2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\iota$ be a finite type, let $N \in \mathbb{N}$, let $c_0 : \mathbb{N} \to \iota \to (\iota \to \mathbb{R}) \to \mathbb{R}$, let $F : \mathbb{N} \to (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $m_0 : \iota \to \mathbb{R}$, let $u_N : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}$, let $u_1, m_1, u_2, m_2 : \mathbb{N} \to \iota \to \mathbb{R}$, and let $P_1, P_2 : \mathbb{N} \to \iota \to \iota \to \mathbb{R}$. Suppose that:
- $(u_1, m_1, P_1)$ and $(u_2, m_2, P_2)$ both satisfy the [[Discrete-Time-Finite-State-MFG-Solution|discrete-time finite-state MFG equations]] on horizon $N$ for the separated own-row single-step cost $(k, i, p, m) \mapsto c_0(k, i, p) + F(k, m)_i$, the initial vector $m_0$ and the terminal map $u_N$; that is, $m_\ell(0) = m_0$, $u_\ell(N) = u_N(m_\ell(N))$, each $P_\ell(k)$ with $k < N$ is a Markov kernel, the chosen row $P_{\ell,i}(k)$ attains the Bellman minimum over $\Delta(\iota)$ with value $u_{\ell,i}(k)$, and $m_\ell(k + 1) = m_\ell(k) P_\ell(k)$, for $\ell = 1, 2$;
- $m_0$ belongs to the [[Finite-State-Probability-Simplex|finite-state probability simplex]] $\Delta(\iota)$;
- single-step minimizers are strict: for every $k < N$, every $i \in \iota$, all $p_1, p_2 \in \Delta(\iota)$ with $p_1 \neq p_2$, and every $w : \iota \to \mathbb{R}$, if $c_0(k, i, p_1) + \sum_{j \in \iota} p_{1,j} w_j \le c_0(k, i, q) + \sum_{j \in \iota} q_j w_j$ for all $q \in \Delta(\iota)$, then $c_0(k, i, p_1) + \sum_{j \in \iota} p_{1,j} w_j < c_0(k, i, p_2) + \sum_{j \in \iota} p_{2,j} w_j$;
- for every $k < N$, $F(k)$ is [[Finite-State-Lasry-Lions-Monotone-On|Lasry–Lions monotone]] on $\Delta(\iota)$;
- $u_N$ is [[Finite-State-Lasry-Lions-Monotone-On|Lasry–Lions monotone]] on $\Delta(\iota)$.

Then $m_1(k) = m_2(k)$ and $u_1(k) = u_2(k)$ for every $k \le N$.

Here $N = 0$ is allowed, and $\iota$ may have any number of elements (it is nonempty, since $m_0 \in \Delta(\iota)$). The running cost $c_0$, the coupling $F$ and the terminal map $u_N$ may depend on the step $k$ and, for $u_N$, on the terminal population. The monotonicity assumed is weak, $\sum_i (F(k, \mu)_i - F(k, \nu)_i)(\mu_i - \nu_i) \ge 0$ for $\mu, \nu \in \Delta(\iota)$, and likewise for $u_N$. The written conclusion does not mention the transition kernels, but they agree too: for every $k < N$, $P_1(k) = P_2(k)$ in every row, populated or not, since once $u_1(k + 1) = u_2(k + 1)$ both rows minimize the same single-step problem and $hStrictMin$ allows only one minimizer. Kernels at $k \ge N$ are unconstrained. Nothing is said about $k > N$.

## Why it matters

This is the discrete-time Lasry–Lions uniqueness theorem for finite-state mean-field games, showing that weak monotonicity of the couplings together with strict optimality of single-step transition probabilities suffices to pin down both the population trajectory and the value function at every step $k \le N$.

## Proof idea

By [[Markov-Kernel-Pushforward-Mem-ProbSimplex]], both $m_1(k)$ and $m_2(k)$ stay in $\Delta(\iota)$ for all $k \le N$. Consider $D(k) = \sum_i (m_{1,i}(k) - m_{2,i}(k))(u_{1,i}(k) - u_{2,i}(k))$. A direct algebraic identity expresses $D(k) - D(k + 1)$ as the coupling monotonicity pairing plus $\sum_i (m_{1,i}(k) G_{2,i}(k) + m_{2,i}(k) G_{1,i}(k))$, where $G_1, G_2 \ge 0$ are the nonnegative Bellman optimality gaps. Telescoping from $0$ to $N$ with $D(0) = 0$ and $D(N) \ge 0$ (by monotonicity of $u_N$) forces every term to vanish, in particular $m_{1,i}(k) G_{2,i}(k) = 0$. Forward induction on $k$ using strict optimality forces $P_{1,i}(k) = P_{2,i}(k)$ whenever $m_{1,i}(k) > 0$, hence $m_1(k) = m_2(k)$ for all $k \le N$. Backward induction from $k = N$ using the Bellman minimization then yields $u_1(k) = u_2(k)$ for all $k \le N$. Finally, for $k < N$ both $P_{1,i}(k)$ and $P_{2,i}(k)$ minimize $p \mapsto c_0(k, i, p) + p \cdot u_1(k + 1)$, so $hStrictMin$ gives $P_1(k) = P_2(k)$ in every row, which the theorem does not state.

## Fidelity

**Project lemma.** No source prints this statement. It is a variant, for separated own-row costs, of the uniqueness theorem of Gomes, Mohr, and Souza (2010) for the initial-terminal value problem, Section 6.2, Theorem 6, p. 325 of the published article (`literature/papers/GomesMohrSouza2010/JMPA-2010-published.pdf`), whose proof is the same Lasry–Lions monotonicity argument. The earlier claim that this note matches "Section 2.2, Theorem 2, pp. 313–314" was wrong: Theorem 2 of that article (Section 3.2, p. 313) is about uniqueness of a Nash-minimizing transition matrix, not of MFG solutions.

What Theorem 6 states: under Assumptions 4, 7 and 8 (Section 2, pp. 311–312), two solutions $\{(\pi^n, V^n)\}$, $\{(\tilde\pi^n, \tilde V^n)\}$, $0 \le n \le N$, of the mean field game (equation (1), p. 310) with $\pi^0 = \tilde\pi^0$ and $V^N = \tilde V^N$ satisfy $\pi^n = \tilde\pi^n$ and $V^n = \tilde V^n$ for all $n$. There the cost $c_{ij}(\pi, P_{i\cdot})$ is independent of time (Assumption 7 makes it depend on the $i$-th row only), Assumption 4 asks for a unique Nash minimizer for every $(\pi, V)$, Assumption 8 is the strong monotonicity $\tilde\pi \cdot (G_{\tilde\pi}(V) - G_\pi(V)) + \pi \cdot (G_\pi(\tilde V) - G_{\tilde\pi}(\tilde V)) \ge \gamma \|\pi - \tilde\pi\|^2$ with $\gamma > 0$, the terminal value $V^N$ is a fixed vector, and $d > 1$, $N \ge 1$.

How this note differs:

- **Separated costs only.** The cost here is $c_0(k, i, p) + F(k, m)_i$, the structure of the source's example (8), p. 312, $c_{ij}(\pi, P_{i\cdot}) = W_i(\pi) + \tilde c_{ij}(P_{i\cdot})$, with $c_0(i, p) = \sum_j \tilde c_{ij}(p) p_j$ and $F = W$. Theorem 6 covers every own-row cost satisfying Assumption 8, not only separated ones; this note says nothing about non-separated costs. The definition [[Discrete-Time-Finite-State-MFG-Solution]] (rewritten on 5 December 2026) is itself restricted to own-row costs, Assumption 7, and does not require $m_0 \in \Delta(\iota)$; this note adds $m_0 \in \Delta(\iota)$ as the hypothesis $hm_0$, so both populations stay in $\Delta(\iota)$ for $k \le N$ and are genuine distributions.
- **Weak monotonicity in place of Assumption 8.** For a separated cost, Assumption 8 is exactly $\gamma$-strong monotonicity of $W$, since $G_\pi(V)_i = W_i(\pi) + \min_{p} (\ldots)$. This note asks only $\gamma = 0$, and instead uses strict optimality of minimizing rows ($hStrictMin$) to conclude, from the vanishing of the mass-weighted Bellman gaps, that the populated rows agree. The source's proof uses $\gamma > 0$ directly.
- **Strict minimizers.** $hStrictMin$ says that a row attaining the single-step minimum is strictly better than every other row of $\Delta(\iota)$; for separated costs the row problem does not depend on $\pi$, and this is Assumption 4's uniqueness, without its existence part (existence is not needed, since each solution supplies its own minimizing rows).
- **Time-dependent data.** $c_0$ and $F$ may depend on the step $k$; the source's costs do not.
- **Density-dependent terminal condition.** The terminal condition is $u(N) = u_N(m(N))$ with $u_N$ weakly Lasry–Lions monotone on $\Delta(\iota)$; the source's fixed terminal vector $V^N$ is the case of a constant $u_N$, which is monotone with pairing $0$.
- **Edge cases.** $N = 0$ and $\iota$ with one element are allowed, where the source has $N \ge 1$ and $d > 1$; for $N = 0$ the conclusion follows directly from the two boundary conditions.

So Theorem 6 for separated costs (8)–(9) follows from this note (take $c_0$, $F$ independent of $k$ and $u_N$ constant), while Theorem 6 for non-separated own-row costs does not. Conversely this note covers cases Theorem 6 does not: two states, $c_0(k, i, p) = p_1^2 + p_2^2$, $F = 0$, $u_N(m) = m$ satisfy every hypothesis here, while $F = 0$ violates Assumption 8 for every $\gamma > 0$ and $u_N$ is not a fixed vector. This does not count toward the coverage of Gomes–Mohr–Souza (2010).

The Lean docstring of `MFG.Uniqueness.discrete_time_mfg_unique_of_lasryLions` in `lean/MFG/Uniqueness/FiniteState.lean` and that of the challenge target in `Challenges/MFG/Uniqueness/FiniteState.lean` both cite Theorem 6, p. 325, as here; the challenge's earlier locator, "§2.2, Theorem 2, pp. 313–314", was corrected on 6 December 2026 (`docs/SPEC_CHANGES.md`).

Vacuity check: a pure finite-sum statement with no derivatives, integrals, or divisions; the hypotheses are satisfiable for any $N \in \mathbb{N}$ and nonempty $\iota$, for example with the strictly convex $c_0(k, i, p) = \sum_j p_j^2$, $F = 0$ and $u_N = 0$, whose single-step minimizer is unique for every $w$ by strict convexity (no Lean example). The definitions used are in `lean/MFG/Spec/FiniteState/Basic.lean`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.MFG.Uniqueness.FiniteState`

**Lean:** `MFG.Uniqueness.discrete_time_mfg_unique_of_lasryLions`, in `MFG.Uniqueness.FiniteState`

```lean
MFG.Uniqueness.discrete_time_mfg_unique_of_lasryLions.{u_1} {ι : Type u_1} [Fintype ι] {N : ℕ}
  {c₀ : ℕ → ι → (ι → ℝ) → ℝ} {F : ℕ → (ι → ℝ) → ι → ℝ} {m₀ : ι → ℝ} {uN : (ι → ℝ) → ι → ℝ}
  {u₁ m₁ u₂ m₂ : ℕ → ι → ℝ} {P₁ P₂ : ℕ → ι → ι → ℝ}
  (hSol₁ :
    MFG.FiniteState.IsDiscreteTimeMFGSolution N (fun k i p m => c₀ k i p + F k m i) m₀ uN u₁ m₁ P₁)
  (hSol₂ :
    MFG.FiniteState.IsDiscreteTimeMFGSolution N (fun k i p m => c₀ k i p + F k m i) m₀ uN u₂ m₂ P₂)
  (hm₀ : m₀ ∈ MFG.FiniteState.ProbSimplex ι)
  (hStrictMin :
    ∀ k < N,
      ∀ (i : ι),
        ∀ p₁ ∈ MFG.FiniteState.ProbSimplex ι,
          ∀ p₂ ∈ MFG.FiniteState.ProbSimplex ι,
            ∀ (w : ι → ℝ),
              p₁ ≠ p₂ →
                (∀ q ∈ MFG.FiniteState.ProbSimplex ι,
                    c₀ k i p₁ + ∑ j, p₁ j * w j ≤ c₀ k i q + ∑ j, q j * w j) →
                  c₀ k i p₁ + ∑ j, p₁ j * w j < c₀ k i p₂ + ∑ j, p₂ j * w j)
  (hMonoF : ∀ k < N, MFG.FiniteState.IsLasryLionsMonotoneOn (MFG.FiniteState.ProbSimplex ι) (F k))
  (hMonoN : MFG.FiniteState.IsLasryLionsMonotoneOn (MFG.FiniteState.ProbSimplex ι) uN) :
  (∀ k ≤ N, m₁ k = m₂ k) ∧ ∀ k ≤ N, u₁ k = u₂ k
```

**Proof record:** [[Discrete-Time-Finite-State-MFG-Unique.proof]]

## Lean dependencies

- [[Discrete-Time-Finite-State-MFG-Solution]]
- [[Finite-State-Lasry-Lions-Monotone-On]]
- [[Finite-State-Probability-Simplex]]
<!-- generated:end -->
