---
type: "theorem"
title: "The vanishing discount limit is the largest subsolution that is nonpositive against the minimizing measures"
summary: "For a Hamiltonian H(y, p) = max over |v| ≤ h of (p·v - L(y, v)) with L continuous, v^λ + H̄(0)/λ converges as λ → 0 to the supremum of the subsolutions v of the cell problem with ∫ v dμ ≤ 0 for every minimizing measure μ."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "vanishing-discount", "selection-problem", "mather-theory"]
aliases: ["Theorem 6.10 of Tran"]
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_discounted_add_effective_sSup"]
challenge: "Challenges.PDEBase.HamiltonJacobi.VanishingDiscountSelection"
task: "TRAN-THM-6-10"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian|periodic coercive Hamiltonian]] that is convex in $p$, let $h > 0$, and let $L$ be a [[Periodic-Cost-Hamiltonian|periodic cost]] on the ball of radius $h$ such that
$$
H(y, p) = H_L(y, p) = \max_{\lvert v\rvert \le h}\bigl(p\cdot v - L(y, v)\bigr) \qquad \text{for all } (y, p).
$$
Let $\overline{H}(0)$ be the value at $0$ of the [[Effective-Hamiltonian]] and let $\mathcal{G}_0$ be the cell [[Evaluation-Cones|evaluation cone]]. The set $\mathcal{M}_0$ of *minimizing measures* is the set of real-linear functionals $\Lambda$ on the space of periodic costs such that

1. $\Lambda(f) \ge 0$ for every periodic cost $f \in \mathcal{G}_0$;
2. $\Lambda(f) = 1$ for every periodic cost $f$ that is $1$ on $\mathbb{R}^n \times \overline{B}(0, h)$;
3. $\Lambda(L) = -\overline{H}(0)$.

(Read as measures: probability measures $\mu$ in the dual cone of $\mathcal{G}_0$ with $\int L\,d\mu = -\overline{H}(0)$.) Let $\mathcal{E}$ be the set of [[Periodic-Lipschitz-Subsolutions|Lipschitz periodic subsolutions]] $v$ of $H(y, Dv) = \overline{H}(0)$ such that $\Lambda\bigl((y, w) \mapsto v(y)\bigr) \le 0$ for every $\Lambda \in \mathcal{M}_0$. Then, with $v^\lambda$ the [[Discounted-Cell-Solution|discounted cell solution]] at $p = 0$,
$$
v^\lambda + \lambda^{-1}\overline{H}(0) \longrightarrow v^0 = \sup_{v \in \mathcal{E}} v \qquad \text{uniformly on } \mathbb{R}^n \text{ as } \lambda \to 0^+.
$$

## Why it matters

It identifies the limit of [[Vanishing-Discount-Selection]]: it is the largest subsolution of the cell problem that is nonpositive against the Mather-type measures $\mathcal{M}_0$. The book notes that $v^0$ is a subsolution by stability, and that the proof shows it is in fact a solution of the cell problem, which is not clear from the definition. It is the starting point for the weak KAM description of the selected solution (Chapter 7).

## Proof idea

Normalize $\overline{H}(0) = 0$ and let $\mathcal{U}$ be the set of accumulation points of $v^\lambda$, which is nonempty by the uniform Lipschitz bound; the aim is $\mathcal{U} = \{v^0\}$. For $u \in \mathcal{U}$, say $v^{\lambda_j} \to u$, choose minimizing measures $\mu_j \in \mathcal{G}_{z,\lambda_j}'$ for $\lambda_j v^{\lambda_j}(z)$ (Theorem 6.3) and a weak limit $\mu \in \mathcal{M}_0$ ([[Evaluation-Cone-Weak-Limit]]). Testing with the pairs $(L - \delta v^\delta, v^\delta) \in \mathcal{F}_0$ gives $\langle\mu, u\rangle \le 0$ for every $u \in \mathcal{U}$, so each $u \in \mathcal{U}$ is in $\mathcal{E}$, and then, for $w \in \mathcal{E}$, testing with $(L + \lambda_j w, w) \in \mathcal{F}_{\lambda_j}$ gives $u(z) \ge w(z)$. Hence every accumulation point is the supremum $v^0$ of $\mathcal{E}$.

## Fidelity

1. Tran (2021), Theorem 6.10 (`thm: selection problem vanishing discount with characterization`), `chapter-convextorus.tex`, statement lines 527–538, proof lines 546–606; the set $\mathcal{M}_0$ at lines 518–525.
2. Differences from the book:
   - **The reduced form is assumed.** The book first reduces, without loss of generality (lines 52–86), to $H = H_L$ with $L \in C(\mathbb{T}^n \times \overline{B}_h)$ for some $h > 0$, and defines $\mathcal{M}_0$ from that $L$; the theorem is then stated for the original assumptions, with that reduction understood. Here the reduced form is a hypothesis (`hHL`), so the statement is the theorem for Hamiltonians already of that form. The reduction replaces $H$ by $\tilde H$ with $\tilde H = H$ for $\lvert p\rvert \le C$, which changes neither $v^\lambda$ nor the subsolutions of the cell problem, but $\mathcal{M}_0$ is defined from $\tilde H$, and its independence of the choice of $L$ is not asserted in the book. The Lean covers every $L$ with $H = H_L$.
   - **Measures as functionals,** as in [[Evaluation-Cone-Weak-Limit]]: a functional on the periodic costs that is nonnegative on $\mathcal{G}_0$ (hence on nonnegative costs, which lie in $\mathcal{G}_0$) and equal to $1$ on $1$ is a probability measure on $\mathbb{T}^n \times \overline{B}_h$ by the Riesz theorem, and conversely. Linearity and positivity give continuity, so no measures are lost. The pairing $\langle\mu, v\rangle$ of a measure with a function $v(y)$ of $y$ is $\Lambda$ at the cost $(y, w) \mapsto v(y)$, which is a periodic cost for $v$ continuous and periodic; the Lean quantifies over the proof that it is one.
   - **The limit.** $v^0 = \sup_{v\in\mathcal{E}} v$ is taken pointwise as `sSup` of the values at each $y$, which is a genuine supremum when $\mathcal{E}$ is nonempty and bounded above; the conclusion asserts the convergence to that function, so a junk value $0$ of an unbounded or empty set would make the statement false rather than vacuous. The convergence is as in [[Vanishing-Discount-Selection]].
   - The book's $\mathcal{E}$ is the family of "subsolutions $v$ to the cell problem"; the Lean takes the Lipschitz periodic ones, which are all of them for a coercive $H$.
3. Vacuity check: the hypotheses are satisfiable, for example $h = 1$, $L(y, v) = \lvert v\rvert^2/2 + V(y)$ with $V$ periodic and continuous, whose $H_L(y, p)$ is $\lvert p\rvert^2/2 - V(y)$ for $\lvert p\rvert \le 1$ and has linear growth beyond, where $H_L$ is coercive since $H_L(y, p) \ge h\lvert p\rvert - \max\lvert L\rvert$. $\mathcal{M}_0$ is nonempty (Theorem 6.6) so the constraint in $\mathcal{E}$ is not empty. The conclusion identifies the limit of Theorem 6.9 with the pointwise supremum over $\mathcal{E}$, so it can hold only if $\mathcal{E}$ is nonempty and bounded above.
4. No misprint was found. The reduction to $H = H_L$ is implicit in the printed statement, and is made explicit above.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.VanishingDiscountSelection`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_discounted_add_effective_sSup`, in `PDEBase.HamiltonJacobi.VanishingDiscountSelection`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.tendstoUniformly_discounted_add_effective_sSup
  {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (y : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H y)) {h : ℝ} (hh : 0 < h)
  (L : ↥(PDEBase.HamiltonJacobi.PeriodicContinuousBall n h))
  (hHL :
    ∀ (y p : EuclideanSpace ℝ (Fin n)), H y p = PDEBase.HamiltonJacobi.evalHamiltonian h (↑L) y p) :
  have M₀ :=
    {ℓ |
      (∀ (f : ↥(PDEBase.HamiltonJacobi.PeriodicContinuousBall n h)),
          ↑f ∈ PDEBase.HamiltonJacobi.evalConeZero h → 0 ≤ ℓ f) ∧
        (∀ (f : ↥(PDEBase.HamiltonJacobi.PeriodicContinuousBall n h)),
            (∀ (y v : EuclideanSpace ℝ (Fin n)), v ∈ Metric.closedBall 0 h → ↑f (y, v) = 1) →
              ℓ f = 1) ∧
          ℓ L = -PDEBase.HamiltonJacobi.effectiveHamiltonian hH 0};
  have E :=
    {v |
      v ∈
          PDEBase.HamiltonJacobi.periodicLipschitzSubsolutions H
            (PDEBase.HamiltonJacobi.effectiveHamiltonian hH 0) ∧
        ∀ ℓ ∈ M₀,
          ∀ (hv : PDEBase.HamiltonJacobi.IsPeriodicContinuousOnBall h fun q => v q.1),
            ℓ ⟨fun q => v q.1, hv⟩ ≤ 0};
  TendstoUniformly
    (fun lam y =>
      PDEBase.HamiltonJacobi.discountedCellSolution hH lam 0 y +
        PDEBase.HamiltonJacobi.effectiveHamiltonian hH 0 / lam)
    (fun y => sSup ((fun v => v y) '' E)) (nhdsWithin 0 (Set.Ioi 0))
```

**Proof record:** [[Vanishing-Discount-Limit-Characterization.proof]]

## Lean dependencies

- [[Discounted-Cell-Solution]]
- [[Effective-Hamiltonian]]
- [[Evaluation-Cones]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Periodic-Cost-Hamiltonian]]
- [[Periodic-Lipschitz-Subsolutions]]
<!-- generated:end -->
