---
type: "theorem"
title: "The almost periodic effective Hamiltonian is locally Lipschitz"
summary: "Under the standing assumptions of Chapter 5, if H is Lipschitz in p on every ball, uniformly in y, then the almost periodic effective Hamiltonian is locally Lipschitz."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: ["Corollary 5.16 of Tran"]
lean: ["PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.locallyLipschitz_almostPeriodicEffectiveHamiltonian"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianLipschitz"
task: "TRAN-COR-5-16"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ satisfy the [[Almost-Periodic-Coercive-Hamiltonian|standing assumptions of Chapter 5]], and suppose that for every $R > 0$ there is $C_R > 0$ with
$$
\lvert H(y, p) - H(y, q)\rvert \le C_R\,\lvert p - q\rvert \qquad \text{for all } y \in \mathbb{R}^n \text{ and } p, q \in B(0, R).
$$
Then the [[Almost-Periodic-Effective-Hamiltonian]] $\overline{H} : \mathbb{R}^n \to \mathbb{R}$ is locally Lipschitz: every point has a neighbourhood on which $\overline{H}$ is Lipschitz.

## Why it matters

It upgrades the continuity of $\overline{H}$ ([[Almost-Periodic-Effective-Hamiltonian-Continuous]]) to Lipschitz continuity when $H$ is Lipschitz in $p$, as for the Hamiltonians of the examples of Chapter 5.

## Proof idea

The proof of [[Almost-Periodic-Effective-Hamiltonian-Continuous]] gives, for $p, q \in B(0, R)$, $\lvert\overline{H}(p) - \overline{H}(q)\rvert \le \omega_R(\lvert p - q\rvert)$, where $\omega_R$ is a modulus of continuity of $H$ on $\mathbb{R}^n \times B(0, R + C(R) + 1)$ and $C(R)$ bounds the Lipschitz constants of the approximate correctors. Under the hypothesis, $\omega_R(r) = C_{R + C(R) + 1}\, r$.

## Fidelity

1. Tran (2021), Corollary 5.16 (`cor: AP H bar locally Lipschitz`), `chapter-almostperiodic.tex`, lines 618–627; the book says only "it is clear from the above proof".
2. The statement is the book's. `LocallyLipschitz` is Mathlib's. The balls $B(0, R)$ are open. $C_R > 0$ is as printed.
3. Vacuity check: the hypotheses are satisfiable by $H(y, p) = \lvert p\rvert$, for which $\overline{H}(p) = \lvert p\rvert$; they are not always true: $H(y, p) = \lvert p\rvert^2 + \lvert p\rvert^{1/2}$ is coercive but not Lipschitz in $p$ near $0$. No derivative, integral or junk value appears.
4. No misprint was found.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianLipschitz`

**Lean:** `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.locallyLipschitz_almostPeriodicEffectiveHamiltonian`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianLipschitz`

```lean
PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.locallyLipschitz_almostPeriodicEffectiveHamiltonian
  {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian H)
  (hLip :
    ∀ R > 0,
      ∃ C,
        0 < C ∧
          ∀ (y p q : EuclideanSpace ℝ (Fin n)),
            p ∈ Metric.ball 0 R → q ∈ Metric.ball 0 R → |H y p - H y q| ≤ C * ‖p - q‖) :
  LocallyLipschitz (PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian hH)
```

**Proof record:** [[Almost-Periodic-Effective-Hamiltonian-Locally-Lipschitz.proof]]

## Lean dependencies

- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Almost-Periodic-Effective-Hamiltonian]]
<!-- generated:end -->
