---
type: "theorem"
title: "The viscous cell problem: unique constant, uniqueness up to constants, and the vanishing viscosity limit"
summary: "For a periodic Tonelli Lagrangian: for each ε > 0 exactly one constant admits a classical periodic solution of H(x, Du) = εΔu + c, solutions are unique up to constants, the constants tend to H̄(0), and normalized solutions converge along subsequences to a solution of the cell problem."
tags: ["pde", "hamilton-jacobi", "weak-kam", "vanishing-viscosity"]
aliases: ["Theorem 7.22 of Tran"]
lean: ["PDEBase.HamiltonJacobi.viscousCell_properties"]
challenge: "Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-22-VISCOUS-CELL"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ and $\theta$ be given, let $L$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]) such that $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ tends to $+\infty$ as $\lvert p\rvert \to \infty$, uniformly in $x$ ([[Bernstein-Coercivity]]), and let $c_0$ be a [[Cell-Constant]] of $H$ at $0$, so that $c_0 = \overline{H}(0)$. Then:

1. for every $\varepsilon > 0$ there is exactly one $c \in \mathbb{R}$ for which some $u$ is a [[Viscous-Cell-Solution]] of $H(x, Du) = \varepsilon\Delta u + c$;
2. if $\varepsilon > 0$ and $u_1$, $u_2$ are both viscous cell solutions at $\varepsilon$ and $c$, then $u_1 = u_2 + a$ for some constant $a$;
3. if $c_\varepsilon$ is, for each $\varepsilon > 0$, a constant at which a viscous cell solution exists, then $c_\varepsilon \to c_0$ as $\varepsilon \to 0^+$;
4. if $\varepsilon_k > 0$, $\varepsilon_k \to 0$, and $u_k$ is a viscous cell solution at $\varepsilon_k$ and some constant $c_k$, then there are a strictly increasing $\varphi : \mathbb{N} \to \mathbb{N}$ and a continuous $u$, $\mathbb{Z}^n$-periodic in the sense of [[Smooth-Periodic-Function]], that is a [[Cell-Solution]] of $H(x, Du) = c_0$, such that $u_{\varphi(j)} - \inf_{\mathbb{R}^n} u_{\varphi(j)} \to u$ uniformly on $\mathbb{R}^n$.

## Why it matters

It is the first of the book's two routes from PDE to Mather measures: the viscous approximation is smooth, so the adjoint method applies to it ([[Stationary-Adjoint-Density]], [[Viscous-Cell-Hessian-Adjoint-Bound]]), and part 3 is what identifies the action of the limit measure in Theorem 7.23.

## Proof idea

For fixed $\varepsilon$, solve the discounted problem $\lambda v^\lambda + H(x, Dv^\lambda) = \varepsilon\Delta v^\lambda$, bound $\lambda v^\lambda$ by comparison and $Dv^\lambda$ by the Bernstein method (maximum principle for $\lvert Dv^\lambda\rvert^2/2$), and let $\lambda \to 0$ along a subsequence with $v^\lambda - v^\lambda(0) \to u^\varepsilon$ and $\lambda v^\lambda(0) \to -c$. Uniqueness of $c$ and of $u^\varepsilon$ up to constants is by the strong maximum principle for the difference of two classical solutions. The Bernstein bound is uniform in $\varepsilon < 1/n$, so Arzelà–Ascoli and stability of viscosity solutions give part 4 with some limit constant, which is $\overline{H}(0)$ by uniqueness of the cell constant; this also gives part 3 along every sequence.

## Fidelity

1. Tran (2021), Theorem 7.22, `chapter-weakkam.tex`, lines 947–960; proof lines 963–1035.
2. Differences from the book:
   - Solutions of the viscous cell problem are classical $C^2$ periodic functions (the owner's decision 7 of 13 December 2026); the book's $u^\varepsilon \in C(\mathbb{T}^n)$ does not name a solution notion and its proof says the solution is smooth. Uniqueness of the constant (part 1) and up to constants (part 2) is therefore among classical solutions, which is weaker than among viscosity solutions. Finding `TRAN-THM-7-22-SOLUTION-NOTION`.
   - The hypotheses are made on $L$ (`IsPeriodicTonelli`), not on $H$; the book assumes `eq: H weak KAM` of $H$ and derives the same properties of $L$ (lines 17–31). $\overline{H}(0)$ enters as a [[Cell-Constant]] $c_0$ (the owner's decision 2).
   - The book's "there exists a subsequence $\varepsilon_k \to 0$" is stated in the stronger form the proof gives: every sequence $\varepsilon_k \to 0^+$ has such a subsequence. The book's $\min_{\mathbb{T}^n}$ is the infimum over $\mathbb{R}^n$ of a continuous periodic function, which is attained.
   - Part 3 is stated for any choice of constants $c_\varepsilon$ admitting solutions, which by part 1 is the function $\varepsilon \mapsto \overline{H}^\varepsilon(0)$ on $(0, \infty)$.
   - Added hypothesis: $\Phi(x, p) = \frac12 H(x, p)^2 + D_xH(x, p)\cdot p$ is coercive in $p$, uniformly in $x$ ([[Bernstein-Coercivity]], the Lean predicate `PDEBase.Parabolic.IsCoercivePhi`). It is not among Chapter 7's standing assumptions `eq: H weak KAM` and `eq: L weak KAM` (lines 17–31), and they do not imply it, since they bound no derivative of $D_xH$ in $p$. It is Chapter 1's hypothesis `Lec7-coercivity of H` (`chapter1-HJ.tex`, line 1290), the one Theorem 1.25 states, and it is added by the owner's decision of 15 December 2026, which confirmed finding `TRAN-BERNSTEIN-PHI-COERCIVE` (`docs/SPEC_CHANGES.md`). The book's proof needs it for the existence part: the Bernstein step (lines 993–996, "employ `eq: H weak KAM`") ends with $\Phi(x_0, Dv^\lambda(x_0)) \le C$ and concludes $\lvert Dv^\lambda(x_0)\rvert \le C$, and the same bound, uniform in $\varepsilon < 1/n$, gives the compactness behind parts 3 and 4. $D_xH$ is the derivative of $(x, p) \mapsto H(x, p)$, which exists for the Hamiltonian of a periodic Tonelli Lagrangian (the library's `hasFDerivAt_hamOfTonelli`), so the condition does not rest on Lean's value $0$ for a derivative that does not exist.
3. The coercivity of $\Phi$ is the added hypothesis above; the rest of the proof uses only the standing assumptions.
4. Vacuity check: the hypotheses hold for $L(x, v) = \lvert v\rvert^2/2$, with $H(x, p) = \lvert p\rvert^2/2$ and $c_0 = 0$ (solution $0$); there part 1 says that $c = 0$ is the only constant with a classical periodic solution, which is not trivial. The added coercivity holds here, and for every mechanical Hamiltonian: for $L(x, v) = \frac12\lvert v\rvert^2 - V(x)$ with $V$ periodic and $C^2$, a periodic Tonelli Lagrangian with $\theta = 1$, $H(x, p) = \frac12\lvert p\rvert^2 + V(x)$ and $\Phi(x, p) = \frac12\big(\frac12\lvert p\rvert^2 + V(x)\big)^2 + DV(x)\cdot p$; with $M_0 = \max\lvert V\rvert$ and $M_1 = \max\lvert DV\rvert$, $\frac12\lvert p\rvert^2 + V(x) \ge \frac14\lvert p\rvert^2$ when $\lvert p\rvert^2 \ge 4M_0$, so $\Phi(x, p) \ge \frac1{32}\lvert p\rvert^4 - M_1\lvert p\rvert$, which tends to $+\infty$ uniformly in $x$. For $L(x, v) = \frac12\lvert v\rvert^2$, $\Phi(x, p) = \frac18\lvert p\rvert^4$.
5. Misprints: row 86 of `paper_registry/misprints/Tran2021.md` (the proof writes $\overline{H}^\varepsilon(0) \to -c$ where $c$ is meant) is in the proof and does not change the statement.

<!-- generated:start -->
## Formal status

**Label:** Queued
**Evidence:** stated. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

**Lean:** `PDEBase.HamiltonJacobi.viscousCell_properties`, in `Challenges.PDEBase.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.viscousCell_properties {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ)
  (hΦ : PDEBase.Parabolic.IsCoercivePhi (PDEBase.Control.hamOfTonelli L)) {c₀ : ℝ}
  (hc₀ : PDEBase.HamiltonJacobi.IsCellConstant (PDEBase.Control.hamOfTonelli L) 0 c₀) :
  (∀ (ε : ℝ),
      0 < ε →
        ∃! c,
          ∃ u,
            PDEBase.HamiltonJacobi.IsViscousCellSolution (PDEBase.Control.hamOfTonelli L) ε c u) ∧
    (∀ (ε c : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ),
        0 < ε →
          PDEBase.HamiltonJacobi.IsViscousCellSolution (PDEBase.Control.hamOfTonelli L) ε c u₁ →
            PDEBase.HamiltonJacobi.IsViscousCellSolution (PDEBase.Control.hamOfTonelli L) ε c u₂ →
              ∃ a, ∀ (x : EuclideanSpace ℝ (Fin n)), u₁ x = u₂ x + a) ∧
      (∀ (cε : ℝ → ℝ),
          (∀ (ε : ℝ),
              0 < ε →
                ∃ u,
                  PDEBase.HamiltonJacobi.IsViscousCellSolution (PDEBase.Control.hamOfTonelli L) ε
                    (cε ε) u) →
            Filter.Tendsto cε (nhdsWithin 0 (Set.Ioi 0)) (nhds c₀)) ∧
        ∀ (ε cε : ℕ → ℝ) (uε : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
          (∀ (k : ℕ), 0 < ε k) →
            Filter.Tendsto ε Filter.atTop (nhds 0) →
              (∀ (k : ℕ),
                  PDEBase.HamiltonJacobi.IsViscousCellSolution (PDEBase.Control.hamOfTonelli L)
                    (ε k) (cε k) (uε k)) →
                ∃ φ u,
                  StrictMono φ ∧
                    Continuous u ∧
                      AnalysisBase.Domains.IsPeriodic u ∧
                        PDEBase.HamiltonJacobi.IsCellSolution (PDEBase.Control.hamOfTonelli L) 0 c₀
                            u ∧
                          TendstoUniformly (fun j x => uε (φ j) x - ⨅ y, uε (φ j) y) u Filter.atTop
```

## Lean dependencies

- [[Bernstein-Coercivity]]
- [[Cell-Constant]]
- [[Cell-Solution]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Smooth-Periodic-Function]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Viscous-Cell-Solution]]
<!-- generated:end -->
