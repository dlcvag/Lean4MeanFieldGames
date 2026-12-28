---
type: "theorem"
title: "Periodic homogenization of the Cauchy problem"
summary: "Locally uniform limits of solutions of u_t + H(x/eps, Du) = 0 solve u_t + Hbar(Du) = 0; when H is Lipschitz in p and the solutions are equibounded and equi-Lipschitz with the same initial data, the whole family converges to the unique solution of the effective problem."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isViscositySolution_homogenization_limit", "PDEBase.HamiltonJacobi.effective_solution_unique", "PDEBase.HamiltonJacobi.homogenization_cauchy"]
challenge: "Challenges.PDEBase.HamiltonJacobi.PeriodicHomogenization"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] and $\overline{H}$ its [[Effective-Hamiltonian]]. Functions are on $\mathbb{R} \times \mathbb{R}^n$, time first. In each equation the spatial gradient of a test function, a linear functional, is turned into a vector by the Riesz isomorphism, and $H(x/\varepsilon, \cdot)$ is $H(\varepsilon^{-1} x, \cdot)$. Solutions are [[Viscosity-Solution]]s.

1. (The limit solves the effective equation.) Let $I \subseteq \mathbb{R}$ be open, $\varepsilon_k > 0$ with $\varepsilon_k \to 0$, and let $u_k$ be continuous on $I \times \mathbb{R}^n$ and viscosity solutions there of $\partial_t u + H(x/\varepsilon_k, Du) = 0$. If $u_k \to \bar u$ locally uniformly on $I \times \mathbb{R}^n$, then $\bar u$ is a viscosity solution of $\partial_t u + \overline{H}(Du) = 0$ on $I \times \mathbb{R}^n$.
2. (Uniqueness for the effective equation.) Suppose $C \ge 0$ and $p \mapsto H(y, p)$ is $C$-Lipschitz for every $y$. If $w_1, w_2$ are viscosity solutions of $\partial_t u + \overline{H}(Du) = 0$ on $(0, \infty) \times \mathbb{R}^n$, each bounded and Lipschitz on every strip $[0, T] \times \mathbb{R}^n$, and $w_1(0, \cdot) = w_2(0, \cdot) = u_0$, then $w_1 = w_2$ on $[0, \infty) \times \mathbb{R}^n$.
3. (Convergence of the whole family.) Suppose $p \mapsto H(y, p)$ is $C$-Lipschitz for every $y$, $u_0$ is bounded and Lipschitz, and for every $\varepsilon > 0$ a function $u^\varepsilon$ is given that is a viscosity solution of $\partial_t u + H(x/\varepsilon, Du) = 0$ on $(0, \infty) \times \mathbb{R}^n$ with $u^\varepsilon(0, \cdot) = u_0$. Suppose the family is bounded and equi-Lipschitz on strips: for every $T$ there are $M, L$ such that, for every $\varepsilon > 0$, $\lvert u^\varepsilon \rvert \le M$ and $\lvert u^\varepsilon(P) - u^\varepsilon(Q) \rvert \le L\,\mathrm{dist}(P, Q)$ on $[0, T] \times \mathbb{R}^n$. Then there is a viscosity solution $\bar u$ of $\partial_t u + \overline{H}(Du) = 0$ on $(0, \infty) \times \mathbb{R}^n$ with $\bar u(0, \cdot) = u_0$, bounded and Lipschitz on every strip, such that $u^\varepsilon \to \bar u$ uniformly on every compact subset of $[0, \infty) \times \mathbb{R}^n$ as $\varepsilon \to 0^+$. By part 2 it is the only such solution.

## Why it matters

This is the main theorem of periodic homogenization (Lions, Papanicolaou and Varadhan; Evans): the oscillating problems converge to an effective problem whose Hamiltonian is the [[Effective-Hamiltonian]].

## Proof idea

Part 1 is Evans's perturbed test function method, as in the book's Steps 1 to 4. If $\bar u - \varphi$ has a strict maximum at $(t_0, x_0)$ and $p = D\varphi(t_0, x_0)$, take a Lipschitz periodic cell solution $v$ at $p$ and test $u_k$ against $\varphi(t, x) + \varepsilon v(y) + \lvert y - x/\varepsilon \rvert^2$, with $y$ a second variable (the book's parameter $\eta$ is fixed to $1$). The minimizer $y_\varepsilon$ is within $\varepsilon\,\mathrm{Lip}(v)$ of $x_\varepsilon/\varepsilon$, the momentum $q_\varepsilon$ is a subgradient of $v$ at $y_\varepsilon$ and bounded by $2\,\mathrm{Lip}(v)$, and the cell problem with the uniform continuity of $H$ on slabs gives $\varphi_t + \overline{H}(p) \le 0$. The supersolution half is by negation. Part 2 is the comparison principle ([[Viscosity-Uniqueness-Cauchy]]) for $\overline{H}$, which is $C$-Lipschitz by [[Effective-Hamiltonian-Properties]]. Part 3: by the Arzelà–Ascoli theorem every sequence $\varepsilon_k \to 0$ has a subsequence converging locally uniformly; by part 1 the limit solves the effective problem, by part 2 it is always the same, so the whole family converges.

## Fidelity

1. Tran (2021), Theorem 4.7, label `Homogenization for Cauchy problem - classical setting`, `chapter-periodic.tex`, statement lines 430–447, proof lines 561–646.
2. Differences from the book:
   - **The solutions are hypotheses.** The book takes $u^\varepsilon$ to be "the unique viscosity solution" for $u_0 \in \mathrm{BUC} \cap \mathrm{Lip}$, and gets the bounds on strips from Theorem 1.36. The Lean (part 3) assumes that the solutions $u^\varepsilon$ are given and that they are bounded and equi-Lipschitz on strips; it asserts neither their existence nor their uniqueness. Packet `TRAN-HOMOGENIZATION-EXISTENCE` is removing these hypotheses, through the existence results of Chapter 1 (Theorem 1.38) for $H(x/\varepsilon, p)$.
   - **$H$ is Lipschitz in $p$ in parts 2 and 3.** The book assumes only the standing assumptions, and appeals to the comparison principle for $u_t + \overline{H}(Du) = 0$. The Lean assumes $p \mapsto H(y, p)$ globally $C$-Lipschitz, uniformly in $y$, so that $\overline{H}$ is Lipschitz and the comparison of Chapter 1 applies. Part 1 needs only the standing assumptions.
   - The hypotheses that $u_0$ is bounded and Lipschitz are stated but not used in the proof (they follow from the bounds at $T = 0$). Continuity of the $u_k$ up to $t = 0$ is not used in part 1.
   - Part 1 holds on any open time set $I$ and along any sequence $\varepsilon_k \to 0$, which is more general than the book's $(0, \infty)$. The book's $u^\varepsilon \to u$ locally uniformly on $\mathbb{R}^n \times [0, \infty)$ is stated as uniform convergence on every compact subset of $[0, \infty) \times \mathbb{R}^n$ along $\varepsilon \to 0^+$.
   - Uniqueness in part 2 is in the class of functions bounded and Lipschitz on every strip.
3. Vacuity check: satisfiable, for example $H(y, p) = \lVert p \rVert$ (coercive, periodic, $1$-Lipschitz in $p$), $u_0 = 0$ and $u^\varepsilon = 0$, which solve $u_t + \lVert Du \rVert = 0$. The bounds are explicit inequalities with the constants chosen before $\varepsilon$. The limit along $\varepsilon \to 0^+$ uses the filter of right neighbourhoods of $0$, so only positive $\varepsilon$ count. $\overline{H}$ is a genuine cell constant. No integral, infimum, supremum or division by a possibly zero number appears ($\varepsilon > 0$).
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Theorem 4.7.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.PeriodicHomogenization`

**Lean:** `PDEBase.HamiltonJacobi.isViscositySolution_homogenization_limit`, in `PDEBase.HamiltonJacobi.PeriodicHomogenization`

```lean
PDEBase.HamiltonJacobi.isViscositySolution_homogenization_limit {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) {I : Set ℝ} (hI : IsOpen I)
  {ε : ℕ → ℝ} (hε : ∀ (k : ℕ), 0 < ε k) (hε0 : Filter.Tendsto ε Filter.atTop (nhds 0))
  {u : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {ū : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  (hu_cont : ∀ (k : ℕ), ContinuousOn (u k) (I ×ˢ Set.univ))
  (hu : TendstoLocallyUniformlyOn u ū Filter.atTop (I ×ˢ Set.univ))
  (hsol :
    ∀ (k : ℕ),
      PDEBase.HamiltonJacobi.IsViscositySolution I
        (fun x x_1 ℓ =>
          H ((ε k)⁻¹ • x_1) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
        (u k)) :
  PDEBase.HamiltonJacobi.IsViscositySolution I
    (fun x x_1 ℓ =>
      PDEBase.HamiltonJacobi.effectiveHamiltonian hH
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ))
    ū
```

**Proof record:** [[Periodic-Homogenization-Cauchy.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Viscosity-Solution]]
<!-- generated:end -->
