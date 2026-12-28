---
type: "theorem"
title: "Existence of a viscosity solution of the Cauchy problem by vanishing viscosity, with nothing assumed on the viscous solutions"
summary: "For H = H(p) of class C³ with |H(p)| → ∞ and a C² datum bounded with two derivatives, the viscous problems have unique global classical solutions with |u_t| + |Du| ≤ C independent of ε, and along a subsequence of any ε_k → 0 with ε_k n < 1 they converge locally uniformly to a viscosity solution of u_t + H(Du) = 0 with u(0, ·) = u₀."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: ["Theorem 1.13 of Tran, unconditional"]
lean: ["PDEBase.HamiltonJacobi.vanishing_viscosity_cauchy", "PDEBase.HamiltonJacobi.tran_theorem_1_13_unconditional"]
challenge: "Challenges.PDEBase.HamiltonJacobi.VanishingViscosityCauchy"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 1$, let $H_s : \mathbb{R}^n \to \mathbb{R}$ be $C^3$ with $\lvert H_s(p)\rvert \to \infty$ as $\lvert p\rvert \to \infty$ (for every $N$ there is $R$ with $N \le \lvert H_s(p)\rvert$ whenever $\lvert p \rvert \ge R$), and let $u_0$ be an [[Viscous-HJ-Initial-Datum|initial datum]]: $C^2$, with $u_0$, $Du_0$, $D^2u_0$ bounded by $A_0, A_1, A_2$. Write $H(x, p) = H_s(p)$. Here $\mathbb{R}^n$ is the Euclidean space fixed in [[Bounded-Hamiltonian]].

**First form.** Let $\varepsilon_k > 0$ with $\varepsilon_k n < 1$ for every $k$ and $\varepsilon_k \to 0$. Then there are $C$ and functions $U_k : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ such that, for every $k$, $U_k$ is a [[Viscous-HJ-Global-Solution|global classical solution]] of $u_t + H_s(Du) = \varepsilon_k \Delta u$ with $U_k(\cdot, 0) = u_0$; for every $T > 0$ it is a [[Viscous-HJ-Bounded-Classical-Solution|bounded classical solution with bounded gradient]] of that equation on $\mathbb{R}^n \times [0, T]$; every $v$ that is one for every $T > 0$ with $v(\cdot, 0) = u_0$ equals $U_k$ for $t \ge 0$; and $\lvert \partial_t U_k(x, t)\rvert + \lvert D U_k(x, t)\rvert \le C$ for all $x$ and all $t > 0$.

Moreover there are a strictly increasing $\sigma : \mathbb{N} \to \mathbb{N}$ and $u : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$, a function of $(t, x)$, such that $\varepsilon_{\sigma(j)} \to 0$, $u$ is continuous on $[0, \infty) \times \mathbb{R}^n$, $U_{\sigma(j)}(x, t) \to u(t, x)$ locally uniformly on $[0, \infty) \times \mathbb{R}^n$, $u(0, x) = u_0(x)$ for every $x$, and $u$ is a [[Viscosity-Solution|viscosity solution]] of
$$
u_t + H_s(Du) = 0 \qquad \text{in } (0, \infty) \times \mathbb{R}^n,
$$
with the Hamiltonian evaluated at the [[Riesz-Covector-To-Vector|vector of the differential]] $Du$.

**Second form.** There is a sequence $\varepsilon_k$ with $\varepsilon_k > 0$, $\varepsilon_k n < 1$ and $\varepsilon_k \to 0$ for which the conclusion of the first form holds (in the proof, $\varepsilon_k = 1/(n(k + 2))$).

## Why it matters

Theorem 1.13 of the book assumes that the viscous problems have unique smooth solutions with an $\varepsilon$-independent bound on $\lvert u_t\rvert + \lvert Du\rvert$. Here these assumptions are discharged by [[Viscous-HJ-Bernstein-Gradient-Bound]] (Theorem 1.25), so the vanishing viscosity method gives the existence of a Lipschitz viscosity solution of the Cauchy problem from the data alone. It is the conditional theorem [[Vanishing-Viscosity-Limit]] with its hypotheses proved.

## Proof idea

For $H(x, p) = H_s(p)$ with $H_s \in C^3$, the derivatives of $H$ on $\mathbb{R}^n \times B(0, R)$ are those of $H_s$ on the compact ball, so $H$ is a [[Bounded-Hamiltonian|bounded Hamiltonian of order 3]]; and $\Phi = \tfrac12 H_s^2$, so $\lvert H_s\rvert \to \infty$ is the [[Bernstein-Coercivity|coercivity]] of Theorem 1.25. Theorem 1.25 then gives, for each $k$, the solution $U_k$, its uniqueness, and one constant $C$ for all $k$. The conditional theorem `exists_vanishing_viscosity_limit` of [[Vanishing-Viscosity-Limit]] applies after two conversions: the order of the variables, $(x, t)$ for the solutions and $(t, x)$ for the limit, and the Hamiltonian of a vector or of a covector, identified by the inverse Riesz map.

## Fidelity

In Lean the first form is `vanishing_viscosity_cauchy` and the second `tran_theorem_1_13_unconditional`.

1. Tran (2021), Theorem 1.13 (`Existence of viscosity solution via vanishing viscosity method.`), `chapter1-HJ.tex`, lines 659–675, proof lines 677–700, with the viscous solutions and their bound supplied by Theorem 1.25 (lines 1297–1304).
2. Differences from the book:
   - **Stronger hypotheses on $H$ and $u_0$.** The book's $H = H(p)$ is only continuous, and $u_0 \in \mathrm{BUC} \cap \mathrm{Lip}$; in exchange it assumes that each viscous problem has a unique smooth solution and that $\lvert u^\varepsilon_t\rvert + \lvert Du^\varepsilon\rvert \le C$ for $\varepsilon \in (0, 1)$. Here nothing is assumed about the viscous solutions, and the hypotheses are what Theorem 1.25 needs to construct them: $H_s \in C^3$, $\lvert H_s(p)\rvert \to \infty$ as $\lvert p\rvert \to \infty$ (the book has no coercivity in Theorem 1.13), and $u_0 \in C^2$ with $u_0$, $Du_0$, $D^2u_0$ bounded. The $C^3$ is the owner's decision of 30 November 2026 (alternative 3 of section 14 of `docs/TRAN2021_PLAN.md`), and "Theorem 1.13 with nothing assumed about the viscous solutions" is the item the owner put in `v0.1` on 7 December 2026 (section 16). The case $H$ continuous, $u_0$ Lipschitz is not covered by this statement; [[Vanishing-Viscosity-Limit]] is the book's conditional form.
   - **The range of $\varepsilon$.** The viscous solutions are constructed for $\varepsilon n < 1$ (the range of Theorem 1.25, owner's decision of 7 December 2026, section 16; misprint 29 of `paper_registry/misprints/Tran2021.md`), and the first form asks the sequence to lie in that range; the book has $\varepsilon \in (0, 1)$. Since only $\varepsilon \to 0$ matters, no generality is lost in the limit.
   - The book's subsequence $\{\varepsilon_j\} \searrow 0$ is $\varepsilon_{\sigma(j)}$, for any given sequence in the first form; the second form chooses the sequence. The book's conclusion "$u$ is a viscosity solution of the Cauchy problem, $u \in C(\mathbb{R}^n \times [0, \infty))$" is spelled out as continuity, locally uniform convergence and $u(0, \cdot) = u_0$ on $[0, \infty) \times \mathbb{R}^n$ and the viscosity property on the open half-space, as in [[Vanishing-Viscosity-Limit]].
   - The bound $\lvert \partial_t U_k\rvert + \lvert DU_k\rvert \le C$ is stated for $t > 0$ (the book: $t \ge 0$), and existence and uniqueness of the viscous solutions are conclusions, with uniqueness among bounded solutions with bounded gradient.
   - $n \ge 1$ is assumed.
3. Vacuity check: the hypotheses are satisfiable, for example $H_s(p) = \lvert p\rvert^2$ and $u_0 = 0$. The derivatives in the conclusion are true ones, by the regularity in the solution classes; $u$ is a function of $(t, x)$ and the solutions of $(x, t)$, which the statement writes as $U_{\sigma(j)}(z_2, z_1)$ for $z = (t, x)$. No integral, supremum or division occurs.
4. Misprints: row 29 of `paper_registry/misprints/Tran2021.md` concerns the range of $\varepsilon$ in Theorem 1.25, used here; none concerns Theorem 1.13.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.VanishingViscosityCauchy`

**Lean:** `PDEBase.HamiltonJacobi.vanishing_viscosity_cauchy`, in `PDEBase.HamiltonJacobi.VanishingViscosityCauchy`

```lean
PDEBase.HamiltonJacobi.vanishing_viscosity_cauchy {n : ℕ} {Hs : PDEBase.Parabolic.Eucl n → ℝ}
  (hn : 0 < n) (hHs : ContDiff ℝ 3 Hs)
  (hcoer : ∀ (N : ℝ), ∃ R, ∀ (p : PDEBase.Parabolic.Eucl n), R ≤ ‖p‖ → N ≤ |Hs p|)
  {u₀ : PDEBase.Parabolic.Eucl n → ℝ} {A0 A1 A2 : ℝ}
  (hu₀ : PDEBase.Parabolic.InitialDatum u₀ A0 A1 A2) {E : ℕ → ℝ}
  (hE : ∀ (k : ℕ), 0 < E k ∧ E k * ↑n < 1) (hE0 : Filter.Tendsto E Filter.atTop (nhds 0)) :
  ∃ C U,
    (∀ (k : ℕ),
        PDEBase.Parabolic.IsGlobalHJSolution (E k) 0 (fun x p => Hs p) u₀ (U k) ∧
          (∀ (T : ℝ),
              0 < T → PDEBase.Parabolic.IsViscousHJSolutionL (E k) 0 (fun x p => Hs p) T (U k)) ∧
            (∀ (v : PDEBase.Parabolic.Eucl n × ℝ → ℝ),
                (∀ (T : ℝ),
                    0 < T → PDEBase.Parabolic.IsViscousHJSolutionL (E k) 0 (fun x p => Hs p) T v) →
                  (∀ (x : PDEBase.Parabolic.Eucl n), v (x, 0) = u₀ x) →
                    ∀ (x : PDEBase.Parabolic.Eucl n) (t : ℝ), 0 ≤ t → v (x, t) = U k (x, t)) ∧
              ∀ (x : PDEBase.Parabolic.Eucl n) (t : ℝ),
                0 < t → |deriv (fun s => U k (x, s)) t| + ‖gradient (fun y => U k (y, t)) x‖ ≤ C) ∧
      ∃ σ u,
        StrictMono σ ∧
          Filter.Tendsto (fun j => E (σ j)) Filter.atTop (nhds 0) ∧
            ContinuousOn u (Set.Ici 0 ×ˢ Set.univ) ∧
              TendstoLocallyUniformlyOn (fun j z => U (σ j) (z.2, z.1)) u Filter.atTop
                  (Set.Ici 0 ×ˢ Set.univ) ∧
                (∀ (x : PDEBase.Parabolic.Eucl n), u (0, x) = u₀ x) ∧
                  PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
                    (fun x x_1 p => Hs ((PDEBase.Parabolic.rieszSymm n) p)) u
```

**Proof record:** [[Vanishing-Viscosity-Cauchy-Existence.proof]]

## Lean dependencies

- [[Bounded-Hamiltonian]]
- [[Riesz-Covector-To-Vector]]
- [[Viscosity-Solution]]
- [[Viscous-HJ-Bounded-Classical-Solution]]
- [[Viscous-HJ-Global-Solution]]
- [[Viscous-HJ-Initial-Datum]]
<!-- generated:end -->
