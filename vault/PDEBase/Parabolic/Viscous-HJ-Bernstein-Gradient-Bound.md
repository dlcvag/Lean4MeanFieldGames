---
type: "theorem"
title: "Bernstein's bound for the viscous Hamilton–Jacobi Cauchy problem, with existence"
summary: "For H of class C³ with bounded derivatives on bounded sets of momenta and coercive in Bernstein's sense, and a C² datum bounded with two derivatives, the problem u_t + H(x, Du) = εΔu, u(·, 0) = u₀ has for each ε < 1/n a unique global classical solution, and |u_t| + |Du| ≤ C with C independent of ε."
tags: ["pde", "parabolic", "hamilton-jacobi", "a-priori-estimates"]
aliases: ["Theorem 1.25 of Tran"]
lean: ["PDEBase.Parabolic.tran_theorem_1_25"]
challenge: "Challenges.PDEBase.Parabolic.ViscousHJCauchyExistence"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 1$ and let $H : \mathbb{R}^n \to \mathbb{R}^n \to \mathbb{R}$ be a [[Bounded-Hamiltonian|bounded Hamiltonian of order 3]] that is [[Bernstein-Coercivity|coercive in Bernstein's sense]]. Let $u_0$ be an [[Viscous-HJ-Initial-Datum|initial datum]]: $C^2$, with $u_0$, $Du_0$, $D^2u_0$ bounded by $A_0, A_1, A_2$. Then there is $C \ge 0$ such that for every $\varepsilon$ with $0 < \varepsilon$ and $\varepsilon n < 1$ there is $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ with:

1. $u$ is a [[Viscous-HJ-Global-Solution|global classical solution]] of
$$
u_t + H(x, Du) = \varepsilon \Delta u \quad \text{in } \mathbb{R}^n \times (0, \infty), \qquad u(\cdot, 0) = u_0;
$$
2. for every $T > 0$, $u$ is a [[Viscous-HJ-Bounded-Classical-Solution|bounded classical solution with bounded gradient]] of the same equation on $\mathbb{R}^n \times [0, T]$;
3. for every $t > 0$, $u(\cdot, t)$ is $C^3$;
4. uniqueness: every $v$ that is a bounded classical solution with bounded gradient on $\mathbb{R}^n \times [0, T]$ for every $T > 0$, with $v(\cdot, 0) = u_0$, equals $u$ on $\mathbb{R}^n \times [0, \infty)$;
5. for all $x \in \mathbb{R}^n$ and $t > 0$,
$$
\lvert u_t(x, t) \rvert + \lvert Du(x, t) \rvert \le C,
$$
with $u_t$ the derivative of $s \mapsto u(x, s)$ at $t$ and $Du$ the gradient of $u(\cdot, t)$.

The constant $C$ depends on $n$, $H$ and $u_0$ only, not on $\varepsilon$.

## Why it matters

This is the a priori estimate that makes the vanishing viscosity method work: with it, Theorem 1.13 holds with nothing assumed about the viscous solutions ([[Vanishing-Viscosity-Cauchy-Existence]]). The same method, for the static equation, gives Corollary 1.28 and Theorem 1.42 ([[Static-Vanishing-Viscosity]], [[Static-Viscous-Rate]]).

## Proof idea

Existence is proved, not quoted: a contraction for Duhamel's formula among functions bounded with two space derivatives gives a local solution, whose time of existence depends only on bounds of the datum; regularity for $t > 0$ gives third derivatives in $x$ (this is where $H \in C^3$ is used), and a bound on $D^2u$ from a bound on $Du$. The time derivative is bounded by $C_0$, a bound of $\lvert H(x, Du_0)\rvert + \lvert\Delta u_0\rvert$, by comparing $u$ with its time translates and with the barriers $u_0 \pm C_0 t$; one may take $C_0 = C_0' + nA_2$ with $C_0'$ a bound of $\lvert H\rvert$ on $\mathbb{R}^n \times B(0, A_1)$. Bernstein's method bounds the gradient: $\psi = \tfrac12\lvert Du\rvert^2$ satisfies a linear parabolic inequality, and at a maximum of $\psi - \delta(\lvert x\rvert^2 + Kt)$ (on the whole space $\psi$ need not attain its maximum; $\delta \to 0$ afterwards) the inequality $\varepsilon/n > \varepsilon^2$, true for $\varepsilon < 1/n$, together with the coercivity of $\Phi = \tfrac12 H^2 + D_xH \cdot p$ bounds $\lvert Du\rvert$ by $\max(A_1, R)$, where $\Phi \ge C_0^2$ for $\lvert p\rvert \ge R$. The gradient bound prevents blow-up, so the local solution continues to every $[0, T]$, and uniqueness on each $[0, T]$ glues the solutions. The constant is $C = C_0 + \max(A_1, R)$.

## Fidelity

1. Tran (2021), Theorem 1.25 (`thm: gradient bounds by Bernstein`), `chapter1-HJ.tex`, lines 1297–1304, proof to line 1413; hypotheses `Lec7-u-0` and `Lec7-coercivity of H`, lines 1283–1293; the problem `Lec7-Cvarepsilon`, lines 1266–1271.
2. Differences from the book:
   - **$H \in C^3$, stronger than the book's $C^2$.** The hypothesis is `IsBoundedHamiltonian 3`: $H \in C^3$ with all derivatives up to order 3 bounded on $\mathbb{R}^n \times B(0, R)$ for each $R$, where the book has $H \in C^2$ and $H, D_pH \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ (see [[Bounded-Hamiltonian]]). The owner's decision of 30 November 2026, alternative 3 of section 14 of `docs/TRAN2021_PLAN.md`: existence and the theorem are proved for $C^3$ now, because the book's proof differentiates the equation twice in $x$ (Step 2, "smooth enough"), and the Hölder theory that would give this for $H \in C^2$ is not in the library; it is to replace the hypothesis later.
   - **$\varepsilon n < 1$, narrower than the book's $\varepsilon \in (0, 1)$.** The book states the theorem for $\varepsilon \in (0, 1)$, but its proof uses $\varepsilon < 1/n$ (line 1356: "for each $\varepsilon < \frac1n$, we have $\frac{\varepsilon}{n} > \varepsilon^2$"), and for $\varepsilon \in [1/n, 1)$ the argument gives no bound. The owner decided on 7 December 2026 that the theorem is stated for $\varepsilon < 1/n$ (section 16 of `docs/TRAN2021_PLAN.md`), and row 29 of `paper_registry/misprints/Tran2021.md` records the misprint. Nothing later needs the wider range, since vanishing viscosity uses small $\varepsilon$ only. For $n = 1$ the two ranges agree.
   - **Existence is proved.** The book quotes existence and uniqueness of a smooth solution from the literature (line 1295); here they are conclusions (items 1–4), as the owner decided on 29 November 2026 (section 14 of `docs/TRAN2021_PLAN.md`). The solution is $C^2$ in $x$, $C^3$ in $x$ for $t > 0$ and $C^1$ in $t$, not "smooth"; uniqueness holds among bounded solutions with bounded gradient on every $[0, T]$.
   - The bound is claimed for $t > 0$; the book says $t \ge 0$. At $t = 0$ the time derivative would be one-sided, and the gradient bound does hold there by continuity. The book's $C > 0$ is $C \ge 0$ here, an equivalent form.
   - $n \ge 1$ is assumed; the book's $n$ is implicitly at least $1$.
   - The book's equation is $u_t + H(x, Du) = \varepsilon\Delta u$; the global solution is stated with the zeroth-order coefficient $\lambda = 0$ of [[Viscous-HJ-Global-Solution]], which is that equation.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \lvert p\rvert^2$ (then $\Phi = \tfrac12\lvert p\rvert^4$) and $u_0 = 0$; the conclusion is then not trivial, since it asserts existence of a solution. The derivatives in the conclusion are true derivatives: $u(\cdot, t)$ is $C^2$ and $u(x, \cdot)$ is $C^1$ for $t > 0$, by the closed-solution class. $\Phi$ involves a derivative of $H$, which is $C^3$. No integral, supremum or division occurs in the statement.
4. Misprints: row 29 of `paper_registry/misprints/Tran2021.md` (the range of $\varepsilon$), read as $\varepsilon < 1/n$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.ViscousHJCauchyExistence`

**Lean:** `PDEBase.Parabolic.tran_theorem_1_25`, in `PDEBase.Parabolic.ViscousHJCauchyExistence`

```lean
PDEBase.Parabolic.tran_theorem_1_25 {n : ℕ}
  {H : PDEBase.Parabolic.Eucl n → PDEBase.Parabolic.Eucl n → ℝ} (hn : 0 < n)
  (hH : PDEBase.Parabolic.IsBoundedHamiltonian 3 H) (hΦ : PDEBase.Parabolic.IsCoercivePhi H)
  {u₀ : PDEBase.Parabolic.Eucl n → ℝ} {A0 A1 A2 : ℝ}
  (hu₀ : PDEBase.Parabolic.InitialDatum u₀ A0 A1 A2) :
  ∃ C,
    0 ≤ C ∧
      ∀ (ε : ℝ),
        0 < ε →
          ε * ↑n < 1 →
            ∃ u,
              PDEBase.Parabolic.IsGlobalHJSolution ε 0 H u₀ u ∧
                (∀ (T : ℝ), 0 < T → PDEBase.Parabolic.IsViscousHJSolutionL ε 0 H T u) ∧
                  (∀ (t : ℝ), 0 < t → ContDiff ℝ 3 fun y => u (y, t)) ∧
                    (∀ (v : PDEBase.Parabolic.Eucl n × ℝ → ℝ),
                        (∀ (T : ℝ), 0 < T → PDEBase.Parabolic.IsViscousHJSolutionL ε 0 H T v) →
                          (∀ (x : PDEBase.Parabolic.Eucl n), v (x, 0) = u₀ x) →
                            ∀ (x : PDEBase.Parabolic.Eucl n) (t : ℝ), 0 ≤ t → v (x, t) = u (x, t)) ∧
                      ∀ (x : PDEBase.Parabolic.Eucl n) (t : ℝ),
                        0 < t → |deriv (fun s => u (x, s)) t| + ‖gradient (fun y => u (y, t)) x‖ ≤ C
```

**Proof record:** [[Viscous-HJ-Bernstein-Gradient-Bound.proof]]

## Lean dependencies

- [[Bernstein-Coercivity]]
- [[Bounded-Hamiltonian]]
- [[Viscous-HJ-Bounded-Classical-Solution]]
- [[Viscous-HJ-Global-Solution]]
- [[Viscous-HJ-Initial-Datum]]
<!-- generated:end -->
