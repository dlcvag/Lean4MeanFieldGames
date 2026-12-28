---
type: "theorem"
title: "The Cauchy problem without the Lipschitz structure condition"
summary: "Without the structure condition on H, the Cauchy problem for a coercive Hamiltonian that is bounded and uniformly continuous on slabs of bounded momenta has a bounded uniformly continuous Lipschitz viscosity solution, and it is the only solution that is Lipschitz in space and time; comparison holds between Lipschitz sub- and supersolutions."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.cauchy_comparison_of_lipschitz_solutions", "PDEBase.HamiltonJacobi.cauchy_unique_of_lipschitz", "PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_no_structure"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CauchyExistenceNoStructure"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Throughout, $d \in \mathbb{N}$ and $H : \mathbb{R}^d \times (\mathbb{R}^d)^* \to \mathbb{R}$. No Lipschitz structure condition on $H$ is assumed.

1. (Comparison between Lipschitz solutions.) Let $T, \Lambda, M \ge 0$ with $T > 0$ and suppose $\lvert H(x, p)\rvert  \le M$ for $\Vert p\Vert  \le \Lambda$ and $H$ is uniformly continuous on $\mathbb{R}^d \times \{\Vert p\Vert  \le \Lambda\}$. Let $u$ be a [[Viscosity-Subsolution|viscosity subsolution]] and $v$ a [[Viscosity-Supersolution|viscosity supersolution]] of $\partial_t w + H(x, D_x w) = 0$ on $(0, T) \times \mathbb{R}^d$, both bounded and uniformly continuous on $[0, T] \times \mathbb{R}^d$ and $\Lambda$-Lipschitz in $x$ at every time $t \ge 0$. If $u(0, \cdot) \le v(0, \cdot)$ then $u \le v$ on $[0, T] \times \mathbb{R}^d$.
2. (Uniqueness among Lipschitz solutions.) Let $H$ be bounded on $\mathbb{R}^d \times \{\Vert p\Vert  \le R\}$ and uniformly continuous on $\mathbb{R}^d \times B(0, R)$ for every $R$. Let $g$ be bounded. Two [[Viscosity-Solution|viscosity solutions]] $u, v$ on $(0, T) \times \mathbb{R}^d$ for every $T$, with $u(0, \cdot) = v(0, \cdot) = g$, that are Lipschitz in space and time ($\lvert u(t, x) - u(s, y)\rvert  \le L\Vert x - y\Vert  + K\lvert t - s\rvert $ for $t, s \ge 0$) coincide for $t \ge 0$.
3. (Theorem 1.38.) Let $H$ be as in (2) and coercive (for every $M$ there is $R$ with $H(x, p) \ge M$ for $\Vert p\Vert  \ge R$), and let $u_0 \in C^1$ be bounded with bounded derivative. Then there is a solution $U$ of the Cauchy problem with $U(0, \cdot) = u_0$ that is bounded and uniformly continuous on each slab, a viscosity solution on $(0, T) \times \mathbb{R}^d$ for every $T$, and Lipschitz in space and time, and every viscosity solution $V$ with $V(0, \cdot) = u_0$ that is Lipschitz in space and time equals $U$ for $t \ge 0$.

## Why it matters

The structure condition $C(1 + \|p\|)\|x - y\|$, $C\|p - q\|$ excludes the classical mechanics Hamiltonian $\tfrac12\|p\|^2 + V(x)$. This theorem removes it, at the price of stating uniqueness in the class of Lipschitz solutions, which is what the a priori estimates produce. It is the form in which Tran's Theorem 1.36 is used for most Hamiltonians.

## Proof idea

Existence is [[Cauchy-Existence-Perron-Lipschitz]], which never used the structure condition and gives a jointly Lipschitz solution. For comparison (1): a test function touching a function that is $\Lambda$-Lipschitz in $x$ has $x$-gradient of norm at most $\Lambda$ (a one-sided difference quotient bound). Approximate $H$ on $\mathbb{R}^d \times \{\|p\| \le \Lambda\}$ by the inf-convolution $H_k(x, p) = \inf_{\|q\| \le \Lambda,\, y}\,\{H(y, q) + k(\|x - y\| + \|p - q\|)\}$, which is globally $k$-Lipschitz in both variables (so has the structure condition), satisfies $H_k \le H$ on the ball, and $H_k \ge H - \delta$ there for $k$ large by uniform continuity and boundedness. Since the test gradients lie in the ball, $u$ is a subsolution of the $H_k$ equation, and $v + \delta t$ is a supersolution of it. The comparison principle [[Viscosity-Comparison-Cauchy]] for $H_k$ gives $u \le v + \delta t$ on $[0, T]$; let $\delta \to 0$. Uniqueness (2) is comparison in both directions on the slab $[0, t + 1]$ with $\Lambda$ the larger of the two space Lipschitz constants; the solutions are bounded and uniformly continuous on slabs because they are Lipschitz and the datum is bounded. (3) is existence plus (2).

## Fidelity

1. Tran (2021), Theorem 1.38 (lines 1911–1918) and Remark 1.37 (lines 1874–1909); the comparison between Lipschitz solutions transplants Remark 1.21, third item (lines 999–1017), to the Cauchy problem, see [[Static-Viscosity-Comparison-Lipschitz]] for the static case.
2. Differences from the book:
   - **The route departs from the book.** The book gets a priori bounds $\|u_t\|_\infty + \|Du\|_\infty \le C$ for the solution under the structure condition, replaces $H$ for $\|p\| \ge 2C$ by $\|p\|$ to get a Hamiltonian $\tilde H$ with the modulus condition, solves for $\tilde H$ (Theorem 1.36 under the modulus version, Remark 1.21 item 1), and notes that the solution then solves the $H$ equation, with uniqueness among Lipschitz solutions "by Remark 1.21". The Lean does not truncate: existence is given by Perron's method directly for $H$ (no structure condition used), and uniqueness uses a Lipschitz approximation of $H$ on the ball $\|p\| \le \Lambda$ by inf-convolution instead of the book's $\tilde H$, so the Lipschitz structure condition holds for the approximation and the existing comparison principle applies. This avoids the modulus version of the Cauchy comparison principle, which neither the book nor the library has (the library has the static modulus version, [[Static-Viscosity-Comparison-Modulus]]).
   - **Uniqueness class.** Theorem 1.38 says "has a unique viscosity solution $u$, which is Lipschitz in both space and time", without a class. Remark 1.37 concludes "the unique Lipschitz viscosity solution". The Lean proves uniqueness among viscosity solutions that are Lipschitz in space and time, with the datum as hypothesis. Uniqueness among all bounded uniformly continuous viscosity solutions is not proved: it would need every such solution to be Lipschitz, and the book's argument for that (Step 2 of Theorem 1.36, comparison under the structure condition) is not available without the structure condition. The book's text does not settle whether it claims this; it is recorded as an imprecision, not as a misprint. (The book's order of argument is also circular as printed: the a priori bound is cited "by the above proof", which uses the structure condition, before the structure condition is removed.)
   - The book's $\tilde H$ is specified only for $\|p\| \le C$ and $\|p\| \ge 2C$; the interpolation is not given. The Lean's approximation is explicit.
   - The hypotheses on $H$ are the book's `con:H-coercive`: $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$, i.e. bounded and uniformly continuous on $\mathbb{R}^d \times B(0, R)$ for every $R > 0$, and $\inf_x H \to +\infty$; boundedness is stated on closed balls and uniform continuity on open balls. $\|u_0\|_{C^1} < \infty$ is stated as $u_0$ bounded with bounded derivative.
   - The book's remark that "we only need $u_0 \in \mathrm{BUC} \cap \mathrm{Lip}$" is not formalized: here $u_0 \in C^1$.
   - The book's a.e. estimate $|u_t| + |Du| \le C$ is the Lipschitz bound here (Rademacher not formalized).
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \|p\|$ and $u_0 = 0$ (bounded, uniformly continuous, coercive); then $U = 0$ is Lipschitz and solves the problem, and a sub- or supersolution pair for (1) exists, for example $u = v = 0$. The infimum defining $H_k$ is of a set of reals bounded below by $-M$, over a nonempty index set, so it is a genuine infimum; the conclusions assert inequalities between functions or the equation, and fail if the sub/super hypotheses are dropped. Derivatives are those of the $C^1$ function $u_0$ and of test functions.
4. Misprints: row 6 of `paper_registry/misprints/Tran2021.md` (Theorems 1.36 and 1.38 carry the same label) concerns this item. No new misprint was found; the imprecisions above are not misprints.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyExistenceNoStructure`

**Lean:** `PDEBase.HamiltonJacobi.cauchy_comparison_of_lipschitz_solutions`, in `PDEBase.HamiltonJacobi.CauchyExistenceNoStructure`

```lean
PDEBase.HamiltonJacobi.cauchy_comparison_of_lipschitz_solutions {d : ℕ} {T Λ M : ℝ} (hT : 0 < T)
  (hΛ : 0 ≤ Λ) {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  (hH_bdd :
    ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ Λ → |H x p| ≤ M)
  (hH_uc : UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.closedBall 0 Λ))
  {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (hu_bdd : Bornology.IsBounded (u '' Set.Icc 0 T ×ˢ Set.univ))
  (hu_uc : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.univ))
  (hv_bdd : Bornology.IsBounded (v '' Set.Icc 0 T ×ˢ Set.univ))
  (hv_uc : UniformContinuousOn v (Set.Icc 0 T ×ˢ Set.univ))
  (hu_lip :
    ∀ (t : ℝ), 0 ≤ t → ∀ (x y : EuclideanSpace ℝ (Fin d)), |u (t, x) - u (t, y)| ≤ Λ * ‖x - y‖)
  (hv_lip :
    ∀ (t : ℝ), 0 ≤ t → ∀ (x y : EuclideanSpace ℝ (Fin d)), |v (t, x) - v (t, y)| ≤ Λ * ‖x - y‖)
  (hu_sub : PDEBase.HamiltonJacobi.IsViscositySubsolution (Set.Ioo 0 T) (fun x x_1 p => H x_1 p) u)
  (hv_sup :
    PDEBase.HamiltonJacobi.IsViscositySupersolution (Set.Ioo 0 T) (fun x x_1 p => H x_1 p) v)
  (hinit : ∀ (x : EuclideanSpace ℝ (Fin d)), u (0, x) ≤ v (0, x))
  (p : ℝ × EuclideanSpace ℝ (Fin d)) : p ∈ Set.Icc 0 T ×ˢ Set.univ → u p ≤ v p
```

**Proof record:** [[Cauchy-Existence-Uniqueness-No-Structure.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->
