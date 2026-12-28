---
type: "theorem"
title: "The Cauchy problem with bounded Lipschitz initial data"
summary: "Tran's remark after Theorem 1.38, that bounded Lipschitz initial data suffice: for a coercive Hamiltonian bounded and uniformly continuous on slabs of bounded momenta, and u0 bounded and Lipschitz, the Cauchy problem has a viscosity solution that is Lipschitz in space and time, with constants fixed by u0's Lipschitz constant K, the bound of |H| on momenta of norm at most K and a coercivity radius of H at that level, and it is the only such solution."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "project-lemma"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.exists_viscositySolution_cauchy_of_lipschitz_data", "PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_lipschitz_data"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: ""
authored_by: ["claude"]
---

## Statement

Throughout, $d \in \mathbb{N}$ and $H : \mathbb{R}^d \times (\mathbb{R}^d)^* \to \mathbb{R}$ is bounded on $\mathbb{R}^d \times \{\Vert p\Vert \le R\}$ for every $R$ and uniformly continuous on $\mathbb{R}^d \times \{\Vert p\Vert < R\}$ for every $R > 0$. No Lipschitz structure condition on $H$ is assumed. Let $u_0 : \mathbb{R}^d \to \mathbb{R}$ be bounded and $K$-Lipschitz, $K \ge 0$.

1. (Existence with given constants.) Let $C_0 \ge 0$ and $L \ge K$ be such that $\lvert H(x, p)\rvert \le C_0$ whenever $\Vert p\Vert \le K$, and $H(x, p) \ge C_0$ whenever $\Vert p\Vert \ge L$. Then there is $U$ with $U(0, \cdot) = u_0$, a [[Viscosity-Solution|viscosity solution]] of $\partial_t U + H(x, D_x U) = 0$ on $(0, \infty) \times \mathbb{R}^d$, with $\lvert U(t, x) - U(s, y)\rvert \le L\Vert x - y\Vert + C_0\lvert t - s\rvert$ for all $t, s \ge 0$ and $x, y$.
2. (Theorem 1.38 for Lipschitz data.) Suppose moreover that $H$ is coercive: for every $M$ there is $R$ with $H(x, p) \ge M$ whenever $\Vert p\Vert \ge R$. Then there is $U$ with $U(0, \cdot) = u_0$ that is bounded and uniformly continuous on $[0, T] \times \mathbb{R}^d$ for every $T > 0$, is a viscosity solution of $\partial_t U + H(x, D_x U) = 0$ on $(0, \infty) \times \mathbb{R}^d$, and is Lipschitz in space and time: $\lvert U(t, x) - U(s, y)\rvert \le L\Vert x - y\Vert + C\lvert t - s\rvert$ for some $L, C \ge 0$ and all $t, s \ge 0$. Every viscosity solution $V$ on $(0, \infty) \times \mathbb{R}^d$ with $V(0, \cdot) = u_0$ that is Lipschitz in space and time in the same sense equals $U$ on $[0, \infty) \times \mathbb{R}^d$.

## Why it matters

Tran's Theorem 1.38 is stated for $C^1$ data, followed by one sentence saying that bounded Lipschitz data suffice. Chapter 4 needs that sentence: the homogenization theorem starts from Lipschitz data, and the large-time problem from the datum $0$ for a Hamiltonian that is only continuous, coercive and periodic. This note supplies the sentence, and item 1 gives Lipschitz constants that depend only on $K$, on the bound $C_0$ of $\lvert H\rvert$ on $\{\Vert p\Vert \le K\}$, and on a radius $L \ge K$ beyond which $H \ge C_0$, uniformly in $x$; they do not depend on the size of $u_0$. They are therefore uniform in the oscillation parameter of homogenization as long as that bound and that coercivity radius are. The radius cannot be dropped: in dimension one, $u_0 = 0$ and $H_a(x, p) = a\lvert p\rvert + \min(1, \max(-1, x))$ agree on $\{p = 0\}$ for every $a > 0$, yet the solution's spatial Lipschitz constant is at least $2/a$. It removes the restriction to $C^1$ data recorded in [[Cauchy-Existence-Uniqueness-No-Structure]].

## Proof idea

(1) Mollify: $u_0^k = \rho_{\delta_k} * u_0$ is smooth, $K$-Lipschitz, so $\Vert Du_0^k\Vert \le K$ and $\lvert H(x, Du_0^k(x))\rvert \le C_0$, and $\lvert u_0^k - u_0\rvert \le K\delta_k$. [[Cauchy-Existence-Perron-Given-Constants]] gives solutions $U^k$, all with the same constants $(L, C_0)$. The comparison between Lipschitz solutions of [[Cauchy-Existence-Uniqueness-No-Structure]], applied to $U^k$ and $U^m$ shifted by constants, gives $\lvert U^k - U^m\rvert \le K(\delta_k + \delta_m)$, so $U^k$ converges uniformly on $[0, \infty) \times \mathbb{R}^d$; the limit keeps the Lipschitz bound and the datum $u_0$, and is a viscosity solution by stability under locally uniform limits ([[Viscosity-Solution-Stability]]). (2) Take $C_0 = \max(0, \sup_{\Vert p\Vert \le K}\lvert H\rvert)$ and $L$ at least $K$ and the coercivity radius for $C_0$; apply (1). Boundedness and uniform continuity on slabs follow from the Lipschitz bound and the bounded datum, and uniqueness is the uniqueness among Lipschitz solutions of [[Cauchy-Existence-Uniqueness-No-Structure]].

## Fidelity

1. Tran (2021), Theorem 1.38 (`chapter1-HJ.tex`, lines 1911–1918) and the sentence after it, "we only need to require that $u_0 \in \mathrm{BUC}(\mathbb{R}^n) \cap \mathrm{Lip}(\mathbb{R}^n)$" (line 1919), with Remark 1.37 (lines 1874–1909). The book gives no proof of that sentence; the mollification argument is the project's.
2. Differences from the book:
   - **Uniqueness class.** As in [[Cauchy-Existence-Uniqueness-No-Structure]], uniqueness is proved among viscosity solutions that are Lipschitz in space and time, which is Remark 1.37's "unique Lipschitz viscosity solution"; uniqueness among all bounded uniformly continuous solutions, which Theorem 1.38's wording may claim, is not proved.
   - **Item 1 has no printed source; it is a project lemma**, which is why the note carries the tag `project-lemma`. The book states nothing like it: it drops global coercivity and keeps only coercivity at the level $C_0$, and states the constants $(L, C_0)$ of the solution. Item 2 is the book's sentence. Item 2 does not record that $L$ and $C$ depend only on $K$, on the bound of $H$ on $\{\Vert p\Vert \le K\}$ and on a coercivity radius at that level; item 1 does.
   - **Hypotheses on $H$** are the book's `con:H-coercive`: $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for every $R$, stated as boundedness on closed balls of momenta and uniform continuity on open balls; coercivity is uniform in $x$. $u_0 \in \mathrm{BUC} \cap \mathrm{Lip}$ is stated as bounded and $K$-Lipschitz (Lipschitz implies uniformly continuous).
   - The a.e. estimate $\lvert u_t\rvert + \lvert Du\rvert \le C$ of Theorem 1.38 is the Lipschitz bound here (Rademacher's theorem is not used).
   - The book's $u(x, t)$ is $U(t, x)$; $p$ is a continuous linear functional; the viscosity definition is the one of [[Viscosity-Solution]] on the open half-line $(0, \infty)$.
3. Vacuity check: the hypotheses are satisfiable and the conclusions non-trivial. For $H(x, p) = \Vert p\Vert$ and $u_0(x) = \min(1, \max(-1, x_1))$ (bounded, $1$-Lipschitz), with $K = 1$, $C_0 = 1$, $L = 1$, all hypotheses of both items hold, and $u_0$ is not $C^1$, so the earlier theorem does not apply. The conclusions assert the equation, the initial value and the bounds; the uniqueness clause quantifies over a nonempty class, since it contains $U$. No derivative, integral or division appears in the statement.
4. Misprints: row 6 of `paper_registry/misprints/Tran2021.md` (the estimate displays of Theorems 1.36 and 1.38 carry the same equation label) concerns this item. No new misprint.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData`

**Lean:** `PDEBase.HamiltonJacobi.exists_viscositySolution_cauchy_of_lipschitz_data`, in `PDEBase.HamiltonJacobi.CauchyExistenceLipschitzData`

```lean
PDEBase.HamiltonJacobi.exists_viscositySolution_cauchy_of_lipschitz_data {d : ℕ}
  {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
  (hH_bdd :
    ∀ (R : ℝ),
      ∃ M,
        ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
          ‖p‖ ≤ R → |H x p| ≤ M)
  (hH_buc :
    ∀ (R : ℝ), 0 < R → UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
  {K : NNReal} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  (hu₀_bdd : ∃ M, ∀ (x : EuclideanSpace ℝ (Fin d)), |u₀ x| ≤ M) (hu₀_lip : LipschitzWith K u₀)
  {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hKL : ↑K ≤ L)
  (hH_K :
    ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      ‖p‖ ≤ ↑K → |H x p| ≤ C₀)
  (hLcoer :
    ∀ (x : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), L ≤ ‖p‖ → C₀ ≤ H x p) :
  ∃ U,
    (∀ (x : EuclideanSpace ℝ (Fin d)), U (0, x) = u₀ x) ∧
      PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0) (fun x x_1 p => H x_1 p) U ∧
        ∀ (t : ℝ),
          0 ≤ t →
            ∀ (s : ℝ),
              0 ≤ s →
                ∀ (x y : EuclideanSpace ℝ (Fin d)),
                  |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C₀ * |t - s|
```

**Proof record:** [[Cauchy-Existence-Uniqueness-Lipschitz-Data.proof]]

## Lean dependencies

- [[Viscosity-Solution]]
<!-- generated:end -->
