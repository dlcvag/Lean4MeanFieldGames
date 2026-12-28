---
type: "theorem"
title: "Limits of monotone, local and consistent schemes are viscosity solutions"
summary: "If a locally finite, local, monotone scheme consistent with F(x, u, Du) = 0 in an open set U has solutions u_k of M_k u_k = 0, and u_k composed with projections pi_k onto the grids (fixing grid points, moving points by less than delta_k -> 0) converges locally uniformly to a continuous u, then u is a viscosity solution of F(x, u, Du) = 0 in U."
tags: ["numerics", "finite-differences", "viscosity-solutions"]
aliases: []
lean: ["NumericsBase.Schemes.monotoneScheme_limit_isStaticViscositySolution"]
challenge: "Challenges.NumericsBase.Schemes.MonotoneSchemes"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $U \subseteq \mathbb{R}^n$ be open, and let $F : \mathbb{R}^n \times \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$. Let $X_k \subseteq \mathbb{R}^n$ and operators $M_k$ ($k \in \mathbb{N}$) satisfy the conditions of [[Approximation-Scheme-Conditions]]: each $X_k$ is locally finite, and the scheme is local and monotone on $U$ and consistent with $F(x, u, Du) = 0$ on $U$. Let $\delta_k \to 0$ and let $\pi_k : \mathbb{R}^n \to \mathbb{R}^n$ satisfy, for every $k$,
$$
\pi_k(x) \in X_k \cap U \ \text{ and } \ \lvert \pi_k(x) - x \rvert < \delta_k \quad (x \in U), \qquad \text{every } z \in X_k \cap U \text{ is } \pi_k(x) \text{ for some } x \in U.
$$
Let $u_k : \mathbb{R}^n \to \mathbb{R}$ solve $M_k u_k(x) = 0$ for every $x \in X_k \cap U$, and let $u : \mathbb{R}^n \to \mathbb{R}$ be continuous on $U$ with $u_k \circ \pi_k \to u$ uniformly on every compact subset of $U$. Then $u$ is a [[Static-Viscosity-Solution|viscosity solution]] of $F(x, u(x), Du(x)) = 0$ in $U$.

## Why it matters

It is the convergence theorem of Barles and Souganidis in Tran's form: it reduces the convergence of a finite-difference scheme to checking locality, monotonicity and consistency, and the stability of the limit. The examples [[Upwind-Scheme-Monotone]], [[Lax-Friedrichs-Scheme-1D-Monotone]] and [[Lax-Friedrichs-Scheme-2D-Monotone]] check the monotonicity of three such schemes.

## Proof idea

As in the book, for the subsolution half: let $\varphi \in C^1$ touch $u$ from above at $y$ with a strict maximum, after adding $\lvert x - y \rvert^2$. Every grid point $z$ near $y$ is $\pi_k(x)$ for some $x \in U$ with $\lvert x - z \rvert < \delta_k$, so $u_k(z)$ is close to $u(x)$, by the locally uniform convergence of $u_k \circ \pi_k$, and $u(x)$ is close to $u(z)$, by the uniform continuity of $u$ on a compact neighbourhood of a closed ball about $y$ inside $U$. Hence $u_k \to u$ uniformly on the grid points near $y$, and the maxima $x_k$ of $u_k - \varphi$ over the finite set $X_k \cap \bar B(y, r)$ converge to $y$, and $s_k = u_k(x_k) - \varphi(x_k) \to 0$. Then $\varphi + s_k$ touches $u_k$ from above at $x_k$ near $x_k$; by locality and monotonicity $M_k(\varphi + s_k)(x_k) \le M_k u_k(x_k) = 0$, and consistency gives $F(y, \varphi(y), D\varphi(y)) \le 0$. The supersolution half is symmetric. The static viscosity solution is then recovered from the touching characterization of Fréchet differentials.

## Fidelity

1. Tran (2021), Theorem 3.16, label `thm:monotone approximation`, `chapter3-HJ.tex`, lines 861–867; proof lines 869–889. The conditions (3.27)–(3.30) at lines 823–851, the projection form (3.31) of the density condition at lines 855–859, and the setting at lines 810–821.
2. Differences from the book:
   - **Added hypothesis: the projections reach every grid point.** The book takes any maps $\pi_k : U \to X_k \cap U$ with $\sup_{x \in U} \lvert \pi_k(x) - x \rvert < \delta_k$. Here every point of $X_k \cap U$ must also be a value $\pi_k(x)$ with $x \in U$. The book's proof uses this without stating it when it locates the discrete maxima near $y$ (lines 874–878): the maxima are taken over the grid points, and the convergence of $u_k \circ \pi_k$ says nothing about $u_k$ at a grid point that $\pi_k$ does not reach. It is recorded as finding `TRAN-THM-3-16-PROJECTION-ONTO` in `paper_registry/Tran2021.toml`, of kind deviation, not as a misprint; the owner approved it on 11 December 2026. It replaces an earlier, stronger hypothesis that each $\pi_k$ fixes the grid points. Maps that fix the grid points reach all of them, so rounding to a nearest lattice point for $X_k = h_k \mathbb{Z}^n$ and $U = \mathbb{R}^n$ is covered. So is the shifted rounding for $n = 1$, $U = \mathbb{R}$, $h_k = 1/(k + 1)$, $X_k = h_k \mathbb{Z}$ and $\delta_k = 2 h_k$: the map $\pi_k(x) = h_k(\lfloor x / h_k \rfloor + 1)$ satisfies (3.31), fixes no grid point, and reaches each $j h_k$ as $\pi_k((j - 1) h_k)$. Maps that miss some grid point, which the book allows, are not covered, so this note proves less than the book's theorem.
   - The density condition (3.27) is not a separate hypothesis: the maps $\pi_k$ give it.
   - The book's $F$ is continuous; here no continuity of $F$ is assumed, which is more general.
   - The solution is the static notion [[Static-Viscosity-Solution]] (by Fréchet sub- and superdifferentials, relative to $U$), which for open $U$ and continuous $u$ is the book's test-function definition ([[Static-Viscosity-Test-Function-Equivalence]]).
   - The book's $u \in C(U)$ and $u_k \in \mathbb{R}^{X_k}$; here $u$ and $u_k$ are functions on $\mathbb{R}^n$, with $u$ continuous on $U$, and only their values on $U$ and on $X_k$ matter.
   - The notions of locality, monotonicity and consistency are those of [[Approximation-Scheme-Conditions]], with the differences recorded there. Consistency includes the openness of $U$, which is also the hypothesis $U$ open here.
3. Vacuity check: satisfiable, for example with $n = 1$, $U = \mathbb{R}$, $h_k = 1/(k + 1)$, $X_k = h_k \mathbb{Z}$, $\pi_k$ rounding to the nearest point of $X_k$ (ties down), $\delta_k = h_k$, $F(x, r, p) = r$, $M_k u = u$ and $u_k = u = 0$. Junk values: none enter; the gradient in the consistency condition is a genuine one on the open set $U$.
4. Misprints: row 27 of `paper_registry/misprints/Tran2021.md` (the codomain of $M_k$) concerns the setting; see [[Approximation-Scheme-Conditions]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.NumericsBase.Schemes.MonotoneSchemes`

**Lean:** `NumericsBase.Schemes.monotoneScheme_limit_isStaticViscositySolution`, in `NumericsBase.Schemes.MonotoneSchemes`

```lean
NumericsBase.Schemes.monotoneScheme_limit_isStaticViscositySolution {n : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
  {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {X : ℕ → Set (EuclideanSpace ℝ (Fin n))}
  {M : ℕ → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hfin : ∀ (k : ℕ), NumericsBase.Schemes.IsLocallyFiniteSet (X k))
  (hloc : NumericsBase.Schemes.IsLocalScheme U X M)
  (hmono : NumericsBase.Schemes.IsMonotoneScheme U X M)
  (hcons : NumericsBase.Schemes.IsConsistentScheme U F X M) {δ : ℕ → ℝ}
  (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
  {π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  (hπ : ∀ (k : ℕ), ∀ x ∈ U, π k x ∈ X k ∩ U ∧ dist (π k x) x < δ k)
  (hπ_onto : ∀ (k : ℕ), ∀ z ∈ X k ∩ U, ∃ x ∈ U, π k x = z) {uSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
  (hsol : ∀ (k : ℕ), ∀ x ∈ X k ∩ U, M k (uSeq k) x = 0) {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu : ContinuousOn u U)
  (hloc_unif :
    ∀ K ⊆ U,
      IsCompact K → ∀ ε > 0, ∀ᶠ (k : ℕ) in Filter.atTop, ∀ x ∈ K, |uSeq k (π k x) - u x| < ε) :
  PDEBase.HamiltonJacobi.IsStaticViscositySolution U F u
```

**Proof record:** [[Monotone-Scheme-Convergence.proof]]

## Lean dependencies

- [[Approximation-Scheme-Conditions]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->
