---
type: "theorem"
title: "Effective Hamiltonian of a radial Hamiltonian with m wells: recursive max-min formulas"
summary: "For H(p) = phi(|p|) with m wells, Hbar_m = max(Kbar_{m-1}, Phibar_{2m}, phi(s_2m) - min V) and Kbar_{m-1} = min(Hbar_{m-1}, Phibar_{2m-1}, phi(s_{2m-1}) - max V); both are even, and for a large potential Hbar_m = max(Phibar_{2m}, phi(s_2m) - min V) is quasiconvex."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_of_radialWells", "PDEBase.HamiltonJacobi.effectiveHamiltonian_neg_of_radialWells", "PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_of_radialWells_large_oscillation"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianRadialWells"
task: "TRAN-THM-4-35"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $\varphi$ be a [[Radial-Well-Profile|radial profile with $m$ wells]] at the points $s_0 < \dots < s_{2m}$, with monotone branches $\varphi_0, \dots, \varphi_{2m}$. Let $V$ be continuous and [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] with a minimum point $y_0$ and a maximum point $y_1$. Assume that $\varphi(\lvert p \rvert) - V$, $\varphi_{2m}(\lvert p \rvert) - V$ and $H_{m-1}(p) - V$, with $H_{m-1} = \max\{\varphi(\lvert p \rvert), \varphi_{2m-2}(\lvert p \rvert)\}$, are [[Periodic-Coercive-Hamiltonian|periodic coercive Hamiltonians]], with [[Effective-Hamiltonian|effective Hamiltonians]] $\overline{H}_m$, $\overline{\Phi}_{2m}$, $\overline{H}_{m-1}$. Let $k_{m-1} = \min\{\varphi, \varphi_{2m-1}\}$.

1. For every $p$ and every [[Cell-Constant|cell constant]] $k$ at $p$ of $k_{m-1}(\lvert q \rvert) - V$ and $c$ at $p$ of $\varphi_{2m-1}(\lvert q \rvert) - V$:
$$\overline{H}_m(p) = \max\{k, \overline{\Phi}_{2m}(p), \varphi(s_{2m}) - V(y_0)\}, \qquad k = \min\{\overline{H}_{m-1}(p), c, \varphi(s_{2m-1}) - V(y_1)\}.$$
2. $\overline{H}_m$ is even, and every cell constant of $k_{m-1}(\lvert q \rvert) - V$ at $p$ is one at $-p$.
3. (Remark 4.36 (ii).) If moreover $V(y_1) - V(y_0) \ge \varphi(s_{2m-1}) - \varphi(s_{2m})$, then $\overline{H}_m(p) = \max\{\overline{\Phi}_{2m}(p), \varphi(s_{2m}) - V(y_0)\}$ for every $p$, and $\overline{H}_m$ is level-set quasiconvex.

## Why it matters

It computes the effective Hamiltonian of any radial Hamiltonian of this shape from those of monotone, hence quasiconvex or quasiconcave, pieces, and shows that $\overline{H}_m$ is even although no convexity holds, which is far from obvious.

## Proof idea

Induction on $m$. For $m = 1$ the two formulas are Lemma 4.34 and Theorem 4.28 ([[Effective-Hamiltonian-Two-Wells]]). From $m$ to $m + 1$, the arguments of Lemma 4.34 give first the formula for $\overline{K}_m$ and then that for $\overline{H}_{m+1}$; the book notes that only $\overline{H}_{m} \ge \overline{K}_m$ is used, not a quasiconvexity of $\overline{H}_m$. Item 3 is Corollary 4.33 ([[Effective-Hamiltonian-Large-Oscillation]]) applied to $\varphi(\lvert p \rvert) - \varphi(s_{2m})$ with $U$ the ball of radius $s_{2m}$ and $H_1 = \varphi_{2m}(\lvert p \rvert) - \varphi(s_{2m})$.

## Fidelity

1. Tran (2021), Theorem 4.35 (`Maintheorem`), `chapter-periodic.tex`, statement lines 2090–2101, setting lines 2044–2088, proof lines 2108–2127, and Remark 4.36 (`rem:flat`), lines 2130–2152. From Qian, Tran and Yu, not in the bibliography.
2. Differences from the book: the book's $\overline{K}_{m-1}$ and $\overline{\Phi}_{2m-1}$ are effective Hamiltonians of Hamiltonians that tend to $-\infty$, which the library's effective Hamiltonian does not cover; they are cell constants here, and the statements hold for every cell constant (their existence and uniqueness, by reflection from Theorem 4.3, is planned by the packet TRAN-NONCONVEX-ONE-WELL). $\min V$ and $\max V$ are values at a minimum and a maximum point.
3. Remark 4.36: only item (ii) is stated. The book gives no proof for it beyond "according to Corollary 4.33". Item (i) says that the formulas hold "by approximation" under nonstrict monotonicity; it does not say which branches $\varphi_j$ are then allowed, so it is not a precise claim and is not stated.
4. Vacuity check: the hypotheses can be met for every $m \ge 1$ (piecewise linear profiles and branches, $V = 0$; for item 3 a $V$ with large oscillation, when $n \ge 1$). Since cell constants of the anti-coercive Hamiltonians exist, item 1 is not empty. For $n = 0$ the hypothesis of item 3 fails (a periodic $V$ on $\mathbb{R}^0$ is constant and $\varphi(s_{2m-1}) > \varphi(s_{2m})$), as it should, since the conclusion is false there. No derivative, integral or junk value appears.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianRadialWells`

**Lean:** `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_of_radialWells`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianRadialWells`

```lean
PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_of_radialWells {n m : ℕ} {s : ℕ → ℝ} {φ : ℝ → ℝ}
  {φs : ℕ → ℝ → ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
  (hφ : PDEBase.HamiltonJacobi.IsRadialWellProfile m s φ)
  (hφs : PDEBase.HamiltonJacobi.IsRadialWellBranches m s φ φs) (hV : Continuous V)
  (hVp : AnalysisBase.Domains.IsPeriodic V) {y₀ y₁ : EuclideanSpace ℝ (Fin n)}
  (hy₀ : ∀ (y : EuclideanSpace ℝ (Fin n)), V y₀ ≤ V y)
  (hy₁ : ∀ (y : EuclideanSpace ℝ (Fin n)), V y ≤ V y₁)
  (hHV : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian fun y q => φ ‖q‖ - V y)
  (hΦV : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian fun y q => φs (2 * m) ‖q‖ - V y)
  (hHm1V :
    PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian fun y q =>
      max (φ ‖q‖) (φs (2 * m - 2) ‖q‖) - V y)
  (p : EuclideanSpace ℝ (Fin n)) {k c : ℝ}
  (hk :
    PDEBase.HamiltonJacobi.IsCellConstant (fun y q => min (φ ‖q‖) (φs (2 * m - 1) ‖q‖) - V y) p k)
  (hc : PDEBase.HamiltonJacobi.IsCellConstant (fun y q => φs (2 * m - 1) ‖q‖ - V y) p c) :
  PDEBase.HamiltonJacobi.effectiveHamiltonian hHV p =
      max (max k (PDEBase.HamiltonJacobi.effectiveHamiltonian hΦV p)) (φ (s (2 * m)) - V y₀) ∧
    k = min (min (PDEBase.HamiltonJacobi.effectiveHamiltonian hHm1V p) c) (φ (s (2 * m - 1)) - V y₁)
```

**Proof record:** [[Effective-Hamiltonian-Radial-Wells.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Radial-Well-Profile]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
