---
type: "theorem"
title: "Effective Hamiltonian of a radial Hamiltonian with two wells"
summary: "For H(p) = phi(|p|) with two wells and min V = 0, Hbar = max(0, Hbar_1, Kbar) = max(0, Hbar_1, min(Hbar_2, Hbar_3, phi(1) - max V)), and Hbar and Kbar are even."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_min_of_radial_twoWells", "PDEBase.HamiltonJacobi.effectiveHamiltonian_neg_of_radial_twoWells"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianTwoWells"
task: "TRAN-LEM-4-34"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $\varphi, \varphi_1, \varphi_2, \varphi_3 : \mathbb{R} \to \mathbb{R}$ be continuous on $[0, \infty)$, with

1. $\varphi(0) > 0$, $\varphi(2) = 0$, $\varphi(r) \to \infty$ as $r \to \infty$, $\varphi$ strictly increasing on $[0, 1]$ and on $[2, \infty)$ and strictly decreasing on $[1, 2]$;
2. $\varphi_1 = \varphi$ on $[2, \infty)$, strictly increasing on $[0, 2]$;
3. $\varphi_2 = \varphi$ on $[1, 2]$, strictly decreasing on $[0, 1]$ and on $[2, \infty)$, $\varphi_2(r) \to -\infty$;
4. $\varphi_3 = \varphi$ on $[0, 1]$, strictly increasing on $[1, \infty)$, and $\varphi_3 > \varphi$ on $(1, \infty)$.

Let $V$ be continuous and [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] with $\min V = V(y_0) = 0$ and $\max V = V(y_1)$. Assume that $\varphi(\lvert p \rvert) - V(y)$, $\varphi_1(\lvert p \rvert) - V(y)$ and $\varphi_3(\lvert p \rvert) - V(y)$ are [[Periodic-Coercive-Hamiltonian|periodic coercive Hamiltonians]], with [[Effective-Hamiltonian|effective Hamiltonians]] $\overline{H}$, $\overline{H}_1$, $\overline{H}_3$. Let $K(p) = \min\{\varphi_2(\lvert p \rvert), \varphi_3(\lvert p \rvert)\}$. Let $p \in \mathbb{R}^n$, let $c_2$ be a [[Cell-Constant|cell constant]] at $p$ of $\varphi_2(\lvert q \rvert) - V(y)$ and $k$ a cell constant at $p$ of $K(q) - V(y)$. Then

1. $\overline{H}(p) = \max\{0, \overline{H}_1(p), k\}$;
2. $\overline{H}(p) = \max\{0, \overline{H}_1(p), \min\{c_2, \overline{H}_3(p), \varphi(1) - V(y_1)\}\}$;
3. $\overline{H}$ is even, and $\overline{K}$ is even: every cell constant of $K(q) - V(y)$ at $p$ is one at $-p$.

## Why it matters

It is the first step beyond one well, and the base case of the induction for any number of wells ([[Effective-Hamiltonian-Radial-Wells]]). The effective Hamiltonian is assembled from those of monotone pieces by maxima and minima.

## Proof idea

The book first gets $\overline{K} = \min\{c_2, \overline{H}_3, \varphi(1) - \max V\}$ from the one-well formula applied to $-K(-p)$, and $\overline{K} = \min\{\overline{\tilde H}_2, \overline{H}_3\}$ with $\tilde\varphi_2 = \min\{\varphi_2, \varphi(1)\}$; so item 2 follows from item 1. For item 1, $0 \le \overline{H}$ and $\overline{H}_1, \overline{K} \le \overline{H}$ give one inequality. For the other: where $\overline{H}_1(p)$ is the largest, the quasiconvexity of $\varphi_1(\lvert p \rvert)$ gives $\overline{H}_1(p) \ge \overline{H}(p)$ as in Theorem 4.28. Where $\overline{K}(p)$ is the largest, Theorem 4.28 does not apply, since $K$ is neither quasiconvex nor quasiconcave (for instance $K$ equals $\varphi$ at radii $0$ and $1$, with $\varphi(0) < \varphi(1)$, so its superlevel sets are not convex): the book splits into the case $\overline{K} = \overline{\tilde H}_2$, where a corrector of the quasiconcave $\tilde H_2$ is a subsolution for $H$, and the case $\overline{K} = \overline{H}_3$, where $\varphi_3 \ge \varphi$ gives $\overline{H}_3 \ge \overline{H}$ (only this inequality is used, not quasiconvexity of $\overline{H}_3$). Where both are negative, $\overline{H}(p) = 0$ follows by continuity in the size $\sigma$ of the potential $\sigma V$. Evenness follows from the formulas, since each piece is even.

## Fidelity

1. Tran (2021), Lemma 4.34 (`thm:rep2`), `chapter-periodic.tex`, statement lines 1882–1904, conditions `eq: H bar nonconvex radial 1` and `2`, lines 1819–1840, proof lines 1912–2030. From Qian, Tran and Yu, not in the bibliography.
2. Differences from the book: the book writes the monotonicity on intervals that are partly open; with continuity on $[0, \infty)$ the closed intervals say the same. $\varphi_2(\lvert p \rvert) - V$ and $K - V$ tend to $-\infty$, so they are not coercive and the library's effective Hamiltonian does not apply; the book's $\overline{H}_2$ and $\overline{K}$ are their cell constants, and the statements hold for every cell constant. Their existence and uniqueness, by reflection from Theorem 4.3, is a lemma of the packet TRAN-NONCONVEX-ONE-WELL. The coercivity of the three coercive separable Hamiltonians is a hypothesis, as the book's "effective Hamiltonian corresponding to" presupposes.
3. Vacuity check: the hypotheses can be met (piecewise linear profiles, and $V = 0$). Since cell constants of $\varphi_2(\lvert q \rvert) - V$ and $K - V$ exist, the statements "for every cell constant" are not empty. No derivative, integral or junk value appears ($\max V$ and $\min V$ are values at extremal points).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianTwoWells`

**Lean:** `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_min_of_radial_twoWells`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianTwoWells`

```lean
PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_min_of_radial_twoWells {n : ℕ}
  {φ φ₁ φ₂ φ₃ : ℝ → ℝ} {V : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ (Set.Ici 0))
  (hφ0 : 0 < φ 0) (hφ2 : φ 2 = 0) (hφ_lim : Filter.Tendsto φ Filter.atTop Filter.atTop)
  (hφ_mono₁ : StrictMonoOn φ (Set.Icc 0 1)) (hφ_mono₂ : StrictMonoOn φ (Set.Ici 2))
  (hφ_anti : StrictAntiOn φ (Set.Icc 1 2)) (hφ₁ : ContinuousOn φ₁ (Set.Ici 0))
  (hφ₁_eq : Set.EqOn φ₁ φ (Set.Ici 2)) (hφ₁_mono : StrictMonoOn φ₁ (Set.Icc 0 2))
  (hφ₂ : ContinuousOn φ₂ (Set.Ici 0)) (hφ₂_eq : Set.EqOn φ₂ φ (Set.Icc 1 2))
  (hφ₂_anti₁ : StrictAntiOn φ₂ (Set.Icc 0 1)) (hφ₂_anti₂ : StrictAntiOn φ₂ (Set.Ici 2))
  (hφ₂_lim : Filter.Tendsto φ₂ Filter.atTop Filter.atBot) (hφ₃ : ContinuousOn φ₃ (Set.Ici 0))
  (hφ₃_eq : Set.EqOn φ₃ φ (Set.Icc 0 1)) (hφ₃_mono : StrictMonoOn φ₃ (Set.Ici 1))
  (hφ₃_gt : ∀ (r : ℝ), 1 < r → φ r < φ₃ r) (hV : Continuous V)
  (hVp : AnalysisBase.Domains.IsPeriodic V) (hVnn : ∀ (y : EuclideanSpace ℝ (Fin n)), 0 ≤ V y)
  {y₀ y₁ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0)
  (hy₁ : ∀ (y : EuclideanSpace ℝ (Fin n)), V y ≤ V y₁)
  (hHV : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian fun y q => φ ‖q‖ - V y)
  (hH₁V : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian fun y q => φ₁ ‖q‖ - V y)
  (hH₃V : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian fun y q => φ₃ ‖q‖ - V y)
  (p : EuclideanSpace ℝ (Fin n)) {c₂ k : ℝ}
  (hc₂ : PDEBase.HamiltonJacobi.IsCellConstant (fun y q => φ₂ ‖q‖ - V y) p c₂)
  (hk : PDEBase.HamiltonJacobi.IsCellConstant (fun y q => min (φ₂ ‖q‖) (φ₃ ‖q‖) - V y) p k) :
  PDEBase.HamiltonJacobi.effectiveHamiltonian hHV p =
      max 0 (max (PDEBase.HamiltonJacobi.effectiveHamiltonian hH₁V p) k) ∧
    PDEBase.HamiltonJacobi.effectiveHamiltonian hHV p =
      max 0
        (max (PDEBase.HamiltonJacobi.effectiveHamiltonian hH₁V p)
          (min (min c₂ (PDEBase.HamiltonJacobi.effectiveHamiltonian hH₃V p)) (φ 1 - V y₁)))
```

**Proof record:** [[Effective-Hamiltonian-Two-Wells.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->
