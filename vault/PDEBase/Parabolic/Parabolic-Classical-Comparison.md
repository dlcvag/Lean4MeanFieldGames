---
type: "theorem"
title: "Classical comparison principle for parabolic equations"
summary: "For a uniformly parabolic linear operator with c ≥ 0 on a bounded space-time cylinder, if u_t + Lu ≤ v_t + Lv in U_T and u ≤ v on the parabolic boundary Γ_T, then u ≤ v on the entire closure."
tags: ["pde", "parabolic", "maximum-principle", "comparison"]
aliases: []
lean: ["PDEBase.Parabolic.classical_comparison"]
challenge: "Challenges.PDEBase.Parabolic.WeakMaximumPrinciple"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 1$ be an integer, let $U \subset \mathbb{R}^n$ be a bounded, nonempty open set, let $T > 0$, set $U_T := U \times (0, T]$, and let
$$
\Gamma_T := (\bar{U} \times \{0\}) \cup (\partial U \times [0, T])
$$
be the parabolic boundary of $U_T$. Let $a^{ij}, b^i, c : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ ($1 \le i, j \le n$) be continuous on $U_T$, with $a^{ij}(x, t) = a^{ji}(x, t)$ and $c(x, t) \ge 0$ for all $(x, t) \in U_T$ and all $i, j$, and suppose there exists $\theta > 0$ such that
$$
\theta \sum_{i=1}^n \xi_i^2 \le \sum_{i,j=1}^n a^{ij}(x, t)\,\xi_i \xi_j
$$
for all $(x, t) \in U_T$ and all $\xi \in \mathbb{R}^n$.

Let $u, v : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ both be continuous on $\overline{U_T}$, with $x \mapsto u(x, t)$ and $x \mapsto v(x, t)$ in $C^2(U)$ for each $t \in (0, T]$, $t \mapsto u(x, t)$ and $t \mapsto v(x, t)$ in $C^1((0, T])$ for each $x \in U$, and all spatial first partial derivatives, spatial second partial derivatives, and within-domain time derivatives on $(0, T]$ of both $u$ and $v$ jointly continuous on $U_T$. Write
$$
(w_t + L w)(x, t) := w_t(x, t) - \sum_{i,j=1}^n a^{ij}(x, t)\,w_{x_i x_j}(x, t) + \sum_{i=1}^n b^i(x, t)\,w_{x_i}(x, t) + c(x, t)\,w(x, t).
$$
If $u_t + L u \le v_t + L v$ for all $(x, t) \in U_T$ and $u(p) \le v(p)$ for all $p \in \Gamma_T$, then $u(p) \le v(p)$ for all $p \in \overline{U_T}$.

## Why it matters

The comparison principle immediately gives uniqueness of classical solutions to initial-boundary value problems for linear parabolic equations and supplies barrier estimates by comparing solutions with explicit subsolutions and supersolutions.

## Proof idea

Set $w = u - v$. By linearity of the spatial Fréchet derivatives and within-domain time derivative, $w$ inherits the $C^2_1(U_T) \cap C(\overline{U_T})$ regularity of $u$ and $v$, satisfies $w_t + L w \le 0$ in $U_T$, and satisfies $w \le 0$ on $\Gamma_T$. Applying the subsolution bound of [[Parabolic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order]] to $w$ gives $w(p) \le \max(w(q), 0) = 0$ for all $p \in \overline{U_T}$, i.e., $u(p) \le v(p)$.

## Fidelity

This formalizes the immediate comparison corollary of Evans (2010), §7.1.4, Theorem 9, printed pp. 390–391 (cf. also the comparison step in the proof of Theorem 11 on p. 397). As in [[Parabolic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order]], $C^2_1(U_T)$ is spelled out explicitly via slicewise `ContDiffOn` and joint `ContinuousOn` of derivatives, `derivWithin ... (Ioc 0 T)` is used for $u_t$ and $v_t$, and `0 < n` and `U.Nonempty` are stated explicitly.

Vacuity check: the hypotheses are satisfiable (e.g., $n = 1$, $U = (0, 1)$, $T = 1$, $a^{11} \equiv 1$, $b^1 \equiv 0$, $c \equiv 0$, $\theta = 1$, $u \equiv 0$, $v \equiv 0$). Spatial `fderiv` and iterated `fderiv` are genuine classical derivatives on the open set `U`, and `derivWithin ... (Ioc 0 T)` is a genuine time derivative on `(0, T]`. No integrals or divisions appear in the statement, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.WeakMaximumPrinciple`

**Lean:** `PDEBase.Parabolic.classical_comparison`, in `PDEBase.Parabolic.WeakMaximumPrinciple`

```lean
PDEBase.Parabolic.classical_comparison {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
  (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) {T : ℝ} (hT : 0 < T)
  {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
  {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {θ : ℝ}
  (hθ : 0 < θ) (ha_cont : ∀ (i j : Fin n), ContinuousOn (fun p => a p i j) (U ×ˢ Set.Ioc 0 T))
  (hb_cont : ∀ (i : Fin n), ContinuousOn (fun p => b p i) (U ×ˢ Set.Ioc 0 T))
  (hc_cont : ContinuousOn c (U ×ˢ Set.Ioc 0 T))
  (hsymm : ∀ p ∈ U ×ˢ Set.Ioc 0 T, ∀ (i j : Fin n), a p i j = a p j i)
  (hpar :
    ∀ p ∈ U ×ˢ Set.Ioc 0 T, ∀ (ξ : Fin n → ℝ), θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a p i j * ξ i * ξ j)
  (hc_nonneg : ∀ p ∈ U ×ˢ Set.Ioc 0 T, 0 ≤ c p) {u v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
  (hux : ∀ t ∈ Set.Ioc 0 T, ContDiffOn ℝ 2 (fun x => u (x, t)) U)
  (hut : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => u (x, t)) (Set.Ioc 0 T))
  (hux_cont :
    ∀ (i : Fin n),
      ContinuousOn (fun p => (fderiv ℝ (fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1))
        (U ×ˢ Set.Ioc 0 T))
  (huxx_cont :
    ∀ (i j : Fin n),
      ContinuousOn
        (fun p =>
          ((fderiv ℝ (fderiv ℝ fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1))
            (EuclideanSpace.single j 1))
        (U ×ˢ Set.Ioc 0 T))
  (hut_cont :
    ContinuousOn (fun p => derivWithin (fun s => u (p.1, s)) (Set.Ioc 0 T) p.2) (U ×ˢ Set.Ioc 0 T))
  (huc : ContinuousOn u (closure (U ×ˢ Set.Ioc 0 T)))
  (hvx : ∀ t ∈ Set.Ioc 0 T, ContDiffOn ℝ 2 (fun x => v (x, t)) U)
  (hvt : ∀ x ∈ U, ContDiffOn ℝ 1 (fun t => v (x, t)) (Set.Ioc 0 T))
  (hvx_cont :
    ∀ (i : Fin n),
      ContinuousOn (fun p => (fderiv ℝ (fun y => v (y, p.2)) p.1) (EuclideanSpace.single i 1))
        (U ×ˢ Set.Ioc 0 T))
  (hvxx_cont :
    ∀ (i j : Fin n),
      ContinuousOn
        (fun p =>
          ((fderiv ℝ (fderiv ℝ fun y => v (y, p.2)) p.1) (EuclideanSpace.single i 1))
            (EuclideanSpace.single j 1))
        (U ×ˢ Set.Ioc 0 T))
  (hvt_cont :
    ContinuousOn (fun p => derivWithin (fun s => v (p.1, s)) (Set.Ioc 0 T) p.2) (U ×ˢ Set.Ioc 0 T))
  (hvc : ContinuousOn v (closure (U ×ˢ Set.Ioc 0 T)))
  (hpde :
    ∀ p ∈ U ×ˢ Set.Ioc 0 T,
      derivWithin (fun s => u (p.1, s)) (Set.Ioc 0 T) p.2 -
              ∑ i,
                ∑ j,
                  a p i j *
                    ((fderiv ℝ (fderiv ℝ fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1))
                      (EuclideanSpace.single j 1) +
            ∑ i, b p i * (fderiv ℝ (fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1) +
          c p * u p ≤
        derivWithin (fun s => v (p.1, s)) (Set.Ioc 0 T) p.2 -
              ∑ i,
                ∑ j,
                  a p i j *
                    ((fderiv ℝ (fderiv ℝ fun y => v (y, p.2)) p.1) (EuclideanSpace.single i 1))
                      (EuclideanSpace.single j 1) +
            ∑ i, b p i * (fderiv ℝ (fun y => v (y, p.2)) p.1) (EuclideanSpace.single i 1) +
          c p * v p)
  (hbd : ∀ p ∈ closure U ×ˢ {0} ∪ frontier U ×ˢ Set.Icc 0 T, u p ≤ v p)
  (p : EuclideanSpace ℝ (Fin n) × ℝ) : p ∈ closure (U ×ˢ Set.Ioc 0 T) → u p ≤ v p
```

**Proof record:** [[Parabolic-Classical-Comparison.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
