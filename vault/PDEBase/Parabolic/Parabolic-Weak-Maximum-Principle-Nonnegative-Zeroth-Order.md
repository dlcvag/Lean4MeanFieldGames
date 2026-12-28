---
type: "theorem"
title: "Parabolic weak maximum principle with nonnegative zeroth-order coefficient"
summary: "For a uniformly parabolic linear operator with c ≥ 0 on a bounded space-time cylinder, a classical subsolution is bounded above by the maximum of u⁺ on the parabolic boundary, and a supersolution is bounded below by minus the maximum of u⁻."
tags: ["pde", "parabolic", "maximum-principle"]
aliases: []
lean: ["PDEBase.Parabolic.weak_maximum_principle_nonneg_zeroth_order"]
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

Let $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ be continuous on $\overline{U_T}$ such that $x \mapsto u(x, t)$ is $C^2$ on $U$ for each $t \in (0, T]$, $t \mapsto u(x, t)$ is $C^1$ on $(0, T]$ for each $x \in U$, and the spatial first partial derivatives $u_{x_i}$, spatial second partial derivatives $u_{x_i x_j}$, and within-domain time derivative $u_t$ on $(0, T]$ are jointly continuous on $U_T$. Write
$$
(u_t + L u)(x, t) := u_t(x, t) - \sum_{i,j=1}^n a^{ij}(x, t)\,u_{x_i x_j}(x, t) + \sum_{i=1}^n b^i(x, t)\,u_{x_i}(x, t) + c(x, t)\,u(x, t).
$$
Then:
1. If $u_t + L u \le 0$ throughout $U_T$, then there exists $q \in \Gamma_T$ such that $u(p) \le \max(u(q), 0)$ for every $p \in \overline{U_T}$, and
   $$
   \sup_{p \in \overline{U_T}} u(p) \le \sup_{p \in \Gamma_T} \max(u(p), 0).
   $$
2. If $u_t + L u \ge 0$ throughout $U_T$, then there exists $q \in \Gamma_T$ such that $-\max(-u(q), 0) \le u(p)$ for every $p \in \overline{U_T}$, and
   $$
   -\sup_{p \in \Gamma_T} \max(-u(p), 0) \le \inf_{p \in \overline{U_T}} u(p).
   $$

## Why it matters

This extends [[Parabolic-Weak-Maximum-Principle]] to operators with a nonnegative damping/discounting term $c(x, t) \ge 0$, where only positive maxima (or negative minima) are ruled out in the interior. It yields [[Parabolic-Classical-Comparison]] immediately by applying part 1 to the difference of two functions.

## Proof idea

For part 1, let $q \in \Gamma_T$ maximize $u$ on $\Gamma_T$ and set $M_q = \max(u(q), 0) \ge 0$. Suppose by contradiction that $u(p) > M_q$ at some $p \in \overline{U_T}$. Choose $\varepsilon = (u(p) - M_q) / (2(T + 1)) > 0$ and let $u_\varepsilon(x, t) = u(x, t) - \varepsilon t$ attain its maximum on $\overline{U_T}$ at $r = (x_0, t_0)$. Then $u(r) > M_q \ge 0$, so $r \notin \Gamma_T$, hence $r \in U_T$. At $r$, $c(r) u(r) \ge 0$ because $c \ge 0$ and $u(r) > 0$, the spatial operator term is nonnegative by the second-derivative test, and the within-domain time derivative of $u_\varepsilon$ is nonnegative, giving $u_t(r) + L u(r) \ge \varepsilon > 0$, a contradiction. Part 2 follows by applying part 1 to $-u$.

## Fidelity

This formalizes Evans (2010), §7.1.4, Theorem 9 (Weak maximum principle for $c \ge 0$), printed pp. 390–391. Differences from Evans's printed statement:
- As in [[Parabolic-Weak-Maximum-Principle]], $C^2_1(U_T)$ is expressed explicitly via slicewise `ContDiffOn` and joint `ContinuousOn` of the spatial partials and the within-domain time derivative `derivWithin ... (Ioc 0 T)`.
- Lean explicitly assumes `0 < n` and `U.Nonempty` so that $\overline{U_T}$ and $\Gamma_T$ are nonempty compact sets.
- Lean states both the existence of $q \in \Gamma_T$ witnessing the pointwise bound and the `sSup`/`sInf` inequality.
- Evans's Remark on p. 391 (handling arbitrary bounded $c$ via $e^{-\lambda t} u$) is not part of this theorem.

Vacuity check: the hypotheses are satisfiable (e.g., $n = 1$, $U = (0, 1)$, $T = 1$, $a^{11} \equiv 1$, $b^1 \equiv 0$, $c \equiv 1$, $\theta = 1$, $u \equiv 0$). Spatial `fderiv` and iterated `fderiv` are genuine classical derivatives on the open set `U`, and `derivWithin ... (Ioc 0 T)` is a genuine derivative on `(0, T]` with no default-zero behavior at $t = T$. No integrals or divisions appear in the statement, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.WeakMaximumPrinciple`

**Lean:** `PDEBase.Parabolic.weak_maximum_principle_nonneg_zeroth_order`, in `PDEBase.Parabolic.WeakMaximumPrinciple`

```lean
PDEBase.Parabolic.weak_maximum_principle_nonneg_zeroth_order {n : ℕ} (hn : 0 < n)
  {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
  (hUne : U.Nonempty) {T : ℝ} (hT : 0 < T) {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
  {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {θ : ℝ}
  (hθ : 0 < θ) (ha_cont : ∀ (i j : Fin n), ContinuousOn (fun p => a p i j) (U ×ˢ Set.Ioc 0 T))
  (hb_cont : ∀ (i : Fin n), ContinuousOn (fun p => b p i) (U ×ˢ Set.Ioc 0 T))
  (hc_cont : ContinuousOn c (U ×ˢ Set.Ioc 0 T))
  (hsymm : ∀ p ∈ U ×ˢ Set.Ioc 0 T, ∀ (i j : Fin n), a p i j = a p j i)
  (hpar :
    ∀ p ∈ U ×ˢ Set.Ioc 0 T, ∀ (ξ : Fin n → ℝ), θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a p i j * ξ i * ξ j)
  (hc_nonneg : ∀ p ∈ U ×ˢ Set.Ioc 0 T, 0 ≤ c p) {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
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
  (huc : ContinuousOn u (closure (U ×ˢ Set.Ioc 0 T))) :
  ((∀ p ∈ U ×ˢ Set.Ioc 0 T,
        derivWithin (fun s => u (p.1, s)) (Set.Ioc 0 T) p.2 -
                ∑ i,
                  ∑ j,
                    a p i j *
                      ((fderiv ℝ (fderiv ℝ fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1))
                        (EuclideanSpace.single j 1) +
              ∑ i, b p i * (fderiv ℝ (fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1) +
            c p * u p ≤
          0) →
      (∃ q ∈ closure U ×ˢ {0} ∪ frontier U ×ˢ Set.Icc 0 T,
          ∀ p ∈ closure (U ×ˢ Set.Ioc 0 T), u p ≤ max (u q) 0) ∧
        sSup (u '' closure (U ×ˢ Set.Ioc 0 T)) ≤
          sSup ((fun p => max (u p) 0) '' (closure U ×ˢ {0} ∪ frontier U ×ˢ Set.Icc 0 T))) ∧
    ((∀ p ∈ U ×ˢ Set.Ioc 0 T,
        0 ≤
          derivWithin (fun s => u (p.1, s)) (Set.Ioc 0 T) p.2 -
                ∑ i,
                  ∑ j,
                    a p i j *
                      ((fderiv ℝ (fderiv ℝ fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1))
                        (EuclideanSpace.single j 1) +
              ∑ i, b p i * (fderiv ℝ (fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1) +
            c p * u p) →
      (∃ q ∈ closure U ×ˢ {0} ∪ frontier U ×ˢ Set.Icc 0 T,
          ∀ p ∈ closure (U ×ˢ Set.Ioc 0 T), -max (-u q) 0 ≤ u p) ∧
        -sSup ((fun p => max (-u p) 0) '' (closure U ×ˢ {0} ∪ frontier U ×ˢ Set.Icc 0 T)) ≤
          sInf (u '' closure (U ×ˢ Set.Ioc 0 T)))
```

**Proof record:** [[Parabolic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
