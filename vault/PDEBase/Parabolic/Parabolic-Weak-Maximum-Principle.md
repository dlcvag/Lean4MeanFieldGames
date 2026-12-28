---
type: "theorem"
title: "Parabolic weak maximum principle"
summary: "A classical subsolution (resp. supersolution) of a uniformly parabolic linear equation with zero zeroth-order coefficient on a bounded space-time cylinder attains its maximum (resp. minimum) on the parabolic boundary."
tags: ["pde", "parabolic", "maximum-principle"]
aliases: []
lean: ["PDEBase.Parabolic.weak_maximum_principle"]
challenge: "Challenges.PDEBase.Parabolic.WeakMaximumPrinciple"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 1$ be an integer, let $U \subset \mathbb{R}^n$ be a bounded, nonempty open set, let $T > 0$, set $U_T := U \times (0, T]$, and let
$$
\Gamma_T := (\bar{U} \times \{0\}) \cup (\partial U \times [0, T])
$$
be the parabolic boundary of $U_T$. Let $a^{ij}, b^i : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ ($1 \le i, j \le n$) be continuous on $U_T$, with $a^{ij}(x, t) = a^{ji}(x, t)$ for all $(x, t) \in U_T$ and all $i, j$, and suppose there exists $\theta > 0$ such that
$$
\theta \sum_{i=1}^n \xi_i^2 \le \sum_{i,j=1}^n a^{ij}(x, t)\,\xi_i \xi_j
$$
for all $(x, t) \in U_T$ and all $\xi \in \mathbb{R}^n$.

Let $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ be continuous on $\overline{U_T}$ such that $x \mapsto u(x, t)$ is $C^2$ on $U$ for each $t \in (0, T]$, $t \mapsto u(x, t)$ is $C^1$ on $(0, T]$ for each $x \in U$, and the spatial first partial derivatives $u_{x_i}$, spatial second partial derivatives $u_{x_i x_j}$, and within-domain time derivative $u_t$ on $(0, T]$ are jointly continuous on $U_T$. Write
$$
(u_t + L u)(x, t) := u_t(x, t) - \sum_{i,j=1}^n a^{ij}(x, t)\,u_{x_i x_j}(x, t) + \sum_{i=1}^n b^i(x, t)\,u_{x_i}(x, t).
$$
Then:
1. If $u_t + L u \le 0$ throughout $U_T$, then there exists $q \in \Gamma_T$ such that $u(p) \le u(q)$ for every $p \in \overline{U_T}$, and
   $$
   \sup_{p \in \overline{U_T}} u(p) = \sup_{p \in \Gamma_T} u(p).
   $$
2. If $u_t + L u \ge 0$ throughout $U_T$, then there exists $q \in \Gamma_T$ such that $u(q) \le u(p)$ for every $p \in \overline{U_T}$, and
   $$
   \inf_{p \in \overline{U_T}} u(p) = \inf_{p \in \Gamma_T} u(p).
   $$

## Why it matters

This is the fundamental a priori bound for classical solutions of linear second-order parabolic equations without zeroth-order term, showing that extrema over a bounded space-time cylinder are controlled entirely by the initial and lateral boundary data. It is the $c = 0$ counterpart to [[Parabolic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order]].

## Proof idea

For part 1, suppose by contradiction that $u$ exceeds its maximum on the compact parabolic boundary $\Gamma_T$ at some point $p \in \overline{U_T}$. Perturb $u$ to $u_\varepsilon(x, t) = u(x, t) - \varepsilon t$ for a sufficiently small $\varepsilon > 0$ so that $u_\varepsilon$ attains its maximum on the compact closure $\overline{U_T}$ at an interior-or-top point $(x_0, t_0) \in U_T$. At $(x_0, t_0)$, the spatial slice has a local maximum, so $\nabla_x u(x_0, t_0) = 0$ and the spatial Hessian is negative semidefinite, forcing $-\sum_{i,j} a^{ij} u_{x_i x_j} \ge 0$ by symmetry and positive semidefiniteness of $a$. Along time, $(x_0, t_0)$ maximizes $s \mapsto u_\varepsilon(x_0, s)$ on $[0, T]$, so the within-domain derivative on $(0, T]$ satisfies $u_t(x_0, t_0) - \varepsilon \ge 0$, contradicting $u_t + L u \le 0$. Part 2 follows by applying part 1 to $-u$.

## Fidelity

This formalizes Evans (2010), §7.1.4, Theorem 8 (Weak maximum principle), printed pp. 389–390. Differences from Evans's printed statement:
- Evans writes $u \in C^2_1(U_T) \cap C(\bar{U}_T)$ (defined in Appendix A.3, p. 702); Lean spells this out via slicewise `ContDiffOn ℝ 2` in space, slicewise `ContDiffOn ℝ 1` in time on `(0, T]`, joint `ContinuousOn` of the spatial partials and within-domain time derivative on `U ×ˢ Ioc 0 T`, and `ContinuousOn u (closure (U ×ˢ Ioc 0 T))`.
- Lean explicitly includes `0 < n` and `U.Nonempty` so that $\overline{U_T}$ and $\Gamma_T$ are nonempty compact sets and `sSup`/`sInf` are genuine maxima/minima.
- Lean states both the existence of an extremizer $q \in \Gamma_T$ and the `sSup`/`sInf` equality.
- Note that the proof actually uses only positive semidefiniteness of $a$ (derived from uniform parabolicity `hθ`, `hpar`) and does not need `hn`, `ha_cont`, `hb_cont`, `hux_cont`, `huxx_cont`, or `hut_cont`, which are retained in the signature to match Evans's hypotheses faithfully.

Vacuity check: the hypotheses are satisfiable (e.g., $n = 1$, $U = (0, 1)$, $T = 1$, $a^{11} \equiv 1$, $b^1 \equiv 0$, $\theta = 1$, $u \equiv 0$). Because `U` is open, `ContDiffOn ℝ 2` on `U` implies two-sided `ContDiffAt ℝ 2` at every $x \in U$, so both `fderiv` and iterated `fderiv` are genuine classical spatial derivatives on $U_T$. Because `(0, T]` has unique derivatives (`uniqueDiffOn_Ioc`), `derivWithin (fun s => u (p.1, s)) (Ioc 0 T) p.2` is a genuine time derivative on $(0, T]$ (two-sided on $(0, T)$ and left-hand at $T$) and cannot default to zero at $t = T$. No integrals or divisions appear in the statement, and there are no project-defined terms in the signature requiring definition-note links.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.WeakMaximumPrinciple`

**Lean:** `PDEBase.Parabolic.weak_maximum_principle`, in `PDEBase.Parabolic.WeakMaximumPrinciple`

```lean
PDEBase.Parabolic.weak_maximum_principle {n : ℕ} (hn : 0 < n) {U : Set (EuclideanSpace ℝ (Fin n))}
  (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hUne : U.Nonempty) {T : ℝ} (hT : 0 < T)
  {a : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → Fin n → ℝ}
  {b : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℝ} {θ : ℝ} (hθ : 0 < θ)
  (ha_cont : ∀ (i j : Fin n), ContinuousOn (fun p => a p i j) (U ×ˢ Set.Ioc 0 T))
  (hb_cont : ∀ (i : Fin n), ContinuousOn (fun p => b p i) (U ×ˢ Set.Ioc 0 T))
  (hsymm : ∀ p ∈ U ×ˢ Set.Ioc 0 T, ∀ (i j : Fin n), a p i j = a p j i)
  (hpar :
    ∀ p ∈ U ×ˢ Set.Ioc 0 T, ∀ (ξ : Fin n → ℝ), θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a p i j * ξ i * ξ j)
  {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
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
            ∑ i, b p i * (fderiv ℝ (fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1) ≤
          0) →
      (∃ q ∈ closure U ×ˢ {0} ∪ frontier U ×ˢ Set.Icc 0 T,
          ∀ p ∈ closure (U ×ˢ Set.Ioc 0 T), u p ≤ u q) ∧
        sSup (u '' closure (U ×ˢ Set.Ioc 0 T)) =
          sSup (u '' (closure U ×ˢ {0} ∪ frontier U ×ˢ Set.Icc 0 T))) ∧
    ((∀ p ∈ U ×ˢ Set.Ioc 0 T,
        0 ≤
          derivWithin (fun s => u (p.1, s)) (Set.Ioc 0 T) p.2 -
              ∑ i,
                ∑ j,
                  a p i j *
                    ((fderiv ℝ (fderiv ℝ fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1))
                      (EuclideanSpace.single j 1) +
            ∑ i, b p i * (fderiv ℝ (fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1)) →
      (∃ q ∈ closure U ×ˢ {0} ∪ frontier U ×ˢ Set.Icc 0 T,
          ∀ p ∈ closure (U ×ˢ Set.Ioc 0 T), u q ≤ u p) ∧
        sInf (u '' closure (U ×ˢ Set.Ioc 0 T)) =
          sInf (u '' (closure U ×ˢ {0} ∪ frontier U ×ˢ Set.Icc 0 T)))
```

**Proof record:** [[Parabolic-Weak-Maximum-Principle.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
