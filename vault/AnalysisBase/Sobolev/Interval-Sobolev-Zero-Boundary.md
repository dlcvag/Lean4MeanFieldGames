---
type: "theorem"
title: "Characterization of $W_0^{1,p}(a, b)$ by vanishing endpoint values"
summary: "A $W^{1,p}(a, b)$ function ($1 \\le p < \\infty$) is a $W^{1,p}$-limit of $C_c^1(a, b)$ functions if and only if its continuous representative vanishes at $a$ and $b$."
tags: ["analysis", "sobolev-spaces", "boundary-values", "one-dimensional"]
aliases: []
lean: ["AnalysisBase.Sobolev.interval_sobolev_zero_boundary"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalCalculus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $a, b \in \mathbb{R}$ with $a < b$, and let $1 \le p < \infty$. Suppose $u, g \in L^p(a, b)$ satisfy
$$
\int_a^b u(x) \varphi'(x)\,dx = -\int_a^b g(x) \varphi(x)\,dx
$$
for every $\varphi \in C^1(\mathbb{R})$ with compact support contained in $(a, b)$, and let $\tilde{u} : \mathbb{R} \to \mathbb{R}$ be continuous on $[a, b]$ with $\tilde{u} = u$ almost everywhere on $(a, b)$. Then $\tilde{u}(a) = 0$ and $\tilde{u}(b) = 0$ if and only if there exists a sequence $(\varphi_n)_{n \in \mathbb{N}}$ of $C^1(\mathbb{R})$ functions with compact support contained in $(a, b)$ such that
$$
\Vert \varphi_n - u \Vert_{L^p(a, b)} \to 0
\qquad \text{and} \qquad
\Vert \varphi_n' - g \Vert_{L^p(a, b)} \to 0
$$
as $n \to \infty$.

## Why it matters

This theorem identifies the abstract closure $W_0^{1,p}(a, b)$ of $C_c^1(a, b)$ with the concrete subspace of $W^{1,p}(a, b)$ functions vanishing at the endpoints, which is the standard Dirichlet boundary condition for one-dimensional elliptic and parabolic boundary-value problems.

## Proof idea

For the reverse implication, convergence in $W^{1,p}(a, b)$ implies uniform convergence of continuous representatives on $[a, b]$ (via the fundamental theorem of calculus and Hölder's inequality), so $\varphi_n(a) = \varphi_n(b) = 0$ passes to $\tilde{u}(a) = \tilde{u}(b) = 0$. For the forward implication, approximate $g$ in $L^p(a, b)$ by continuous compactly supported functions with zero mean on $(a, b)$ (using $\int_a^b g = \tilde{u}(b) - \tilde{u}(a) = 0$) and integrate them from $a$ to obtain $C_c^1(a, b)$ primitives converging to $(u, g)$ in $W^{1,p}(a, b)$.

## Fidelity

This is Brezis (2011), Theorem 8.12, printed p. 217. Differences from the source:
- Brezis states the theorem for an arbitrary open interval $I \subseteq \mathbb{R}$ (with $u = 0$ on $\partial I$), whereas the Lean theorem is restricted to a bounded open interval $(a, b)$ with $\partial I = \{a, b\}$.
- Membership in $W_0^{1,p}(a, b)$ is stated directly via the existence of a sequence $\varphi_n \in C_c^1(a, b)$ converging to $(u, g)$ in the `eLpNorm` sense rather than through a separate subspace definition, and the continuous representative $\tilde{u}$ is passed as an explicit parameter.

Vacuity check: since $1 \le p < \infty$ (`hp : 1 ≤ p`, `hp_top : p ≠ ⊤`) and $(a, b)$ is bounded, `eLpNorm` on `volume.restrict (Set.Ioo a b)` is the genuine $L^p$ norm; every $\varphi_n$ is $C^1$ so `deriv (φ n)` is its genuine derivative; continuous representatives $\tilde{u}$ always exist for $W^{1,p}(a, b)$ functions.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalCalculus`

**Lean:** `AnalysisBase.Sobolev.interval_sobolev_zero_boundary`, in `AnalysisBase.Sobolev.IntervalCalculus`

```lean
AnalysisBase.Sobolev.interval_sobolev_zero_boundary {a b : ℝ} (hab : a < b) {p : ENNReal}
  (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {u g u_tilde : ℝ → ℝ}
  (hu : MeasureTheory.MemLp u p (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hg : MeasureTheory.MemLp g p (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hu_weak :
    ∀ (φ : ℝ → ℝ),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
            ∫ (x : ℝ) in a..b, u x * deriv φ x = -∫ (x : ℝ) in a..b, g x * φ x)
  (hu_cont : ContinuousOn u_tilde (Set.Icc a b))
  (hu_ae : u =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] u_tilde) :
  u_tilde a = 0 ∧ u_tilde b = 0 ↔
    ∃ φ,
      (∀ (n : ℕ), ContDiff ℝ 1 (φ n)) ∧
        (∀ (n : ℕ), HasCompactSupport (φ n)) ∧
          (∀ (n : ℕ), tsupport (φ n) ⊆ Set.Ioo a b) ∧
            Filter.Tendsto
                (fun n =>
                  MeasureTheory.eLpNorm (fun x => φ n x - u x) p
                    (MeasureTheory.volume.restrict (Set.Ioo a b)))
                Filter.atTop (nhds 0) ∧
              Filter.Tendsto
                (fun n =>
                  MeasureTheory.eLpNorm (fun x => deriv (φ n) x - g x) p
                    (MeasureTheory.volume.restrict (Set.Ioo a b)))
                Filter.atTop (nhds 0)
```

**Proof record:** [[Interval-Sobolev-Zero-Boundary.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
