---
type: "theorem"
title: "Product rule and integration by parts in $W^{1,p}(a, b)$"
summary: "On a bounded interval $(a, b)$, the product of two $W^{1,p}(a, b)$ functions lies in $W^{1,p}(a, b)$ with weak derivative $u'v + uv'$, and satisfies integration by parts via their continuous representatives."
tags: ["analysis", "sobolev-spaces", "weak-derivative", "one-dimensional"]
aliases: []
lean: ["AnalysisBase.Sobolev.interval_sobolev_product_rule"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalCalculus"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $a, b \in \mathbb{R}$ with $a < b$, and let $1 \le p \le \infty$. Suppose $u, g, v, h \in L^p(a, b)$ satisfy
$$
\int_a^b u(x) \varphi'(x)\,dx = -\int_a^b g(x) \varphi(x)\,dx
\quad \text{and} \quad
\int_a^b v(x) \varphi'(x)\,dx = -\int_a^b h(x) \varphi(x)\,dx
$$
for every $\varphi \in C^1(\mathbb{R})$ with compact support contained in $(a, b)$. Then:

1. $u v \in L^p(a, b)$ and $g v + u h \in L^p(a, b)$.
2. For every $\varphi \in C^1(\mathbb{R})$ with compact support contained in $(a, b)$,
   $$
   \int_a^b u(x) v(x) \varphi'(x)\,dx = -\int_a^b \bigl(g(x) v(x) + u(x) h(x)\bigr) \varphi(x)\,dx.
   $$
3. For any functions $\tilde{u}, \tilde{v} : \mathbb{R} \to \mathbb{R}$ that are continuous on $[a, b]$ and agree almost everywhere with $u, v$ on $(a, b)$, and for all $x, y \in [a, b]$,
   $$
   \int_y^x g(t) v(t)\,dt = \tilde{u}(x) \tilde{v}(x) - \tilde{u}(y) \tilde{v}(y) - \int_y^x u(t) h(t)\,dt.
   $$

## Why it matters

The Sobolev product rule and integration by parts formula are essential for testing one-dimensional PDEs against Sobolev functions, deriving energy estimates, and passing boundary terms to the endpoints of an interval.

## Proof idea

Replace $u$ and $v$ by their absolutely continuous representatives $U, V$ on $[a, b]$ (from the fundamental theorem of calculus for $W^{1,1}(a, b)$). Boundedness of $U$ and $V$ on $[a, b]$ yields $u v \in L^p(a, b)$ and $g v + u h \in L^p(a, b)$. The product $U V$ is absolutely continuous with derivative $g V + U h$ almost everywhere, which gives integration by parts on every subinterval $[y, x] \subseteq [a, b]$ and the weak-derivative identity against every test function $\varphi \in C_c^1(a, b)$.

## Fidelity

This is Brezis (2011), Corollary 8.10, printed p. 215. Differences from the source:
- Brezis states the result for an arbitrary open interval $I \subseteq \mathbb{R}$ (bounded or unbounded), whereas the Lean theorem is restricted to a bounded open interval $(a, b)$ with $a < b$.
- Weak derivatives are stated directly via `MemLp` and test functions $\varphi \in C_c^1(a, b)$ (`ContDiff ℝ 1 φ`, `HasCompactSupport φ`, `tsupport φ ⊆ Set.Ioo a b`) rather than through a bundled $W^{1,p}$ type, and the integration by parts formula quantifies over any continuous representatives `u_tilde, v_tilde` on $[a, b]$.

Vacuity check: since $a < b$, $(a, b)$ has finite positive measure, so $u, g, v, h \in L^p(a, b)$ with $1 \le p \le \infty$ implies integrability on $(a, b)$; every test function $\varphi$ is $C^1$ with compact support, so `deriv φ` is the genuine derivative and all integrals in the hypotheses and conclusions are over integrable functions; continuous representatives $\tilde{u}, \tilde{v}$ always exist for $W^{1,p}(a, b)$ functions.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalCalculus`

**Lean:** `AnalysisBase.Sobolev.interval_sobolev_product_rule`, in `AnalysisBase.Sobolev.IntervalCalculus`

```lean
AnalysisBase.Sobolev.interval_sobolev_product_rule {a b : ℝ} (hab : a < b) {p : ENNReal}
  (hp : 1 ≤ p) {u g v h : ℝ → ℝ}
  (hu : MeasureTheory.MemLp u p (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hg : MeasureTheory.MemLp g p (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hu_weak :
    ∀ (φ : ℝ → ℝ),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
            ∫ (x : ℝ) in a..b, u x * deriv φ x = -∫ (x : ℝ) in a..b, g x * φ x)
  (hv : MeasureTheory.MemLp v p (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hh : MeasureTheory.MemLp h p (MeasureTheory.volume.restrict (Set.Ioo a b)))
  (hv_weak :
    ∀ (φ : ℝ → ℝ),
      ContDiff ℝ 1 φ →
        HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
            ∫ (x : ℝ) in a..b, v x * deriv φ x = -∫ (x : ℝ) in a..b, h x * φ x) :
  MeasureTheory.MemLp (fun x => u x * v x) p (MeasureTheory.volume.restrict (Set.Ioo a b)) ∧
    MeasureTheory.MemLp (fun x => g x * v x + u x * h x) p
        (MeasureTheory.volume.restrict (Set.Ioo a b)) ∧
      (∀ (φ : ℝ → ℝ),
          ContDiff ℝ 1 φ →
            HasCompactSupport φ →
              tsupport φ ⊆ Set.Ioo a b →
                ∫ (x : ℝ) in a..b, u x * v x * deriv φ x =
                  -∫ (x : ℝ) in a..b, (g x * v x + u x * h x) * φ x) ∧
        ∀ (u_tilde v_tilde : ℝ → ℝ),
          ContinuousOn u_tilde (Set.Icc a b) →
            u =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] u_tilde →
              ContinuousOn v_tilde (Set.Icc a b) →
                v =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] v_tilde →
                  ∀ x ∈ Set.Icc a b,
                    ∀ y ∈ Set.Icc a b,
                      ∫ (t : ℝ) in y..x, g t * v t =
                        u_tilde x * v_tilde x - u_tilde y * v_tilde y - ∫ (t : ℝ) in y..x, u t * h t
```

**Proof record:** [[Interval-Sobolev-Product-Rule.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
