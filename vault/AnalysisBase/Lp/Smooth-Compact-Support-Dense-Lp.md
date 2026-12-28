---
type: "theorem"
title: "Density of $C_c^\\infty(\\Omega)$ in $L^p(\\Omega)$"
summary: "For any open set $\\Omega \\subseteq \\mathbb{R}^d$ and $1 \\le p < \\infty$, smooth compactly supported functions with support in $\\Omega$ are dense in $L^p(\\Omega)$."
tags: ["analysis", "lp-spaces", "density", "mollification"]
aliases: []
lean: ["AnalysisBase.Lp.smooth_compact_support_dense_lp"]
challenge: "Challenges.AnalysisBase.Lp.Mollification"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $d \in \mathbb{N}$, let $1 \le p < \infty$, and let $\Omega \subseteq \mathbb{R}^d$ be an open set. For every $f \in L^p(\Omega)$ and every $\varepsilon > 0$, there exists $g : \mathbb{R}^d \to \mathbb{R}$ such that:

1. $g \in C^\infty(\mathbb{R}^d)$;
2. $g$ has compact support with $\operatorname{tsupport}(g) \subseteq \Omega$;
3. $g \in L^p(\Omega)$;
4. $\Vert f - g \Vert_{L^p(\Omega)} < \varepsilon$.

## Why it matters

Density of $C_c^\infty(\Omega)$ in $L^p(\Omega)$ is used throughout PDE theory to reduce identities, inequalities, and duality pairings on $L^p(\Omega)$ to smooth compactly supported test functions.

## Proof idea

Use `MemLp.induction_dense` to reduce to indicator functions of finite-measure measurable sets $t \subseteq \Omega$. Approximate $t$ from inside by a compact set $K \subseteq t \subseteq \Omega$ using inner regularity of Lebesgue measure, then mollify $\mathbf{1}_K$ with a smooth bump mollifier of radius smaller than the distance from $K$ to $\Omega^c$ so that the mollification lies in $C_c^\infty(\Omega)$ and is close to $\mathbf{1}_K$ in $L^p(\Omega)$.

## Fidelity

This is Brezis (2011), Chapter 4, Section 4.4, Corollary 4.23, printed p. 109. The Lean statement matches Brezis in full generality for any open set $\Omega \subseteq \mathbb{R}^d$ and $1 \le p < \infty$, spelling out $g \in C_c^\infty(\Omega)$ via `ContDiff ℝ (⊤ : ℕ∞) g`, `HasCompactSupport g`, and `tsupport g ⊆ Ω`.

Endpoint: $p = \infty$ is left out, as in Brezis, because the statement is false there. Take $d = 1$, $\Omega = (0, 1)$ and $f \equiv 1$. Every $g \in C_c^\infty((0,1))$ has support at positive distance from $0$, so $g = 0$ on an interval $(0, \delta)$ of positive measure, and $\Vert f - g \Vert_{L^\infty(\Omega)} \ge 1$. No $g$ is within $\varepsilon = 1/2$ of $f$, although $f$ is smooth and bounded. (The closure of $C_c^\infty(\Omega)$ in $L^\infty(\Omega)$ is contained in the continuous functions that vanish at the boundary of $\Omega$.)

Vacuity check: since $1 \le p < \infty$ (`hp_one : 1 ≤ p`, `hp_top : p ≠ ∞`) and $\varepsilon > 0$, `ENNReal.ofReal ε` is strictly positive and finite, and `eLpNorm` on `volume.restrict Ω` is the genuine $L^p(\Omega)$ seminorm; the statement holds non-vacuously for every open $\Omega$ (including $\Omega = \emptyset$, where $g = 0$ works).

## References

- [@brezisFunctionalAnalysisSobolev2010, Corollary 4.23, p. 109] exact: Brezis states that $C_c^\infty(\Omega)$ is dense in $L^p(\Omega)$ for $1 \le p < \infty$ and open $\Omega \subset \mathbb{R}^N$. Here the approximant is a function on $\mathbb{R}^d$ with compact support in $\Omega$ and the measure is Lebesgue measure. Anchor: "is dense in".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Mollification`

**Lean:** `AnalysisBase.Lp.smooth_compact_support_dense_lp`, in `AnalysisBase.Lp.Mollification`

```lean
AnalysisBase.Lp.smooth_compact_support_dense_lp {d : ℕ} {p : ENNReal} (hp_one : 1 ≤ p)
  (hp_top : p ≠ ⊤) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
  {f : EuclideanSpace ℝ (Fin d) → ℝ}
  (hf : MeasureTheory.MemLp f p (MeasureTheory.volume.restrict Ω)) {ε : ℝ} (hε : 0 < ε) :
  ∃ g,
    ContDiff ℝ (↑⊤) g ∧
      HasCompactSupport g ∧
        tsupport g ⊆ Ω ∧
          MeasureTheory.MemLp g p (MeasureTheory.volume.restrict Ω) ∧
            MeasureTheory.eLpNorm (fun x => f x - g x) p (MeasureTheory.volume.restrict Ω) <
              ENNReal.ofReal ε
```

**Proof record:** [[Smooth-Compact-Support-Dense-Lp.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
