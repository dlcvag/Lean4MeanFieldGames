---
type: "theorem"
title: "Basic Properties of Weak-* Sequential Convergence"
summary: "Characterizes weak-* convergence in E' via pointwise convergence on E, compares it with strong and weak convergence, gives Banach-Steinhaus boundedness and norm lower semicontinuity, and proves convergence of weak-*-strong pairings."
tags: ["analysis", "functional-analysis", "banach-spaces", "weak-star"]
aliases: ["Brezis Proposition 3.13"]
lean: ["AnalysisBase.FunctionalAnalysis.weakStar_convergence_properties"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakTopologyBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real Banach space, let $(f_n)_{n \in \mathbb{N}}$ be a sequence in the continuous dual $E'$, and let $f_0 \in E'$. Then:
- $f_n \to f_0$ in the weak-* topology $\sigma(E', E)$ if and only if $f_n(x) \to f_0(x)$ for every $x \in E$;
- if $f_n \to f_0$ in norm in $E'$, then $f_n \to f_0$ in the weak topology $\sigma(E', E'')$;
- if $f_n \to f_0$ in the weak topology $\sigma(E', E'')$, then $f_n \to f_0$ in the weak-* topology $\sigma(E', E)$;
- if $f_n(x) \to f_0(x)$ for every $x \in E$, then $(f_n)$ is bounded in $E'$ and $\|f_0\| \le \liminf_{n \to \infty} \|f_n\|$;
- for every sequence $(u_n)_{n \in \mathbb{N}}$ in $E$ and $x \in E$, if $f_n(y) \to f_0(y)$ for all $y \in E$ and $u_n \to x$ in norm in $E$, then $f_n(u_n) \to f_0(x)$.

## Why it matters

These five properties are the everyday toolkit for manipulating weak-* convergent sequences of functionals, measures, and dual PDE variables.

## Proof idea

Pointwise convergence characterizes convergence in the product-induced topology `WeakDual ℝ E`. Strong convergence implies weak convergence via continuity of `toWeakSpaceCLM`, and weak convergence implies weak-* convergence by testing against canonical evaluations $J(x) \in E''$. Pointwise convergence gives uniform norm boundedness by Banach–Steinhaus, whence $\|f_0\| \le \liminf \|f_n\|$ and $\lvert f_n(u_n) - f_0(x) \rvert \le \|f_n\| \|u_n - x\| + \lvert f_n(x) - f_0(x) \rvert \to 0$.

## Fidelity

This packages all four clauses (i)–(iv) of Brezis (2011), Proposition 3.13, printed p. 63, as a five-part conjunction. Vacuity check: holds for any sequence `(f n)` and `f₀` in `StrongDual ℝ E` for any real Banach space $E$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakTopologyBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.weakStar_convergence_properties`, in `AnalysisBase.FunctionalAnalysis.WeakTopologyBasics`

```lean
AnalysisBase.FunctionalAnalysis.weakStar_convergence_properties.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℕ → StrongDual ℝ E)
  (f₀ : StrongDual ℝ E) :
  (Filter.Tendsto (fun n => StrongDual.toWeakDual (f n)) Filter.atTop
        (nhds (StrongDual.toWeakDual f₀)) ↔
      ∀ (x : E), Filter.Tendsto (fun n => (f n) x) Filter.atTop (nhds (f₀ x))) ∧
    (Filter.Tendsto f Filter.atTop (nhds f₀) →
        Filter.Tendsto (fun n => (toWeakSpace ℝ (StrongDual ℝ E)) (f n)) Filter.atTop
          (nhds ((toWeakSpace ℝ (StrongDual ℝ E)) f₀))) ∧
      (Filter.Tendsto (fun n => (toWeakSpace ℝ (StrongDual ℝ E)) (f n)) Filter.atTop
            (nhds ((toWeakSpace ℝ (StrongDual ℝ E)) f₀)) →
          Filter.Tendsto (fun n => StrongDual.toWeakDual (f n)) Filter.atTop
            (nhds (StrongDual.toWeakDual f₀))) ∧
        ((∀ (x : E), Filter.Tendsto (fun n => (f n) x) Filter.atTop (nhds (f₀ x))) →
            Bornology.IsBounded (Set.range f) ∧
              ‖f₀‖ ≤ Filter.liminf (fun n => ‖f n‖) Filter.atTop) ∧
          ∀ (u : ℕ → E) (x : E),
            (∀ (y : E), Filter.Tendsto (fun n => (f n) y) Filter.atTop (nhds (f₀ y))) →
              Filter.Tendsto u Filter.atTop (nhds x) →
                Filter.Tendsto (fun n => (f n) (u n)) Filter.atTop (nhds (f₀ x))
```

**Proof record:** [[WeakStar-Convergence-Properties.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
