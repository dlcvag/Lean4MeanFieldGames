---
type: "theorem"
title: "Backward Gronwall inequality for bounded integrable functions"
summary: "A bounded integrable function with phi(t) at most C0 + K times the integral of phi over (t,T] satisfies phi(t) at most C0 e^{K(T-t)}."
tags: ["analysis", "gronwall", "project-lemma"]
aliases: []
lean: ["AnalysisBase.TimeSpaces.gronwall_bounded_backward"]
challenge: "Challenges.AnalysisBase.TimeSpaces.BoundedGronwall"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $T,C_0,K,M\in\mathbb R$ with $C_0,K\ge0$ and let $\varphi:\mathbb R\to\mathbb R$ be integrable on $(0,T]$ with $\varphi\le M$ on $[0,T]$. If
$$\varphi(t)\le C_0+K\int_{(t,T]}\varphi(s)\,ds\quad\text{for all }t\in[0,T],$$
then $\varphi(t)\le C_0e^{K(T-t)}$ for all $t\in[0,T]$.

## Why it matters

Backward equations, such as adjoint and Hamilton-Jacobi equations in mean field games, carry their terminal condition at $T$ and give this form of the inequality. It is the time-reversed companion of [[Gronwall-Bounded-Forward]].

## Proof idea

Apply [[Gronwall-Bounded-Forward]] to the reflected function $u\mapsto\varphi(T-u)$, using that $u\mapsto T-u$ preserves Lebesgue measure and maps $(0,u]$ onto $[T-u,T)$.

## Fidelity

Same hypotheses as the forward form; the interval $(t,T]$ is half-open as in the source and, since points have measure zero, it equals $[t,T)$ up to null sets. A project lemma, adapted from the author's formalization of a paper on extragradient methods for mean field games.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.BoundedGronwall`

**Lean:** `AnalysisBase.TimeSpaces.gronwall_bounded_backward`, in `AnalysisBase.TimeSpaces.BoundedGronwall`

```lean
AnalysisBase.TimeSpaces.gronwall_bounded_backward {T C₀ K M : ℝ} {φ : ℝ → ℝ} (hC₀ : 0 ≤ C₀)
  (hK : 0 ≤ K) (hφ_int : MeasureTheory.IntegrableOn φ (Set.Ioc 0 T) MeasureTheory.volume)
  (hφ_le_M : ∀ t ∈ Set.Icc 0 T, φ t ≤ M)
  (hφ_rec : ∀ t ∈ Set.Icc 0 T, φ t ≤ C₀ + K * ∫ (s : ℝ) in Set.Ioc t T, φ s) (t : ℝ) :
  t ∈ Set.Icc 0 T → φ t ≤ C₀ * Real.exp (K * (T - t))
```

**Proof record:** [[Gronwall-Bounded-Backward.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
