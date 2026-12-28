---
type: "theorem"
title: "Forward Gronwall inequality for bounded integrable functions"
summary: "A bounded integrable function with phi(t) at most C0 + K times the integral of phi over (0,t] satisfies phi(t) at most C0 e^{Kt}, with no continuity."
tags: ["analysis", "gronwall", "project-lemma"]
aliases: []
lean: ["AnalysisBase.TimeSpaces.gronwall_bounded_forward"]
challenge: "Challenges.AnalysisBase.TimeSpaces.BoundedGronwall"
task: "GRONWALL-BOUNDED-FORWARD-BACKWARD"
sources: []
authored_by: ["claude"]
---

## Statement

Let $T,C_0,K,M\in\mathbb R$ with $C_0,K\ge0$ and let $\varphi:\mathbb R\to\mathbb R$ be integrable on $(0,T]$ with $\varphi\le M$ on $[0,T]$. If
$$\varphi(t)\le C_0+K\int_{(0,t]}\varphi(s)\,ds\quad\text{for all }t\in[0,T],$$
then $\varphi(t)\le C_0e^{Kt}$ for all $t\in[0,T]$. Compare the continuous case [[Gronwall-Integral-Form]].

## Why it matters

Energy and stability estimates for time-dependent systems often hold for functions known only to be bounded and integrable, such as squared norms of measurable processes, so the continuity of [[Gronwall-Integral-Form]] is not available, and the constant of the weakly singular inequality is not explicit. This is the sharp constant $C_0e^{Kt}$.

## Proof idea

Iterating the inequality $N$ times gives $\varphi(t)\le C_0\sum_{k<N}(Kt)^k/k!+M(Kt)^N/N!$, by induction with the integral of $(Ks)^k/k!$. The partial sums are at most $e^{Kt}$ and the remainder tends to $0$.

## Fidelity

The hypothesis that $\varphi$ is bounded below by $0$ is not needed and is dropped, so the statement is slightly more general than the source form with $0\le\varphi\le M$. Integrability on $(0,T]$ makes every integral meaningful, so there is no junk value of the integral. The integral over $(0,t]$ is taken for `volume` on $\mathbb R$. A project lemma, adapted from the author's formalization of a paper on extragradient methods for mean field games.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.BoundedGronwall`

**Lean:** `AnalysisBase.TimeSpaces.gronwall_bounded_forward`, in `AnalysisBase.TimeSpaces.BoundedGronwall`

```lean
AnalysisBase.TimeSpaces.gronwall_bounded_forward {T C₀ K M : ℝ} {φ : ℝ → ℝ} (hC₀ : 0 ≤ C₀)
  (hK : 0 ≤ K) (hφ_int : MeasureTheory.IntegrableOn φ (Set.Ioc 0 T) MeasureTheory.volume)
  (hφ_le_M : ∀ t ∈ Set.Icc 0 T, φ t ≤ M)
  (hφ_rec : ∀ t ∈ Set.Icc 0 T, φ t ≤ C₀ + K * ∫ (s : ℝ) in Set.Ioc 0 t, φ s) (t : ℝ) :
  t ∈ Set.Icc 0 T → φ t ≤ C₀ * Real.exp (K * t)
```

**Proof record:** [[Gronwall-Bounded-Forward.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
