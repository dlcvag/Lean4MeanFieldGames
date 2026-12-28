---
type: "theorem"
title: "Weak sequential closedness of the nonnegative cone in Lp"
summary: "For p at least 1, a weak limit in Lp of almost-everywhere nonnegative functions is almost-everywhere nonnegative."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.ae_nonneg_of_weakly_tendsto"]
challenge: "Challenges.AnalysisBase.Lp.NonnegCone"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \mu)$ be a measure space, let $p \in [1, \infty]$, let $(f_n)_{n \in \mathbb{N}}$ be a sequence in the real normed space $L^p(\mu)$ such that $0 \le f_n$ $\mu$-almost everywhere for every $n \in \mathbb{N}$, and let $f_0 \in L^p(\mu)$ satisfy $\varphi(f_n) \to \varphi(f_0)$ as $n \to \infty$ for every continuous linear functional $\varphi$ on $L^p(\mu)$. Then $0 \le f_0$ $\mu$-almost everywhere.

## Why it matters

In mean-field game and Fokker–Planck existence proofs, approximate agent densities $m_n \ge 0$ converge only weakly in $L^p(\mu)$; this theorem guarantees that the limiting density $m_0$ remains $\mu$-almost everywhere nonnegative.

## Proof idea

Apply [[Mem-Of-Weakly-Tendsto]] to the almost-everywhere nonnegative cone of $L^p(\mu)$, which is convex by [[Convex-NonnegCone]] and norm-closed by [[IsClosed-NonnegCone]].

## Fidelity

This result is standard and new to this project with no single source. Because the proof goes through Hahn–Banach and Mazur's lemma ([[Mem-Of-Weakly-Tendsto]]) rather than testing against indicator functions, it holds for every $p \in [1, \infty]$ (including $p = \infty$) and for arbitrary measures $\mu$ with no $\sigma$-finiteness assumption.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.NonnegCone`

**Lean:** `AnalysisBase.Lp.ae_nonneg_of_weakly_tendsto`, in `AnalysisBase.Lp.NonnegCone`

```lean
AnalysisBase.Lp.ae_nonneg_of_weakly_tendsto.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {p : ENNReal} [Fact (1 ≤ p)] {f : ℕ → ↥(MeasureTheory.Lp ℝ p μ)}
  (hf : ∀ (n : ℕ), 0 ≤ᵐ[μ] ↑↑(f n)) {f₀ : ↥(MeasureTheory.Lp ℝ p μ)}
  (hweak :
    ∀ (φ : StrongDual ℝ ↥(MeasureTheory.Lp ℝ p μ)),
      Filter.Tendsto (fun n => φ (f n)) Filter.atTop (nhds (φ f₀))) :
  0 ≤ᵐ[μ] ↑↑f₀
```

**Proof record:** [[Ae-Nonneg-Of-Weakly-Tendsto.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
