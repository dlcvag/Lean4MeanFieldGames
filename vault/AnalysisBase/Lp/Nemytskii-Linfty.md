---
type: "theorem"
title: "Nemytskii operators map Linfty into Linfty"
summary: "Almost everywhere Caratheodory conditions and a linear bound with an essentially bounded envelope preserve essential boundedness under composition."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.memLp_top_nemytskii"]
challenge: "Challenges.AnalysisBase.Lp.NemytskiiTop"
sources: ["Ekeland"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $(\Omega, \mu)$ be a measure space, let $E$ be a normed abelian group, and let $H : \Omega \times E \to \mathbb{R}$. Suppose that $x \mapsto H(x, v)$ is almost everywhere strongly measurable for every $v \in E$, and that $v \mapsto H(x, v)$ is continuous for $\mu$-almost every $x$. Let $a : \Omega \to \mathbb{R}$ belong to $L^\infty(\mu)$ and let $C \in \mathbb{R}$. Suppose that, for $\mu$-almost every $x$, simultaneously for every $v \in E$,
$$
\lvert H(x, v)\rvert \le a(x) + C\Vert v\Vert.
$$
Then, for every $u : \Omega \to E$ belonging to $L^\infty(\mu; E)$, the function $x \mapsto H(x, u(x))$ belongs to $L^\infty(\mu)$. Here membership in $L^\infty$ means almost everywhere strong measurability and a finite essential supremum of the norm. There is no finiteness or $\sigma$-finiteness assumption on $\mu$, and no sign assumption on $C$.

## Why it matters

This is the infinity endpoint companion to [[Nemytskii-Lp]]. It shows that nonlinearities with an essentially bounded envelope and linear growth define compositions on essentially bounded functions, including vector-valued inputs.

## Proof idea

The Carathéodory composition lemma gives almost everywhere strong measurability of $x \mapsto H(x, u(x))$ by approximation of $u$ with simple functions. The function $x \mapsto a(x) + |C|\Vert u(x)\Vert$ belongs to $L^\infty(\mu)$ and dominates $|H(x, u(x))|$ almost everywhere. Apply the domination criterion for `MemLp` at exponent infinity.

## Fidelity

Ekeland and Témam (1999), Chapter IV, §1.2, Proposition 1.1 (Proposition IV.1.1), printed p. 77, is a related finite-exponent continuity theorem, not a statement of this endpoint result. It assumes the superposition operator already maps $L^p$ into $L^r$, for $1 \le p, r < \infty$, and concludes continuity. The Carathéodory setting is introduced in §1.2, printed p. 77. The linear-growth sufficiency and the infinity endpoint here are established by the project proof; they are not attributed to that proposition.

Compared with that source setting, the measure is arbitrary instead of Lebesgue measure on a Borel subset of Euclidean space. The input space is any normed abelian group, with no vector-space or completeness assumption, and the output is real rather than an arbitrary Banach space. The section-measurability, continuity and growth hypotheses are stated almost everywhere; for real sections, almost everywhere strong measurability is equivalent to almost everywhere measurability. Membership for the input includes almost everywhere strong measurability, so no separability of the whole input space is required. The growth bound uses an arbitrary real constant $C$ and an $L^\infty$ envelope, with the exceptional null set independent of $v$. The conclusion is only membership of the composition in $L^\infty$, with no assertion of norm continuity of the superposition operator. No project-defined constants occur in the signature.

## References

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book proves norm continuity of a superposition operator already assumed to map L^p into L^r for finite exponents 1 <= p, r < infinity; ours is the infinity endpoint, a boundedness statement from a linear growth bound with an L^infinity envelope, with no continuity conclusion. It is on an arbitrary measure space with real values and E any normed abelian group, and a.e. hypotheses. Anchor: "following result of Krasnoselski".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.NemytskiiTop`

**Lean:** `AnalysisBase.Lp.memLp_top_nemytskii`, in `AnalysisBase.Lp.NemytskiiTop`

```lean
AnalysisBase.Lp.memLp_top_nemytskii.{u_1, u_2} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {E : Type u_2} [NormedAddCommGroup E] {H : α → E → ℝ}
  (hmeas : ∀ (v : E), MeasureTheory.AEStronglyMeasurable (fun x => H x v) μ)
  (hcont : ∀ᵐ (x : α) ∂μ, Continuous (H x)) {a : α → ℝ} (ha : MeasureTheory.MemLp a ⊤ μ) {C : ℝ}
  (hgrowth : ∀ᵐ (x : α) ∂μ, ∀ (v : E), |H x v| ≤ a x + C * ‖v‖) {u : α → E}
  (hu : MeasureTheory.MemLp u ⊤ μ) : MeasureTheory.MemLp (fun x => H x (u x)) ⊤ μ
```

**Proof record:** [[Nemytskii-Linfty.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
