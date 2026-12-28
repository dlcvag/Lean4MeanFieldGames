---
type: "theorem"
title: "Vector-valued two-exponent Nemytskii operator maps $L^{as} \\times L^{bs}$ into $L^s$"
summary: "A vector-valued Carathéodory function with two-exponent polynomial growth maps $L^{as}(\\mu; E) \\times L^{bs}(\\mu)$ into $L^s(\\mu; V)$."
tags: ["analysis", "lp-spaces", "nemytskii", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.memLp_nemytskii_mixed_vec"]
challenge: "Challenges.AnalysisBase.Lp.NemytskiiMixed"
sources: ["Ekeland"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $(\Omega, \mu)$ be a measure space and let $E, V$ be normed abelian groups. Let $F : \Omega \times E \times \mathbb{R} \to V$ be such that $x \mapsto F(x, p, m)$ is almost-everywhere strongly measurable for every $(p, m) \in E \times \mathbb{R}$, and $(p, m) \mapsto F(x, p, m)$ is continuous for $\mu$-almost every $x \in \Omega$. Suppose $a, b > 0$, $s \in [1, \infty]$, $g \in L^s(\mu)$, and $C \in \mathbb{R}$ satisfy
$$
\Vert F(x, p, m) \Vert \le C \bigl(\Vert p \Vert^a + \lvert m \rvert^b + g(x)\bigr)
$$
for all $(p, m) \in E \times \mathbb{R}$ and $\mu$-almost every $x \in \Omega$. Then for every $P \in L^{as}(\mu; E)$ and $M \in L^{bs}(\mu)$, the composition $x \mapsto F(x, P(x), M(x))$ belongs to $L^s(\mu; V)$.

At $s = \infty$, the exponents $as$ and $bs$ also equal $\infty$, and $L^\infty$ membership means almost-everywhere strong measurability and essential boundedness.

## Why it matters

Vector-valued Nemytskii operators appear directly in the drift term $D_p H(x, Du, m)$ of mean-field game Fokker–Planck equations, where the output takes values in $\mathbb{R}^d$.

## Proof idea

Establish almost-everywhere strong measurability of $x \mapsto F(x, P(x), M(x))$ by approximating $(P, M)$ with simple functions and using continuity in $(p, m)$. Since $P \in L^{as}$ and $M \in L^{bs}$, both $\Vert P \Vert^a$ and $\lvert M \rvert^b$ lie in $L^s(\mu)$, so the growth bound dominates $\Vert F(x, P(x), M(x)) \Vert$ by an $L^s(\mu)$ function.

## Fidelity

This project lemma is the vector-valued variant of [[Nemytskii-Mixed-Lp]], with an arbitrary measure space and arbitrary normed abelian groups for the momentum input and the output. The case $s = \infty$ is a project extension proved by the same domination argument. Positive powers of the essentially bounded inputs and the absolute value of $g$ are essentially bounded, so the growth bound gives essential boundedness of the composition.

This project lemma is not printed in `literature/`. The related source is Ekeland and Témam (1999), Proposition IV.1.1 (printed p. 77, PDF p. 92). On a Borel subset $\Omega$ of $\mathbb{R}^n$, the proposition assumes that a Carathéodory superposition operator maps $L^p(\Omega; E)$ into $L^r(\Omega; F)$ for Banach spaces $E, F$, and proves norm continuity. Its hypothesis is the mapping property itself, with no growth condition, and it addresses only finite exponents $1 \le p, r < \infty$. It says nothing about the $s = \infty$ endpoint.

**Vacuity check.** The assumptions $a, b > 0$ and $1 \le s \le \infty$ ensure that all three exponents $s$, $as$ and $bs$ are strictly positive. `AEStronglyMeasurable` and `MemLp` are standard Mathlib predicates.

## References

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book assumes an already-defined mapping L^p(Omega;E) -> L^r(Omega;F), with Banach spaces, Lebesgue measure on a Borel Euclidean base and 1 <= p,r < infinity, and proves continuity. Ours instead proves membership in L^s from a growth bound C(||P||^a + |M|^b + g), with g in L^s, on any measure space; a,b>0, 1<=s<=infinity, and the input exponents as,bs may be below 1. The momentum input is a normed abelian group and the output is any normed abelian group. Section measurability, joint continuity and growth hold a.e. in the base. At s=infinity both input exponents are infinity; no operator-continuity conclusion is asserted. Anchor: "following result of Krasnoselski".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.NemytskiiMixed`

**Lean:** `AnalysisBase.Lp.memLp_nemytskii_mixed_vec`, in `AnalysisBase.Lp.NemytskiiMixed`

```lean
AnalysisBase.Lp.memLp_nemytskii_mixed_vec.{u_1, u_2, u_3} {Ω : Type u_1} {E : Type u_2}
  {V : Type u_3} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [NormedAddCommGroup E]
  [NormedAddCommGroup V] {F : Ω → E → ℝ → V}
  (hmeas : ∀ (p : E) (m : ℝ), MeasureTheory.AEStronglyMeasurable (fun x => F x p m) μ)
  (hcont : ∀ᵐ (x : Ω) ∂μ, Continuous fun pm => F x pm.1 pm.2) {a b : ℝ} {s : ENNReal} (ha : 0 < a)
  (hb : 0 < b) (hs : 1 ≤ s) {g : Ω → ℝ} (hg : MeasureTheory.MemLp g s μ) {C : ℝ}
  (hgrowth : ∀ᵐ (x : Ω) ∂μ, ∀ (p : E) (m : ℝ), ‖F x p m‖ ≤ C * (‖p‖ ^ a + |m| ^ b + g x))
  {P : Ω → E} (hP : MeasureTheory.MemLp P (ENNReal.ofReal a * s) μ) {M : Ω → ℝ}
  (hM : MeasureTheory.MemLp M (ENNReal.ofReal b * s) μ) :
  MeasureTheory.MemLp (fun x => F x (P x) (M x)) s μ
```

**Proof record:** [[Nemytskii-Mixed-Vec-Lp.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
