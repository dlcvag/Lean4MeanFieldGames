---
type: "theorem"
title: "Two-exponent scalar Nemytskii operator on nonnegative densities"
summary: "A scalar Carathéodory function defined for $m \\ge 0$ with two-exponent polynomial growth maps $L^{as}(\\mu; E) \\times L_+^{bs}(\\mu)$ into $L^s(\\mu)$."
tags: ["analysis", "lp-spaces", "nemytskii", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.memLp_nemytskii_mixed_nonneg"]
challenge: "Challenges.AnalysisBase.Lp.NemytskiiMixed"
sources: ["Ekeland"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $(\Omega, \mu)$ be a measure space and let $E$ be a normed abelian group. Let $F : \Omega \times E \times \mathbb{R} \to \mathbb{R}$ be such that $x \mapsto F(x, p, m)$ is almost-everywhere strongly measurable for every $p \in E$ and $m \ge 0$, and $(p, m) \mapsto F(x, p, m)$ is continuous on $E \times [0, \infty)$ for $\mu$-almost every $x \in \Omega$. Suppose $a, b > 0$, $s \in [1, \infty]$, $g \in L^s(\mu)$, and $C \in \mathbb{R}$ satisfy
$$
\lvert F(x, p, m) \rvert \le C \bigl(\Vert p \Vert^a + m^b + g(x)\bigr)
$$
for all $p \in E$, all $m \ge 0$, and $\mu$-almost every $x \in \Omega$. Then for every $P \in L^{as}(\mu; E)$ and $M \in L^{bs}(\mu)$ with $M(x) \ge 0$ for $\mu$-almost every $x \in \Omega$, the composition $x \mapsto F(x, P(x), M(x))$ belongs to $L^s(\mu)$.

At $s = \infty$, the exponents $as$ and $bs$ also equal $\infty$, and $L^\infty$ membership means almost-everywhere strong measurability and essential boundedness.

## Why it matters

In mean-field games, congestion and power-law couplings $m^b$ are only continuous and well-behaved for nonnegative densities $m \ge 0$; this variant avoids requiring an extension to $m < 0$ in the hypotheses.

## Proof idea

Specializes `memLp_nemytskii_mixed_nonneg_vec` to $V = \mathbb{R}$, which extends $F$ to all of $\mathbb{R}$ by clamping $m \mapsto \max(m, 0)$ and applies the unrestricted theorem.

## Fidelity

This project lemma is the nonnegative-density variant of [[Nemytskii-Mixed-Lp]]. The Lean hypothesis `ContinuousOn` restricts continuity in the two inputs to the region where the density is nonnegative. The case $s = \infty$ is a project extension proved by the same domination argument. Positive powers of the essentially bounded inputs and the absolute value of $g$ are essentially bounded, so the growth bound gives essential boundedness of the composition.

This project lemma is not printed in `literature/`. The related source is Ekeland and Témam (1999), Proposition IV.1.1 (printed p. 77, PDF p. 92). On a Borel subset $\Omega$ of $\mathbb{R}^n$, the proposition assumes that a Carathéodory superposition operator maps $L^p(\Omega; E)$ into $L^r(\Omega; F)$ for Banach spaces $E, F$, and proves norm continuity. Its hypothesis is the mapping property itself, with no growth condition, and it addresses only finite exponents $1 \le p, r < \infty$. It says nothing about the $s = \infty$ endpoint.

**Vacuity check.** The assumptions $a, b > 0$ and $1 \le s \le \infty$ ensure that all three exponents $s$, $as$ and $bs$ are strictly positive. The growth bound uses the ordinary nonnegative power $m^b$ for $m \ge 0$. The input hypotheses allow any $P \in L^{as}$ and almost-everywhere nonnegative $M \in L^{bs}$.

## References

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book assumes an already-defined mapping L^p(Omega;E) -> L^r(Omega;F), with Banach spaces, Lebesgue measure on a Borel Euclidean base and 1 <= p,r < infinity, and proves continuity. Ours instead proves membership in L^s from a growth bound C(||P||^a + M^b + g), with g in L^s, on any measure space; a,b>0, 1<=s<=infinity, and the input exponents as,bs may be below 1. The momentum input is a normed abelian group and the output is real. The density M is nonnegative a.e.; section measurability, joint continuity and growth are required only on E x [0,infinity), a.e. in the base. At s=infinity both input exponents are infinity; no operator-continuity conclusion is asserted. Anchor: "following result of Krasnoselski".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.NemytskiiMixed`

**Lean:** `AnalysisBase.Lp.memLp_nemytskii_mixed_nonneg`, in `AnalysisBase.Lp.NemytskiiMixed`

```lean
AnalysisBase.Lp.memLp_nemytskii_mixed_nonneg.{u_1, u_2} {Ω : Type u_1} {E : Type u_2}
  [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [NormedAddCommGroup E] {F : Ω → E → ℝ → ℝ}
  (hmeas : ∀ (p : E) (m : ℝ), 0 ≤ m → MeasureTheory.AEStronglyMeasurable (fun x => F x p m) μ)
  (hcont : ∀ᵐ (x : Ω) ∂μ, ContinuousOn (fun pm => F x pm.1 pm.2) {pm | 0 ≤ pm.2}) {a b : ℝ}
  {s : ENNReal} (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) {g : Ω → ℝ} (hg : MeasureTheory.MemLp g s μ)
  {C : ℝ}
  (hgrowth : ∀ᵐ (x : Ω) ∂μ, ∀ (p : E) (m : ℝ), 0 ≤ m → |F x p m| ≤ C * (‖p‖ ^ a + m ^ b + g x))
  {P : Ω → E} (hP : MeasureTheory.MemLp P (ENNReal.ofReal a * s) μ) {M : Ω → ℝ}
  (hM : MeasureTheory.MemLp M (ENNReal.ofReal b * s) μ) (hM_nn : ∀ᵐ (x : Ω) ∂μ, 0 ≤ M x) :
  MeasureTheory.MemLp (fun x => F x (P x) (M x)) s μ
```

**Proof record:** [[Nemytskii-Mixed-Nonneg-Lp.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
