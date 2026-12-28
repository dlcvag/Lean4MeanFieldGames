---
type: "theorem"
title: "Continuity of vector-valued two-exponent Nemytskii operators on nonnegative densities"
summary: "A vector-valued Carathéodory function defined for $m \\ge 0$ with two-exponent growth is continuous from $L^{as}(\\mu; E) \\times L_+^{bs}(\\mu)$ into $L^s(\\mu; V)$."
tags: ["analysis", "lp-spaces", "nemytskii", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.tendsto_nemytskii_mixed_nonneg_vec"]
challenge: "Challenges.AnalysisBase.Lp.NemytskiiMixed"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $(\Omega, \mu)$ be a measure space and let $E, V$ be normed abelian groups. Let $F : \Omega \times E \times \mathbb{R} \to V$ be such that $x \mapsto F(x, p, m)$ is almost-everywhere strongly measurable for every $p \in E$ and $m \ge 0$, and $(p, m) \mapsto F(x, p, m)$ is continuous on $E \times [0, \infty)$ for $\mu$-almost every $x \in \Omega$. Suppose $a, b > 0$, $s \ge 1$, $as \ge 1$, $bs \ge 1$, $g \in L^s(\mu)$, and $C \in \mathbb{R}$ satisfy
$$
\Vert F(x, p, m) \Vert \le C \bigl(\Vert p \Vert^a + m^b + g(x)\bigr)
$$
for all $p \in E$, all $m \ge 0$, and $\mu$-almost every $x \in \Omega$. If $(P_n), P_0 \in L^{as}(\mu; E)$ with $\Vert P_n - P_0 \Vert_{L^{as}(\mu)} \to 0$, and $(M_n), M_0 \in L^{bs}(\mu)$ with $M_n \ge 0$ and $M_0 \ge 0$ almost everywhere and $\Vert M_n - M_0 \Vert_{L^{bs}(\mu)} \to 0$, then
$$
\Vert F(\cdot, P_n, M_n) - F(\cdot, P_0, M_0) \Vert_{L^s(\mu; V)} \to 0 \qquad \text{as } n \to \infty.
$$

## Why it matters

Establishes strong $L^s$ continuity of vector-valued MFG drifts along sequences of nonnegative densities.

## Proof idea

Define $F_{\mathrm{ext}}(x, p, m) = F(x, p, \max(m, 0))$, apply `tendsto_nemytskii_mixed_vec`, and rewrite the `eLpNorm` using $M_n \ge 0$ and $M_0 \ge 0$ almost everywhere.

## Fidelity

Vector-valued nonnegative-density variant of two-exponent Nemytskii continuity [[Nemytskii-Mixed-Continuous]], a project theorem that is not printed in `literature/`. Ekeland and Témam (1999), Proposition IV.1.1, printed p. 77, is a different statement: for a Carathéodory mapping $g$ on a Borel subset $\Omega$ of $\mathbb{R}^n$ and Banach spaces $E$, $F$, if the superposition operator maps $L^p(\Omega;E)$ into $L^r(\Omega;F)$ with $1 \le p, r < \infty$, then it is norm-continuous. It has no growth condition, no boundedness conclusion and one exponent pair, so neither statement implies the other.

The exponent $s$ is finite, so the endpoint $s=\infty$ is excluded, and the conclusion fails there. Take $\Omega=(0,1)$ with Lebesgue measure, $E=\mathbb{R}$, $F(x,p,m)=\sin(p/x)$ (with values in $\mathbb{R}$, so $V=\mathbb{R}$ in the vector-valued forms), $g\equiv 1$, $P_n\equiv 1/n$, $P_0=0$ and $M_n=M_0=0$. For each $x$ the map $(p,m)\mapsto F(x,p,m)$ is continuous, $F$ is bounded by $1$, and $P_n\to P_0$ in $L^\infty$; but $F(x,P_n,0)-F(x,P_0,0)=\sin(1/(nx))$ has $L^\infty$ norm $1$ for every $n$ (at $x=2/(n\pi)$ it equals $1$).

Vacuity check: all exponents $s, as, bs$ lie in $[1, \infty)$, `m ^ b` is only evaluated for $m \ge 0$, and constant nonnegative sequences satisfy all hypotheses.

## References

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the book proves continuity of a superposition operator already mapping L^p into L^r for finite p,r>=1, on a Borel Euclidean base with Lebesgue measure and Banach input/output spaces. Ours assumes a two-power growth bound with an L^s envelope, on any measure space, for momentum values in a normed abelian group and outputs in any normed abelian group. It gives sequential continuity from L^(as) x L^(bs) to L^s with finite s,as,bs>=1. Density inputs and their limit are nonnegative a.e.; measurability, joint continuity and growth are imposed only on E x [0,infinity), a.e. in the base. This is a project lemma, not a printed theorem. Anchor: "following result of Krasnoselski".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.NemytskiiMixed`

**Lean:** `AnalysisBase.Lp.tendsto_nemytskii_mixed_nonneg_vec`, in `AnalysisBase.Lp.NemytskiiMixed`

```lean
AnalysisBase.Lp.tendsto_nemytskii_mixed_nonneg_vec.{u_1, u_2, u_3} {Ω : Type u_1} {E : Type u_2}
  {V : Type u_3} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [NormedAddCommGroup E]
  [NormedAddCommGroup V] {F : Ω → E → ℝ → V}
  (hmeas : ∀ (p : E) (m : ℝ), 0 ≤ m → MeasureTheory.AEStronglyMeasurable (fun x => F x p m) μ)
  (hcont : ∀ᵐ (x : Ω) ∂μ, ContinuousOn (fun pm => F x pm.1 pm.2) {pm | 0 ≤ pm.2}) {a b s : ℝ}
  (ha : 0 < a) (hb : 0 < b) (hs : 1 ≤ s) (has : 1 ≤ a * s) (hbs : 1 ≤ b * s) {g : Ω → ℝ}
  (hg : MeasureTheory.MemLp g (ENNReal.ofReal s) μ) {C : ℝ}
  (hgrowth : ∀ᵐ (x : Ω) ∂μ, ∀ (p : E) (m : ℝ), 0 ≤ m → ‖F x p m‖ ≤ C * (‖p‖ ^ a + m ^ b + g x))
  {P : ℕ → Ω → E} {P₀ : Ω → E}
  (hP : ∀ (n : ℕ), MeasureTheory.MemLp (P n) (ENNReal.ofReal (a * s)) μ)
  (hP₀ : MeasureTheory.MemLp P₀ (ENNReal.ofReal (a * s)) μ)
  (hlimP :
    Filter.Tendsto (fun n => MeasureTheory.eLpNorm (P n - P₀) (ENNReal.ofReal (a * s)) μ)
      Filter.atTop (nhds 0))
  {M : ℕ → Ω → ℝ} {M₀ : Ω → ℝ}
  (hM : ∀ (n : ℕ), MeasureTheory.MemLp (M n) (ENNReal.ofReal (b * s)) μ)
  (hM₀ : MeasureTheory.MemLp M₀ (ENNReal.ofReal (b * s)) μ)
  (hM_nn : ∀ (n : ℕ), ∀ᵐ (x : Ω) ∂μ, 0 ≤ M n x) (hM₀_nn : ∀ᵐ (x : Ω) ∂μ, 0 ≤ M₀ x)
  (hlimM :
    Filter.Tendsto (fun n => MeasureTheory.eLpNorm (M n - M₀) (ENNReal.ofReal (b * s)) μ)
      Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun n =>
      MeasureTheory.eLpNorm (fun x => F x (P n x) (M n x) - F x (P₀ x) (M₀ x)) (ENNReal.ofReal s) μ)
    Filter.atTop (nhds 0)
```

**Proof record:** [[Nemytskii-Mixed-Nonneg-Vec-Continuous.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
