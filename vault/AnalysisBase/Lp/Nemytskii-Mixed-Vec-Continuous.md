---
type: "theorem"
title: "Continuity of vector-valued two-exponent Nemytskii operators"
summary: "A vector-valued Carathéodory function with two-exponent polynomial growth defines a continuous map from $L^{as}(\\mu; E) \\times L^{bs}(\\mu)$ into $L^s(\\mu; V)$."
tags: ["analysis", "lp-spaces", "nemytskii", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.tendsto_nemytskii_mixed_vec"]
challenge: "Challenges.AnalysisBase.Lp.NemytskiiMixed"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $(\Omega, \mu)$ be a measure space and let $E, V$ be normed abelian groups. Let $F : \Omega \times E \times \mathbb{R} \to V$ be such that $x \mapsto F(x, p, m)$ is almost-everywhere strongly measurable for every $(p, m) \in E \times \mathbb{R}$, and $(p, m) \mapsto F(x, p, m)$ is continuous for $\mu$-almost every $x \in \Omega$. Suppose $a, b > 0$, $s \ge 1$, $as \ge 1$, $bs \ge 1$, $g \in L^s(\mu)$, and $C \in \mathbb{R}$ satisfy
$$
\Vert F(x, p, m) \Vert \le C \bigl(\Vert p \Vert^a + \lvert m \rvert^b + g(x)\bigr)
$$
for all $(p, m) \in E \times \mathbb{R}$ and $\mu$-almost every $x \in \Omega$. If $(P_n), P_0 \in L^{as}(\mu; E)$ with $\Vert P_n - P_0 \Vert_{L^{as}(\mu)} \to 0$, and $(M_n), M_0 \in L^{bs}(\mu)$ with $\Vert M_n - M_0 \Vert_{L^{bs}(\mu)} \to 0$, then
$$
\Vert F(\cdot, P_n, M_n) - F(\cdot, P_0, M_0) \Vert_{L^s(\mu; V)} \to 0 \qquad \text{as } n \to \infty.
$$

## Why it matters

Provides strong $L^s$ continuity for vector-valued nonlinearities such as the drift $D_p H(x, Du, m)$ in mean-field games.

## Proof idea

By the subsequence characterization of convergence in $\mathbb{R}_{\ge 0}^\infty$, it suffices to show every subsequence has a further subsequence converging to $0$ in $L^s(\mu; V)$. Extract a subsequence along which $P_{n_k} \to P_0$ and $M_{n_k} \to M_0$ almost everywhere with dominating functions $h_P \in L^{as}(\mu)$ and $h_M \in L^{bs}(\mu)$. Then $F(x, P_{n_k}(x), M_{n_k}(x)) \to F(x, P_0(x), M_0(x))$ almost everywhere and is dominated by an $L^s(\mu)$ majorant, so dominated convergence in $L^s$ concludes.

## Fidelity

Vector-valued variant of two-exponent Nemytskii continuity [[Nemytskii-Mixed-Continuous]], on an arbitrary measure space $(\Omega, \mu)$ and normed groups $E, V$, with $as \ge 1$ and $bs \ge 1$. It is a project theorem that is not printed in `literature/`. Ekeland and Témam (1999), Proposition IV.1.1, printed p. 77, is a different statement: for a Carathéodory mapping $g$ on a Borel subset $\Omega$ of $\mathbb{R}^n$ and Banach spaces $E$, $F$, if the superposition operator maps $L^p(\Omega;E)$ into $L^r(\Omega;F)$ with $1 \le p, r < \infty$, then it is norm-continuous. It has no growth condition, no boundedness conclusion and one exponent pair, so neither statement implies the other.

The exponent $s$ is finite, so the endpoint $s=\infty$ is excluded, and the conclusion fails there. Take $\Omega=(0,1)$ with Lebesgue measure, $E=\mathbb{R}$, $F(x,p,m)=\sin(p/x)$ (with values in $\mathbb{R}$, so $V=\mathbb{R}$ in the vector-valued forms), $g\equiv 1$, $P_n\equiv 1/n$, $P_0=0$ and $M_n=M_0=0$. For each $x$ the map $(p,m)\mapsto F(x,p,m)$ is continuous, $F$ is bounded by $1$, and $P_n\to P_0$ in $L^\infty$; but $F(x,P_n,0)-F(x,P_0,0)=\sin(1/(nx))$ has $L^\infty$ norm $1$ for every $n$ (at $x=2/(n\pi)$ it equals $1$).

Vacuity check: all exponents $s, as, bs \in [1, \infty)$ are finite and at least $1$, so all `eLpNorm` terms are genuine $L^p$ seminorms; constant sequences satisfy all hypotheses.

## References

- [@Ekeland, Chapter IV, Proposition 1.1, p. 77] variant: the printed statement is a different theorem. It assumes that the superposition operator of a Carathéodory map on a Borel subset of R^n between Banach spaces already maps L^p into L^r (1 <= p, r < infinity) and concludes norm continuity; it has no growth bound, one input and one exponent pair. Ours has a growth bound with two inputs and two exponents, an arbitrary measure space and normed abelian groups. Anchor: "following result of Krasnoselski".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.NemytskiiMixed`

**Lean:** `AnalysisBase.Lp.tendsto_nemytskii_mixed_vec`, in `AnalysisBase.Lp.NemytskiiMixed`

```lean
AnalysisBase.Lp.tendsto_nemytskii_mixed_vec.{u_1, u_2, u_3} {Ω : Type u_1} {E : Type u_2}
  {V : Type u_3} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [NormedAddCommGroup E]
  [NormedAddCommGroup V] {F : Ω → E → ℝ → V}
  (hmeas : ∀ (p : E) (m : ℝ), MeasureTheory.AEStronglyMeasurable (fun x => F x p m) μ)
  (hcont : ∀ᵐ (x : Ω) ∂μ, Continuous fun pm => F x pm.1 pm.2) {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
  (hs : 1 ≤ s) (has : 1 ≤ a * s) (hbs : 1 ≤ b * s) {g : Ω → ℝ}
  (hg : MeasureTheory.MemLp g (ENNReal.ofReal s) μ) {C : ℝ}
  (hgrowth : ∀ᵐ (x : Ω) ∂μ, ∀ (p : E) (m : ℝ), ‖F x p m‖ ≤ C * (‖p‖ ^ a + |m| ^ b + g x))
  {P : ℕ → Ω → E} {P₀ : Ω → E}
  (hP : ∀ (n : ℕ), MeasureTheory.MemLp (P n) (ENNReal.ofReal (a * s)) μ)
  (hP₀ : MeasureTheory.MemLp P₀ (ENNReal.ofReal (a * s)) μ)
  (hlimP :
    Filter.Tendsto (fun n => MeasureTheory.eLpNorm (P n - P₀) (ENNReal.ofReal (a * s)) μ)
      Filter.atTop (nhds 0))
  {M : ℕ → Ω → ℝ} {M₀ : Ω → ℝ}
  (hM : ∀ (n : ℕ), MeasureTheory.MemLp (M n) (ENNReal.ofReal (b * s)) μ)
  (hM₀ : MeasureTheory.MemLp M₀ (ENNReal.ofReal (b * s)) μ)
  (hlimM :
    Filter.Tendsto (fun n => MeasureTheory.eLpNorm (M n - M₀) (ENNReal.ofReal (b * s)) μ)
      Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun n =>
      MeasureTheory.eLpNorm (fun x => F x (P n x) (M n x) - F x (P₀ x) (M₀ x)) (ENNReal.ofReal s) μ)
    Filter.atTop (nhds 0)
```

**Proof record:** [[Nemytskii-Mixed-Vec-Continuous.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
