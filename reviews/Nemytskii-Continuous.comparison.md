# Fidelity Audit Comparison: `Nemytskii-Continuous`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Ekeland and Témam (1999), *Convex Analysis and Variational Problems*, Chapter IV, Proposition 1.1 (printed p. 77), together with Krasnosel'skii's Theorem on superposition (Nemytskii) operators with growth of order $r/s$.

- **Measure space and exponents:** Let $(\Omega, \Sigma, \mu)$ be a measure space (in Ekeland and Témam, a Borel subset of $\mathbb{R}^n$ with Lebesgue measure) and let $1 \le r < \infty$, $1 \le s < \infty$.
- **Target and domain spaces:** Let $E$ be a Banach (or normed) space and let the values lie in $\mathbb{R}$ (a special case of a Banach space $F$).
- **Carathéodory conditions:** Let $H : \Omega \times E \to \mathbb{R}$ satisfy:
  1. For each $v \in E$, the map $x \mapsto H(x, v)$ is measurable ($\mu$-almost everywhere measurable).
  2. For $\mu$-almost every $x \in \Omega$, the map $v \mapsto H(x, v)$ is continuous on $E$.
- **Growth condition:** There exist $a \in L^s(\Omega, \mu)$ and a constant $C \in \mathbb{R}$ such that for $\mu$-almost every $x \in \Omega$ and all $v \in E$,
  $$|H(x, v)| \le a(x) + C \|v\|_E^{r/s}.$$
- **Convergence hypothesis and conclusion:** For every sequence $(u_n)_{n \in \mathbb{N}}$ in $L^r(\Omega, \mu; E)$ and $u_0 \in L^r(\Omega, \mu; E)$ such that $\|u_n - u_0\|_{L^r(\mu; E)} \to 0$ as $n \to \infty$, we have $\|H(\cdot, u_n(\cdot)) - H(\cdot, u_0(\cdot))\|_{L^s(\mu)} \to 0$ as $n \to \infty$.

## 2. Binder and Hypothesis Classification (`AnalysisBase.Lp.tendsto_nemytskii`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{α : Type*}` | `typing` | Carrier type of the measure space. |
| `{_ : MeasurableSpace α}` | `typing` | Measurable space structure on `α`. |
| `{μ : Measure α}` | `ruled` | General measure on `α`, allowed by `plan.md` section 14 where no geometry enters (independent proof sketch below). |
| `{E : Type*}` | `ruled` | General normed abelian group carrier, allowed by `plan.md` section 14 (independent proof sketch below). |
| `[NormedAddCommGroup E]` | `ruled` | Normed abelian group structure on `E`, allowed by `plan.md` section 14. |
| `{H : α → E → ℝ}` | `source` | The Carathéodory integrand $H(x, v)$. |
| `(hmeas : ∀ v, AEStronglyMeasurable (fun x => H x v) μ)` | `source` | Measurability of $x \mapsto H(x, v)$ for every $v \in E$. |
| `(hcont : ∀ᵐ x ∂μ, Continuous (H x))` | `source` | Continuity of $v \mapsto H(x, v)$ for $\mu$-almost every $x$. |
| `{r s : ℝ}` | `source` | Finite Lebesgue exponents $r, s \in \mathbb{R}$. |
| `(hr : 1 ≤ r)` | `source` | Hypothesis $1 \le r < \infty$. |
| `(hs : 1 ≤ s)` | `source` | Hypothesis $1 \le s < \infty$. |
| `{a : α → ℝ}` | `source` | Dominating $L^s(\mu)$ term $a(x)$ in the growth condition. |
| `(ha : MemLp a (ENNReal.ofReal s) μ)` | `source` | Hypothesis $a \in L^s(\mu)$. |
| `{C : ℝ}` | `source` | Growth constant $C$. |
| `(hgrowth : ∀ᵐ x ∂μ, ∀ v, \lvert H x v \rvert ≤ a x + C * ‖v‖ ^ (r / s))` | `source` | Pointwise a.e. growth bound $\lvert H(x, v) \rvert \le a(x) + C \lVert v \rVert^{r/s}$. |
| `{u : ℕ → α → E}` | `source` | Sequence of functions $(u_n)_{n \in \mathbb{N}}$. |
| `{u₀ : α → E}` | `source` | Limit function $u_0$. |
| `(hu : ∀ n, MemLp (u n) (ENNReal.ofReal r) μ)` | `source` | Hypothesis $u_n \in L^r(\mu; E)$ for all $n$. |
| `(hu₀ : MemLp u₀ (ENNReal.ofReal r) μ)` | `source` | Hypothesis $u_0 \in L^r(\mu; E)$. |
| `(hlim : Tendsto (fun n => eLpNorm (u n - u₀) (ENNReal.ofReal r) μ) atTop (𝓝 0))` | `source` | Convergence $u_n \to u_0$ in $L^r(\mu; E)$. |

### Independent Proof Sketch for the `plan.md` Section 14 Generalization

For any measure space $(\alpha, \mu)$ and normed group $E$, if $u \in L^r(\mu; E)$ then $u$ is a.e. equal to a strongly measurable function $u'$, which is a pointwise limit of simple functions $s_k : \alpha \to E$. Since $x \mapsto H(x, v)$ is a.e. strongly measurable for each of the finitely many values in the range of $s_k$, $x \mapsto H(x, s_k(x))$ is a.e. strongly measurable; by a.e. continuity of $H(x, \cdot)$, $H(x, u'(x)) = \lim_k H(x, s_k(x))$ is a.e. strongly measurable, and hence so is $x \mapsto H(x, u(x))$. Next, suppose $\lVert u_n - u_0 \rVert_{L^r(\mu)} \to 0$. Set $d_n(x) = H(x, u_n(x)) - H(x, u_0(x))$, $z_n(x) = |C| 2^{r/s} \lVert u_n(x) - u_0(x) \rVert^{r/s}$, and $W_n(x) = \max(|d_n(x)| - z_n(x), 0)$. Using $\lVert u_n(x) \rVert^{r/s} \le 2^{r/s}(\lVert u_n(x) - u_0(x) \rVert^{r/s} + \lVert u_0(x) \rVert^{r/s})$ and the growth condition, we have $0 \le W_n(x) \le G(x) := 2|a(x)| + |C|(2^{r/s}+1)\lVert u_0(x) \rVert^{r/s} \in L^s(\mu)$ a.e. Since $u_n \to u_0$ in $L^r(\mu)$, we have $u_n \to u_0$ in measure (`tendstoInMeasure_of_tendsto_eLpNorm`, valid for any measure $\mu$ since $r > 0$), so every subsequence of $(u_n)$ has a further subsequence converging $\mu$-a.e. to $u_0$. Along that subsequence, $d_{n_k}(x) \to 0$ and $z_{n_k}(x) \to 0$ $\mu$-a.e., hence $W_{n_k}(x) \to 0$ $\mu$-a.e.; by Lebesgue dominated convergence with the fixed $L^s(\mu)$ majorant $G$, $\lVert W_{n_k} \rVert_{L^s(\mu)} \to 0$. Since $\lVert z_n \rVert_{L^s(\mu)} = |C| 2^{r/s} \lVert u_n - u_0 \rVert_{L^r(\mu)}^{r/s} \to 0$ and $|d_n| \le W_n + z_n$, every subsequence of $\lVert d_n \rVert_{L^s(\mu)}$ has a further subsequence converging to $0$, so $\lVert d_n \rVert_{L^s(\mu)} \to 0$.

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The conclusion asserts filter convergence `Tendsto (fun n => eLpNorm (fun x => H x (u n x) - H x (u₀ x)) (ENNReal.ofReal s) μ) atTop (𝓝 0)` with no existential existential constants to hide dependencies.
- **Vacuity and junk values:** Because `1 ≤ r` and `1 ≤ s`, both `ENNReal.ofReal r` and `ENNReal.ofReal s` lie in $[1, \infty)$, avoiding the $p = 0$ and $p = \infty$ edge cases of `ENNReal.ofReal` and `eLpNorm`. Both `H(\cdot, u_n)` and `H(\cdot, u_0)` are proved `AEStronglyMeasurable` and in `MemLp` by `memLp_nemytskii`, so `eLpNorm` is never evaluated on a non-measurable junk case.
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Lp/Nemytskii-Continuous.md` matches `AnalysisBase.Lp.tendsto_nemytskii` and `Challenges.AnalysisBase.Lp.Nemytskii` exactly.
- **Definitions in closure:** Uses only standard Mathlib definitions (`MeasureTheory.AEStronglyMeasurable`, `MeasureTheory.MemLp`, `MeasureTheory.eLpNorm`, `Filter.Tendsto`, `Continuous`).

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Nemytskii-Continuous`.
