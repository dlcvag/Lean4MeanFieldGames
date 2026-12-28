# Fidelity Audit Comparison: `Nemytskii-Lp`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Ekeland and Témam (1999), *Convex Analysis and Variational Problems*, Chapter IV, Section 1.1 (printed p. 77), citing Krasnosel'skii's Theorem 2.1 on superposition (Nemytskii) operators with growth of order $r/s$.

- **Measure space and exponents:** Let $(\Omega, \Sigma, \mu)$ be a measure space and let $1 \le r < \infty$, $1 \le s < \infty$.
- **Domain and target spaces:** Let $E$ be a Banach (or normed) space and let the target space be $\mathbb{R}$ (a special case of a Banach space $F$).
- **Carathéodory conditions:** Let $H : \Omega \times E \to \mathbb{R}$ satisfy:
  1. For every $v \in E$, the map $x \mapsto H(x, v)$ is $\mu$-almost everywhere measurable.
  2. For $\mu$-almost every $x \in \Omega$, the map $v \mapsto H(x, v)$ is continuous on $E$.
- **Growth condition:** There exist $a \in L^s(\Omega, \mu)$ and a constant $C \in \mathbb{R}$ such that for $\mu$-almost every $x \in \Omega$ and all $v \in E$,
  $$|H(x, v)| \le a(x) + C \|v\|_E^{r/s}.$$
- **Conclusion:** For every $u \in L^r(\Omega, \mu; E)$, the composite function $x \mapsto H(x, u(x))$ belongs to $L^s(\Omega, \mu)$.

## 2. Binder and Hypothesis Classification (`AnalysisBase.Lp.memLp_nemytskii`)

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
| `{u : α → E}` | `source` | Input function $u$. |
| `(hu : MemLp u (ENNReal.ofReal r) μ)` | `source` | Hypothesis $u \in L^r(\mu; E)$. |

### Independent Proof Sketch for the `plan.md` Section 14 Generalization

For any measure space $(\alpha, \mu)$ and normed abelian group $E$, since $u \in L^r(\mu; E)$, $u$ is a.e. strongly measurable (`hu.aestronglyMeasurable`), so there exists a strongly measurable representative $u'$ with $u = u'$ $\mu$-a.e. Approximating $u'$ pointwise by simple functions $s_k = \text{approx}_k(u')$, each $x \mapsto H(x, s_k(x))$ is a finite sum of indicator functions of measurable fibers times $x \mapsto H(x, v)$, hence is a.e. strongly measurable by `hmeas`. For $\mu$-a.e. $x$, $H(x, \cdot)$ is continuous, so $H(x, s_k(x)) \to H(x, u'(x))$; since a.e. pointwise limits of a.e. strongly measurable functions are a.e. strongly measurable, $x \mapsto H(x, u'(x))$ and thus $x \mapsto H(x, u(x))$ is a.e. strongly measurable. Next, because $1 \le r, s < \infty$, $r/s > 0$ and $\lVert u \rVert_E \in L^r(\mu)$ implies $\lVert u \rVert_E^{r/s} \in L^s(\mu)$ (`MemLp.norm_rpow_div`). Since $a \in L^s(\mu)$, the majorant $x \mapsto a(x) + |C| \lVert u(x) \rVert_E^{r/s}$ belongs to $L^s(\mu)$. Because $|H(x, u(x))| \le a(x) + C \lVert u(x) \rVert_E^{r/s} \le a(x) + |C| \lVert u(x) \rVert_E^{r/s}$ $\mu$-a.e., comparison (`MemLp.mono'`) yields $x \mapsto H(x, u(x)) \in L^s(\mu)$.

## 3. Constants, Witness Dependencies, Vacuity, and Definitions in Closure

- **Witness and constant dependencies:** The conclusion `MemLp (fun x => H x (u x)) (ENNReal.ofReal s) μ` is a `Prop` asserting both a.e. strong measurability and finiteness of the $L^s(\mu)$ seminorm; no existential constants are hidden.
- **Vacuity and junk values:** Because `1 ≤ r` and `1 ≤ s`, `ENNReal.ofReal r` and `ENNReal.ofReal s` lie in $[1, \infty)$ and $r/s > 0$, avoiding any degenerate $0$ or $\infty$ exponents.
- **Note vs. Lean & Challenge:** The prose statement in `vault/AnalysisBase/Lp/Nemytskii-Lp.md` matches `AnalysisBase.Lp.memLp_nemytskii` and `Challenges.AnalysisBase.Lp.Nemytskii` exactly.
- **Definitions in closure:** Uses only standard Mathlib definitions (`MeasureTheory.AEStronglyMeasurable`, `MeasureTheory.MemLp`, `Continuous`).

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Nemytskii-Lp`.
