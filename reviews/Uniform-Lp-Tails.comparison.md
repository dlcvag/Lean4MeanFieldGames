Verdict: PASS

## 1. Source premises and quantifiers (reconstructed before reading note or Lean)

In Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Chapter 4, Section 4.5, Corollary 4.27, condition (27) (p. 113):
- **Standing context**: $\mathbb{R}^d$ equipped with Lebesgue measure, $1 \le p < \infty$, and a family $\mathcal{F}$ of measurable functions on $\mathbb{R}^d$.
- **Condition (27)**: For every $\varepsilon > 0$ there exists a bounded measurable set $\omega \subset \mathbb{R}^d$ (equivalently, a closed ball $\overline{B(0, R)}$ of radius $R > 0$) such that
  $$\|f\|_{L^p(\mathbb{R}^d \setminus \omega)} < \varepsilon \quad \forall f \in \mathcal{F}.$$

## 2. Binder and hypothesis classification

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Dimension $d$ of the Euclidean domain $\mathbb{R}^d$. |
| `{ι : Type u_1}` | `source` | Index type of the family $(f_i)_{i \in \iota}$. |
| `{E : Type u_2}` | `ruled` | Target space $E$, generalized from $\mathbb{R}$ to a normed additive commutative group (`docs/SPEC_CHANGES.md`, `Uniform-Lp-Tails`, and `plan.md` section 14); `eLpNorm` depends only on the pointwise norm of $f_i(x)$ in $E$. |
| `[NormedAddCommGroup E]` | `ruled` | Normed group structure on $E$ (`docs/SPEC_CHANGES.md`, `Uniform-Lp-Tails`, and `plan.md` section 14). |
| `(p : ENNReal)` | `source` | Exponent $p \in [0, \infty]$ (`docs/SPEC_CHANGES.md`, `Uniform-Lp-Tails` documents the full `[0, ∞]` behavior in the note). |
| `(f : ι → EuclideanSpace ℝ (Fin d) → E)` | `source` | Indexed family of functions $f_i : \mathbb{R}^d \to E$. |

## 3. Five-part definition check

1. **Body**: **PASS** — `∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ i, eLpNorm (f i) p (volume.restrict (Metric.closedBall 0 R)ᶜ) < ENNReal.ofReal ε` matches the note statement and Brezis's condition (27) (since every bounded measurable set $\omega \subset \mathbb{R}^d$ is contained in $\overline{B(0, R)}$ for some $R > 0$ and $L^p$ seminorms are monotone in the domain).
2. **Carrier or type**: **PASS** — Predicate in `Prop` on `(p : ℝ≥0∞)` and `(f : ι → EuclideanSpace ℝ (Fin d) → E)`.
3. **Well-definedness (representative independence)**: **PASS** — `MeasureTheory.eLpNorm` is invariant under almost everywhere equality on `(Metric.closedBall 0 R)ᶜ`.
4. **Characterization of source meaning**: **PASS** — Characterizes Brezis Corollary 4.27 condition (27) for $1 \le p < \infty$, and the note explicitly states the exact behavior of `eLpNorm` across all $0 \le p \le \infty$ and for non-a.e.-strongly-measurable functions.
5. **Dependence on arbitrary choice or junk values**: **PASS** — Uses no `Classical.choose`. On functions that are not a.e. strongly measurable on $\{x : \|x\| > R\}$, `eLpNorm` evaluates to $\top$, which cannot be `< ENNReal.ofReal ε`, so non-measurable functions are rejected rather than accepted via a zero junk value; the $p = 0$ behavior is explicitly documented in the note and verified in `lean/AnalysisBase/Lp/TailsExamples.lean`.

## 4. Mechanical checks

- `mfg.py coherence`: 0 warnings or problems.
