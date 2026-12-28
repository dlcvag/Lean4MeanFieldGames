Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Brezis (2010, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Chapter 1, Section 1.3, Lemma 1.5, p. 11) and Ekeland & Temam (1999, *Convex Analysis and Variational Problems*, Chapter I, Section 2.1, Proposition 2.2, p. 8):

- **Standing assumptions**:
  - $E$ is a real normed vector space.
- **Quantified variables and hypotheses**:
  - $f : E \to [-\infty, +\infty]$ is a proper function (`hf : IsProper f`, i.e., $f$ never takes the value $-\infty$ and is finite somewhere).
- **Source conclusion**:
  $f$ is convex on its effective domain $\operatorname{dom} f = \{x \in E : f(x) < +\infty\}$ if and only if its real epigraph $\operatorname{epi} f = \{(x, t) \in E \times \mathbb{R} : f(x) \le t\}$ is a convex subset of $E \times \mathbb{R}$.

## 2. Comparison: Source vs. Note vs. Lean

- **Note (`vault/AnalysisBase/Convex/Convexity-Epigraph.md`)**: States that for proper $f$, finite-domain convexity is equivalent to convexity of $\{(x, t) \in E \times \mathbb{R} : f(x) \le t\}$. Matches the source.
- **Lean (`AnalysisBase.Convex.convexOn_iff_convex_real_epigraph`)**:
  ```lean
  theorem convexOn_iff_convex_real_epigraph {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
      ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal) ↔
        Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)}
  ```
  - Matches both the note and the source.

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `typing` | Carrier type of the ambient space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Standing assumption that $E$ is a normed space (Brezis Ch. 1; Ekeland–Temam Ch. I). |
| `[NormedSpace ℝ E]` | `standing` | Standing assumption that $E$ is a real normed vector space. |
| `(f : E → EReal)` | `source` | Extended-real function $f$. |
| `(hf : IsProper f)` | `source` | Hypothesis that $f$ is proper (never $\bot$ and finite somewhere). |

## 4. Constants, Witnesses, and Closure Checks

- **Theorem dependencies of constants/witnesses**: The conclusion is a logical equivalence (`↔`) with no existential witnesses or constants.
- **Vacuity and junk values**: Non-vacuous; because `hf : IsProper f` ensures $f(x) \neq \bot$ everywhere, on $\operatorname{dom} f = \{x \mid f(x) < \top\}$ the value $f(x)$ is finite and `(f x).toReal` is its exact real value.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No warnings from `mfg.py coherence` for `Convexity-Epigraph` (`coherence: 244 notes, 0 problems`).
