Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Brezis (2010, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Chapter 1, Section 1.4, p. 13) and Ekeland & Temam (1999, *Convex Analysis and Variational Problems*, Chapter I, Section 4.1, p. 17):

- **Standing assumptions**:
  - $E$ is a real normed vector space with topological dual $E^* = \mathcal{L}(E, \mathbb{R})$ (`StrongDual ℝ E`).
  - $f : E \to (-\infty, +\infty]$ is a proper function (never takes the value $-\infty$ and is not identically $+\infty$; Brezis Section 1.4, p. 13).
- **Quantified variables and hypotheses**:
  - $f : E \to [-\infty, +\infty]$ is proper (`hf : IsProper f`).
- **Source conclusion**:
  The Fenchel conjugate $f^* : E^* \to (-\infty, +\infty]$ is convex on $E^*$ (even when $f$ is not convex), meaning its effective domain $\operatorname{dom} f^* = \{p \in E^* : f^*(p) < +\infty\}$ is convex and $f^*$ satisfies the convexity inequality on $\operatorname{dom} f^*$.

## 2. Comparison: Source vs. Note vs. Lean

- **Note (`vault/AnalysisBase/Convex/Conjugate-Convex.md`)**: States that the conjugate of proper $f$ is convex on its finite domain, which may be empty. Matches the source.
- **Lean (`AnalysisBase.Convex.conjugate_convex`)**:
  ```lean
  theorem conjugate_convex {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
      ConvexOn ℝ {p | conjugate f p < ⊤} (fun p => (conjugate f p).toReal)
  ```
  - Matches both the note and the source. Because `hf : IsProper f` implies `conjugate f p ≠ ⊥` for all $p \in E^*$ (`conjugate_ne_bot`), `conjugate f p` is finite on `{p | conjugate f p < ⊤}`, so `(conjugate f p).toReal` is its exact real value on that domain.

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `typing` | Carrier type of the ambient space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Standing assumption that $E$ is a normed space (Brezis Ch. 1; Ekeland–Temam Ch. I). |
| `[NormedSpace ℝ E]` | `standing` | Standing assumption that $E$ is a real normed vector space. |
| `(f : E → EReal)` | `source` | Extended-real function $f$. |
| `(hf : IsProper f)` | `standing` | Standing assumption in Brezis §1.4 (p. 13) and the note that $f$ is proper. |

## 4. Constants, Witnesses, and Closure Checks

- **Theorem dependencies of constants/witnesses**: The conclusion `ConvexOn ℝ {p | conjugate f p < ⊤} (fun p => (conjugate f p).toReal)` is a property of `conjugate f` with no existential constants or witnesses.
- **Vacuity and junk values**: Non-vacuous; `EReal.toReal` is evaluated in `ConvexOn` only at points $p \in \{p \mid \operatorname{conjugate} f\, p < \top\}$ (and combinations thereof, which also lie in `{p | conjugate f p < ⊤}` by the first conjunct of `ConvexOn`), where `conjugate f p` is neither `⊥` nor `⊤`.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤`.
  - `AnalysisBase.Convex.conjugate` (`Fenchel-Conjugate`, audited and passed): `⨆ x : E, ((p x : EReal) - f x)`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No warnings from `mfg.py coherence` for `Conjugate-Convex` (`coherence: 244 notes, 0 problems`).
