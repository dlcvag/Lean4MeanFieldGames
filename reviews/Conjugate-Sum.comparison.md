Verdict: PASS

Rechecked on 10 December 2026: the Lean statement `AnalysisBase.Convex.conjugate_sum_attained` is unchanged; the note's Statement fixed a typo ("satisfying the qualification condition with $A = \mathrm{id}$") and the Fidelity section now explicitly documents that this is a restricted case of Brezis Exercise 1.23(3) / Theorem 1.12 (adding `CompleteSpace E`, `LowerSemicontinuous f`, and `LowerSemicontinuous g` from `ConvexDualityLecture`, while the library also proves the general form `conjugate_sum_attained_of_continuousAt`), satisfying the restricted-statement conditions of `plan.md` section 7. Every row of the binder table and verdict still holds.

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Brezis (2010, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Chapter 1, Section 1.5, Theorem 1.12 (Fenchel–Rockafellar theorem), pp. 18–19) and Ekeland & Temam (1999, *Convex Analysis and Variational Problems*, Chapter III, Section 4, Theorem 4.1 / Remark 4.2, pp. 58–61; see also Chapter I, Section 5, Theorem 5.6):

- **Standing assumptions**:
  - $E$ is a real Banach space (`[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]`) with topological dual $E^* = \mathcal{L}(E, \mathbb{R})$ (`StrongDual ℝ E`).
- **Quantified variables and hypotheses**:
  - $f, g : E \to [-\infty, +\infty]$ are proper, convex on their effective domains, and lower semicontinuous ($f, g \in \Gamma_0(E)$).
  - Qualification condition: there exists $x_0 \in \operatorname{dom} f \cap \operatorname{dom} g$ such that $g$ is continuous at $x_0$ (`∃ x, f x < ⊤ ∧ g x < ⊤ ∧ ContinuousAt g x`).
  - $p \in E^*$ with $(f + g)^*(p) < +\infty$.
- **Source conclusion**:
  There exists $q \in E^*$ attaining the infimal convolution of $f^*$ and $g^*$ at $p$, such that
  $$(f + g)^*(p) = f^*(p - q) + g^*(q) = (f^* \mathbin{\square} g^*)(p).$$

## 2. Comparison: Source vs. Note vs. Lean

- **Note (`vault/AnalysisBase/Convex/Conjugate-Sum.md`)**: States that for $f, g \in \Gamma_0$ on a Banach space satisfying the qualification condition and $(f + g)^*(p) < +\infty$, $(f + g)^*(p) = \min_q [f^*(p - q) + g^*(q)] = (f^* \mathbin{\square} g^*)(p)$. Matches the source.
- **Lean (`AnalysisBase.Convex.conjugate_sum_attained`)**:
  ```lean
  theorem conjugate_sum_attained {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f g : E → EReal) (hf : IsProper f) (hg : IsProper g)
      (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (hgc : ConvexOn ℝ {x | g x < ⊤} (fun x => (g x).toReal))
      (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
      (hCQ : ∃ x, f x < ⊤ ∧ g x < ⊤ ∧ ContinuousAt g x)
      (p : StrongDual ℝ E) (hp : conjugate (fun x => f x + g x) p < ⊤) :
      ∃ q : StrongDual ℝ E,
        conjugate (fun x => f x + g x) p = conjugate f (p - q) + conjugate g q ∧
        conjugate (fun x => f x + g x) p = infConvolution (conjugate f) (conjugate g) p
  ```
  - Matches both the note and the source.

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `typing` | Carrier type of the ambient space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Standing assumption that $E$ is a normed space (Brezis Ch. 1; Ekeland–Temam Ch. I/III). |
| `[NormedSpace ℝ E]` | `standing` | Standing assumption that $E$ is a real normed vector space. |
| `[CompleteSpace E]` | `standing` | Standing assumption that $E$ is a Banach space (Brezis Ch. 1; Ekeland–Temam Ch. III). |
| `(f : E → EReal)` | `source` | First extended-real function $f$. |
| `(g : E → EReal)` | `source` | Second extended-real function $g$. |
| `(hf : IsProper f)` | `source` | Hypothesis that $f$ is proper. |
| `(hg : IsProper g)` | `source` | Hypothesis that $g$ is proper. |
| `(hfc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Hypothesis that $f$ is convex on its effective domain $\operatorname{dom} f$. |
| `(hgc : ConvexOn ℝ (setOf fun x => g x < ⊤) (fun x => (g x).toReal))` | `source` | Hypothesis that $g$ is convex on its effective domain $\operatorname{dom} g$. |
| `(hfl : LowerSemicontinuous f)` | `source` | Hypothesis that $f$ is lower semicontinuous. |
| `(hgl : LowerSemicontinuous g)` | `source` | Hypothesis that $g$ is lower semicontinuous. |
| `(hCQ : ∃ x, f x < ⊤ ∧ g x < ⊤ ∧ ContinuousAt g x)` | `source` | Qualification condition ($x_0 \in \operatorname{dom} f \cap \operatorname{dom} g$ with $g$ continuous at $x_0$). |
| `(p : StrongDual ℝ E)` | `source` | Dual functional $p \in E^*$. |
| `(hp : conjugate (fun x => f x + g x) p < ⊤)` | `source` | Finiteness hypothesis $(f + g)^*(p) < +\infty$. |

## 4. Constants, Witnesses, and Closure Checks

- **Theorem dependencies of constants/witnesses**: The existential dual witness $q \in E^*$ depends on $f, g, p$, matching the source.
- **Vacuity and junk values**: Non-vacuous; since `hf : IsProper f` and `hg : IsProper g` ensure $f(x) \neq \bot$ and $g(x) \neq \bot$, the sum `f x + g x` never hits the $\top + \bot = \bot$ convention in `EReal`, and `conjugate f` and `conjugate g` never take $\bot$.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤`.
  - `AnalysisBase.Convex.conjugate` (`Fenchel-Conjugate`, audited and passed): `⨆ x : E, ((p x : EReal) - f x)`.
  - `AnalysisBase.Convex.infConvolution` (`Infimal-Convolution`, audited and passed): `⨅ y : E, if f y = ⊤ ∨ g (x - y) = ⊤ then ⊤ else f y + g (x - y)`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No warnings from `mfg.py coherence` for `Conjugate-Sum` (`coherence: 244 notes, 0 problems`).
