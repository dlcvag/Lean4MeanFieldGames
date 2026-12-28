Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Ekeland & Temam (1999, *Convex Analysis and Variational Problems*, Chapter I, Section 4.1, formulas (4.7)–(4.9), p. 17) and Brezis (2010, Chapter 1, Section 1.4, pp. 13–16):

- **Standing assumptions**:
  - $E$ is a real normed vector space with topological dual $E^* = \mathcal{L}(E, \mathbb{R})$ (`StrongDual ℝ E`).
  - $f : E \to [-\infty, +\infty]$ is a proper function (`hf : IsProper f`).
- **Quantified variables and hypotheses**:
  - $f : E \to [-\infty, +\infty]$ is proper.
  - $a \in E$.
  - $b, p \in E^*$.
  - $c \in \mathbb{R}$.
- **Source conclusion**:
  For $K(x) = f(x - a) + \langle b, x \rangle + c$, its Fenchel conjugate at $p \in E^*$ is
  $$K^*(p) = f^*(p - b) + \langle p - b, a \rangle - c.$$

## 2. Comparison: Source vs. Note vs. Lean

- **Note (`vault/AnalysisBase/Convex/Conjugate-Translation.md`)**: States that if for proper $f$, $K(x) = f(x - a) + b(x) + c$, then $K^*(p) = f^*(p - b) + (p - b)(a) - c$. Matches the source.
- **Lean (`AnalysisBase.Convex.conjugate_translate_add_linear`)**:
  ```lean
  theorem conjugate_translate_add_linear {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (a : E) (b p : StrongDual ℝ E) (c : ℝ) :
      conjugate (fun x => f (x - a) + (b x : EReal) + (c : EReal)) p =
        conjugate f (p - b) + ((p - b) a : EReal) - (c : EReal)
  ```
  - Matches both the note and the source.

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `typing` | Carrier type of the ambient space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Standing assumption that $E$ is a normed space (Ekeland–Temam Ch. I; Brezis Ch. 1). |
| `[NormedSpace ℝ E]` | `standing` | Standing assumption that $E$ is a real normed vector space. |
| `(f : E → EReal)` | `source` | Extended-real function $f$. |
| `(hf : IsProper f)` | `standing` | Standing assumption that $f$ is proper (never $\bot$ and finite somewhere). |
| `(a : E)` | `source` | Translation vector $a \in E$. |
| `(b : StrongDual ℝ E)` | `source` | Linear perturbation $b \in E^*$. |
| `(p : StrongDual ℝ E)` | `source` | Dual evaluation point $p \in E^*$. |
| `(c : ℝ)` | `source` | Constant shift $c \in \mathbb{R}$. |

## 4. Constants, Witnesses, and Closure Checks

- **Theorem dependencies of constants/witnesses**: The conclusion is an exact identity in `EReal` with no existential witnesses or constants.
- **Vacuity and junk values**: Non-vacuous; because `hf : IsProper f` ensures $f(x - a) \neq \bot$ and `conjugate f (p - b) ≠ ⊥` (`conjugate_ne_bot`), adding/subtracting coerced finite reals `(b x : EReal)`, `((p - b) a : EReal)`, and `(c : EReal)` never triggers $\top + \bot = \bot$ in `EReal`.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (`Proper-Function`, audited and passed): `(∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤`.
  - `AnalysisBase.Convex.conjugate` (`Fenchel-Conjugate`, audited and passed): `⨆ x : E, ((p x : EReal) - f x)`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No warnings from `mfg.py coherence` for `Conjugate-Translation` (`coherence: 244 notes, 0 problems`).
