Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Gomes–Ricciardi (`gomesTimeDependentFirstOrder2024`, `final_version.tex`, Section 2, equations (2.6), Lemma 2.1, Assumption 2.1 Item 2, and Remark 2.1, lines 551–636; see also Rockafellar, *Convex Analysis*, Theorems 26.5–26.6, pp. 258–260):

- **Standing assumptions**:
  - Euclidean space $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) is identified with its dual via the Euclidean inner product $p \mapsto \langle p, \cdot \rangle$ (`innerSL ℝ p`).
- **Quantified variables and hypotheses**:
  - $d \in \mathbb{N}$ is the dimension.
  - $H : \mathbb{R}^d \to \mathbb{R}$ is a real-valued Hamiltonian.
  - $r \in \mathbb{R}$ with $r > 1$ and $C \in \mathbb{R}$ with $C > 0$.
  - $H$ is strictly convex on $\mathbb{R}^d$.
  - $H$ is differentiable on $\mathbb{R}^d$.
  - $H$ satisfies the superlinear coercivity lower bound $C^{-1}\|x\|^r - C \le H(x)$ for all $x \in \mathbb{R}^d$.
- **Source conclusion**:
  1. The Fenchel conjugate $H^*(p) = \sup_{x \in \mathbb{R}^d} (\langle p, x \rangle - H(x))$ is finite everywhere on $\mathbb{R}^d$ and strictly convex on $\mathbb{R}^d$.
  2. For every $p \in \mathbb{R}^d$, there exists a unique optimizer $x \in \mathbb{R}^d$ attaining the supremum $H^*(p) = \langle p, x \rangle - H(x)$, and at this $x$ the Fréchet derivatives satisfy $DH(x) = \langle p, \cdot \rangle$ and $DH^*(p) = \langle x, \cdot \rangle$ (i.e., $\nabla H^*(p) = x = (\nabla H)^{-1}(p)$).

## 2. Comparison: Source vs. Note vs. Lean

- **Note (`vault/AnalysisBase/Convex/Conjugate-Optimizer.md`)**: Accurately states the hypotheses ($d \in \mathbb{N}$, $r > 1$, $C > 0$, $H : \mathbb{R}^d \to \mathbb{R}$ differentiable and strictly convex on $\mathbb{R}^d$ with $C^{-1}\|x\|^r - C \le H(x)$) and the conclusion ($H^*$ is strictly convex on $\mathbb{R}^d$, and for each $p \in \mathbb{R}^d$ there is a unique $x$ with $H^*(p) = \langle p, x \rangle - H(x)$, $DH(x) = \langle p, \cdot \rangle$, and $DH^*(p) = \langle x, \cdot \rangle$).
- **Lean (`AnalysisBase.Convex.conjugate_optimizer`)**:
  ```lean
  theorem conjugate_optimizer {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
      (r C : ℝ) (hr : 1 < r) (hC : 0 < C)
      (hstrict : StrictConvexOn ℝ univ H) (hdiff : Differentiable ℝ H)
      (hlower : ∀ x, C⁻¹ * ‖x‖ ^ r - C ≤ H x) :
      StrictConvexOn ℝ univ (fun p =>
        (conjugate (fun x => (H x : EReal)) (innerSL ℝ p)).toReal) ∧
      ∀ p, ∃! x, conjugate (fun y => (H y : EReal)) (innerSL ℝ p) =
        ((inner ℝ p x - H x : ℝ) : EReal) ∧
        HasFDerivAt H (innerSL ℝ p) x ∧
        HasFDerivAt (fun q =>
          (conjugate (fun y => (H y : EReal)) (innerSL ℝ q)).toReal)
          (innerSL ℝ x) p
  ```
  - Matches both the note and the source. Because the second conjunct establishes for every $p$ that `conjugate (fun y => (H y : EReal)) (innerSL ℝ p) = ((inner ℝ p x - H x : ℝ) : EReal)`, the extended-real conjugate is a coerced finite real number at every $p \in \mathbb{R}^d$, so `.toReal` is never applied to `⊥` or `⊤`.

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Euclidean dimension $d$ (`final_version.tex`, Lemma 2.1, line 589). |
| `(H : EuclideanSpace ℝ (Fin d) → ℝ)` | `source` | Hamiltonian $H : \mathbb{R}^d \to \mathbb{R}$. |
| `(r : ℝ)` | `source` | Coercivity exponent $r$ (`final_version.tex`, Assumption 2.1, line 605). |
| `(C : ℝ)` | `source` | Coercivity constant $C$ (`final_version.tex`, Assumption 2.1, line 605). |
| `(hr : 1 < r)` | `source` | Superlinearity hypothesis $r > 1$ (`final_version.tex`, line 605). |
| `(hC : 0 < C)` | `source` | Positivity hypothesis $C > 0$ (`final_version.tex`, line 605). |
| `(hstrict : StrictConvexOn ℝ univ H)` | `source` | Strict convexity of $H$ on $\mathbb{R}^d$ (`final_version.tex`, lines 589, 611). |
| `(hdiff : Differentiable ℝ H)` | `source` | Differentiability of $H$ on $\mathbb{R}^d$ (`final_version.tex`, lines 589, 611). |
| `(hlower : ∀ x, C⁻¹ * ‖x‖ ^ r - C ≤ H x)` | `source` | Coercive lower bound $C^{-1}\|x\|^r - C \le H(x)$ (`final_version.tex`, line 614). |

## 4. Constants, Witnesses, and Closure Checks

- **Theorem dependencies of constants/witnesses**: For each $p \in \mathbb{R}^d$, the unique optimizer $x \in \mathbb{R}^d$ depends on $H$ and $p$, matching $x = \nabla H^*(p) = (\nabla H)^{-1}(p)$ in the source.
- **Vacuity and junk values**: Non-vacuous; `HasFDerivAt` asserts differentiability and the exact Fréchet derivative (unlike `fderiv`), and the `EReal` equality `conjugate ... = ((inner ℝ p x - H x : ℝ) : EReal)` guarantees finiteness of the conjugate everywhere before `.toReal` is used.
- **Definitions in closure**:
  - `AnalysisBase.Convex.conjugate` (`Fenchel-Conjugate`, audited and passed): `⨆ x : E, ((p x : EReal) - f x)`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No warnings from `mfg.py coherence` for `Conjugate-Optimizer` (`coherence: 244 notes, 0 problems`).
