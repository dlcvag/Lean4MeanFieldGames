Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

In Ekeland & Temam (1999, *Convex Analysis and Variational Problems*, Chapter I, Section 4.1, formulas (4.4)–(4.9) and Example 4.3, pp. 17–18, and Proposition 4.2 / Remark 4.1, pp. 19–20), as applied to power-growing Hamiltonians in Gomes–Ricciardi (`final_version.tex`, Assumption 2.1 Item 2 and Remark 2.1, lines 610–615 and 634–636):

- **Standing assumptions**:
  - $E$ is a real normed vector space with topological dual $E^* = \mathcal{L}(E, \mathbb{R})$ (`StrongDual ℝ E`) equipped with the operator norm $\|p\|$.
- **Quantified variables and hypotheses**:
  - $Z$ is a parameter set.
  - $H : Z \times E \to \mathbb{R}$ is a family of functions.
  - $r \in \mathbb{R}$ with $r > 1$, and its Hölder conjugate exponent $r' = r / (r - 1)$.
  - $C \in \mathbb{R}$ with $C > 0$.
  - For all $z \in Z$ and $x \in E$,
    $$C^{-1}\|x\|^r - C \le H(z, x) \le C(\|x\|^r + 1).$$
- **Source conclusion**:
  There exists a constant $K > 0$ (uniform in $z \in Z$ and $p \in E^*$) such that for all $z \in Z$ and $p \in E^*$,
  $$K^{-1}\|p\|^{r'} - K \le (H(z, \cdot))^*(p) \le K(\|p\|^{r'} + 1),$$
  where $r' = r / (r - 1)$.

## 2. Comparison: Source vs. Note vs. Lean

- **Note (`vault/AnalysisBase/Convex/Conjugate-Power-Bounds.md`)**: States that for any parameter set $Z$, real normed space $E$, $H : Z \times E \to \mathbb{R}$, $r > 1$, and $C > 0$ satisfying $C^{-1}\|x\|^r - C \le H(z, x) \le C(\|x\|^r + 1)$, there is a constant $K > 0$ such that $K^{-1}\|p\|^{r'} - K \le H_z^*(p) \le K(\|p\|^{r'} + 1)$ for all $z \in Z$ and $p \in E^*$, with $r' = r / (r - 1)$. Matches the source.
- **Lean (`AnalysisBase.Convex.conjugate_power_bounds`)**:
  ```lean
  theorem conjugate_power_bounds {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (H : Z → E → ℝ) (r C : ℝ) (hr : 1 < r) (hC : 0 < C)
      (hbound : ∀ z x, C⁻¹ * ‖x‖ ^ r - C ≤ H z x ∧
        H z x ≤ C * (‖x‖ ^ r + 1)) :
      ∃ K : ℝ, 0 < K ∧ ∀ z (p : StrongDual ℝ E),
        ((K⁻¹ * ‖p‖ ^ (r / (r - 1)) - K : ℝ) : EReal) ≤
          conjugate (fun x => (H z x : EReal)) p ∧
        conjugate (fun x => (H z x : EReal)) p ≤
          ((K * (‖p‖ ^ (r / (r - 1)) + 1) : ℝ) : EReal)
  ```
  - Matches both the note and the source.

## 3. Table of Binders and Hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{Z : Type*}` | `ruled` | General parameter type allowed by `plan.md` section 14 where no geometry on $Z$ enters. Independent proof sketch: the constant $K$ constructed from the conjugate of $x \mapsto C^{\pm 1} r (\|x\|^r / r) \mp C$ depends only on $r$ and $C$, so the comparison holds pointwise for every index $z \in Z$ without any topological or algebraic structure on $Z$. |
| `{E : Type*}` | `typing` | Carrier type of the ambient normed space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Standing assumption that $E$ is a normed space (Ekeland–Temam Ch. I). |
| `[NormedSpace ℝ E]` | `standing` | Standing assumption that $E$ is a real normed vector space. |
| `(H : Z → E → ℝ)` | `source` | Parameterized family of functions $H(z, x)$. |
| `(r : ℝ)` | `source` | Primal growth exponent $r$. |
| `(C : ℝ)` | `source` | Primal growth constant $C$. |
| `(hr : 1 < r)` | `source` | Hypothesis $r > 1$. |
| `(hC : 0 < C)` | `source` | Hypothesis $C > 0$. |
| `(hbound : ∀ z x, C⁻¹ * ‖x‖ ^ r - C ≤ H z x ∧ H z x ≤ C * (‖x‖ ^ r + 1))` | `source` | Uniform two-sided power growth hypothesis. |

## 4. Constants, Witnesses, and Closure Checks

- **Theorem dependencies of constants/witnesses**: The existential witness `K : ℝ` is quantified before `∀ z (p : StrongDual ℝ E)`, ensuring that $K > 0$ is uniform across all parameters $z \in Z$ and dual functionals $p \in E^*$, matching the source.
- **Vacuity and junk values**: Non-vacuous; `‖p‖ ≥ 0` and `r / (r - 1) > 0`, so `‖p‖ ^ (r / (r - 1))` is well-defined and finite.
- **Definitions in closure**:
  - `AnalysisBase.Convex.conjugate` (`Fenchel-Conjugate`, audited and passed): `⨆ x : E, ((p x : EReal) - f x)`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No warnings from `mfg.py coherence` for `Conjugate-Power-Bounds` (`coherence: 244 notes, 0 problems`).
