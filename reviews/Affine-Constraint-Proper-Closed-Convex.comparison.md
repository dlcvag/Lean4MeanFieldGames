# Fidelity Audit Comparison: `Affine-Constraint-Proper-Closed-Convex`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Sources**:
  - Brezis (`brezisFunctionalAnalysisSobolev2010`), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §1.2 and §1.4, Example 2 (pp. 5–14).
  - Ekeland & Temam (`Ekeland`), *Convex Analysis and Variational Problems*, Chapter I, §2 and §4 (pp. 8–17).
- **Standing assumptions**:
  - $E$ is a real normed vector space with continuous dual $E^*$.
- **Source premises and quantifiers**:
  - Let $S \subseteq E$ be a closed linear subspace, $x_0 \in E$, $\ell \in E^*$, and $c \in \mathbb{R}$.
  - Define $f : E \to [-\infty, +\infty]$ by $f(x) = \ell(x) + c$ if $x - x_0 \in S$ and $+\infty$ otherwise.
- **Source conclusion**:
  - $f$ is proper, lower semicontinuous on $E$, and convex on its effective domain $\operatorname{dom}(f) = \{x \in E \mid f(x) < +\infty\} = x_0 + S$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges` / `lean`)

- **Vault Note (`vault/AnalysisBase/Convex/Affine-Constraint-Proper-Closed-Convex.md`)**:
  States that for a real normed space $E$, closed linear subspace $S \subseteq E$, $x_0 \in E$, $\ell \in E^*$, and $c \in \mathbb{R}$, the functional $f(x) = \ell(x) + c$ for $x - x_0 \in S$ and $+\infty$ otherwise is proper, lower semicontinuous on $E$, and convex in its real values on its finite domain $\{x \mid f(x) < +\infty\}$.
- **Challenge (`Challenges/AnalysisBase/Convex/AffineConstraint.lean`)**:
  ```lean
  theorem affine_constraint_proper_closed_convex {E : Type*} [NormedAddCommGroup E]
      [NormedSpace ℝ E] (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
      (x₀ : E) (ℓ : StrongDual ℝ E) (c : ℝ) :
      let f : E → EReal :=
        fun x => if x - x₀ ∈ S then ((ℓ x + c : ℝ) : EReal) else ⊤
      AnalysisBase.Convex.IsProper f ∧ LowerSemicontinuous f ∧
        ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal)
  ```
- **Mathematical Fidelity & Edge Cases**:
  - Exact match between source, note, and Lean (and proved in `lean/AnalysisBase/Convex/AffineConstraint.lean`).
  - Since `f` never takes `⊥` (`IsProper f`), on the domain `{x | f x < ⊤}` we have `x - x₀ ∈ S` and `f x = ((ℓ x + c : ℝ) : EReal)`, so `(f x).toReal = ℓ x + c` is never evaluated at `⊤` or `⊥` in `ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal)`.
  - Non-vacuity: $S = \bot$ (or $S = \top$), $x_0 = 0$, $\ell = 0$, $c = 0$ on $E = \mathbb{R}$ satisfy all hypotheses.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `source` | Ambient real normed space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$. |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$. |
| `(S : Submodule ℝ E)` | `source` | Linear subspace $S \subseteq E$. |
| `(hS : IsClosed (S : Set E))` | `source` | Closedness of $S \subseteq E$, required for lower semicontinuity of $f$. |
| `(x₀ : E)` | `source` | Translation vector $x_0 \in E$. |
| `(ℓ : StrongDual ℝ E)` | `source` | Continuous linear functional $\ell \in E^*$ in the affine cost. |
| `(c : ℝ)` | `source` | Constant shift $c \in \mathbb{R}$ in the affine cost. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is a conjunction of three propositions depending on `E`, `S`, `x₀`, `ℓ`, and `c`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (in `lean/AnalysisBase/Spec/Convex/Basic.lean`), audited in `Proper-Function`.
  - Mathlib definitions: `NormedAddCommGroup`, `NormedSpace`, `Submodule`, `IsClosed`, `StrongDual`, `EReal`, `EReal.toReal`, `LowerSemicontinuous`, `ConvexOn`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
