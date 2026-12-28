# Fidelity Audit Comparison: `Affine-Minorant-Representation`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Sources**:
  - Ekeland & Temam (`Ekeland`), *Convex Analysis and Variational Problems*, Chapter I, §3.1, Proposition 3.1 (pp. 14–15).
  - Brezis (`brezisFunctionalAnalysisSobolev2010`), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §1.4, proof of Theorem 1.10 (pp. 12–13).
- **Standing assumptions**:
  - $E$ is a real normed vector space with continuous dual $E^*$.
- **Source premises and quantifiers**:
  - Let $f : E \to [-\infty, +\infty]$ be proper ($\forall x,\, f(x) \ne -\infty$ and $\operatorname{dom}(f) \ne \emptyset$), convex, and lower semicontinuous on $E$ ($f \in \Gamma_0(E)$), and let $x \in E$.
- **Source conclusion**:
  - $f(x)$ equals the supremum in $[-\infty, +\infty]$ over all continuous affine minorants of $f$:
    $$
    f(x) = \sup \left\{ \langle p, x \rangle - c \;\middle|\; p \in E^*,\, c \in \mathbb{R},\, \forall y \in E,\, \langle p, y \rangle - c \le f(y) \right\}.
    $$

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges` / `lean`)

- **Vault Note (`vault/AnalysisBase/Convex/Affine-Minorant-Representation.md`)**:
  States that for $f \in \Gamma_0$ on a real normed space $E$ and $x \in E$, $f(x)$ is the extended supremum of the values at $x$ of all continuous real affine minorants of $f$.
- **Challenge (`Challenges/AnalysisBase/Convex/Biconjugation.lean`)**:
  ```lean
  theorem affine_minorant_representation {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (hl : LowerSemicontinuous f) (x : E) :
      f x = ⨆ (p : StrongDual ℝ E) (c : ℝ)
        (_ : ∀ y, ((p y - c : ℝ) : EReal) ≤ f y), ((p x - c : ℝ) : EReal)
  ```
- **Mathematical Fidelity & Edge Cases**:
  - Exact match with Proposition 3.1 of Ekeland & Temam (Ch. I, §3.1, p. 14) and proved in `lean/AnalysisBase/Convex/Biconjugation.lean`.
  - Because `hf : IsProper f` ensures $f(y) \ne \bot$ everywhere, on the set `{x | f x < ⊤}` the function $f$ is finite real, so `(f x).toReal` in `hc` never evaluates `toReal` at `⊤` or `⊥`.
  - Non-vacuity: $f = 0$ on $E = \mathbb{R}$ satisfies all hypotheses.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `source` | Ambient real normed space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$. |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$. |
| `(f : E → EReal)` | `source` | Extended-real-valued function $f : E \to [-\infty, +\infty]$. |
| `(hf : IsProper f)` — `∀ x, f x ≠ ⊥` | `source` | Properness of $f$: never $-\infty$ (Ekeland & Temam Ch. I, Prop. 3.1). |
| `(hf : IsProper f)` — `∃ x, f x ≠ ⊤` | `source` | Properness of $f$: nonempty effective domain (Ekeland & Temam Ch. I, Prop. 3.1). |
| `(hc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Convexity of $f$ on its effective domain. |
| `(hl : LowerSemicontinuous f)` | `source` | Lower semicontinuity of $f$. |
| `(x : E)` | `source` | Point $x \in E$ at which $f(x)$ is represented. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is an equality in `EReal` depending on `E`, `f`, and `x`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (in `lean/AnalysisBase/Spec/Convex/Basic.lean`), audited in `Proper-Function`.
  - Mathlib definitions: `NormedAddCommGroup`, `NormedSpace`, `StrongDual`, `EReal`, `EReal.toReal`, `ConvexOn`, `LowerSemicontinuous`, `iSup`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
