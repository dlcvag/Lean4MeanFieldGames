# Fidelity Audit Comparison: `BV-Right-Limit-Stieltjes-Measure`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy`), *Measure Theory and Fine Properties of Functions*, §5.10.1 ("BV functions of one variable", pp. 245–247; 1st ed. pp. 217–219), and Ambrosio, Fusco, & Pallara (2000), §3.2, Theorem 3.28.
- **Premises**:
  - $f : \mathbb{R} \to \mathbb{R}$ is a scalar function of bounded pointwise variation on $\mathbb{R}$ ($V(f, \mathbb{R}) < \infty$).
  - $f^+ : \mathbb{R} \to \mathbb{R}$, defined by $f^+(t) = \lim_{s \downarrow t} f(s)$, is the right-limit function of $f$ (which exists everywhere on $\mathbb{R}$ and also has bounded pointwise variation on $\mathbb{R}$).
- **Conclusion and quantifiers**:
  - For every such $f : \mathbb{R} \to \mathbb{R}$, the Lebesgue–Stieltjes signed measure $\mu_{f^+}$ associated with the right-continuous normalization $f^+$ equals the Lebesgue–Stieltjes signed measure $\mu_f$ associated with $f$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/BV-Right-Limit-Stieltjes-Measure.md`)**:
  States that for $f : \mathbb{R} \to \mathbb{R}$ of bounded pointwise variation on $\mathbb{R}$, its right-limit function $f^+(t) = \lim_{s \downarrow t} f(s)$ has bounded pointwise variation and the signed Stieltjes measures of $f^+$ and $f$ are equal.
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/Sectional.lean`)**:
  ```lean
  theorem bv_rightLim_vectorMeasure {f : ℝ → ℝ}
      (hf : BoundedVariationOn f univ) :
      hf.rightLim.vectorMeasure = hf.vectorMeasure
  ```
- **Mathematical Fidelity & Edge Cases**:
  - In Mathlib (`Mathlib.Topology.EMetricSpace.BoundedVariation` and `Mathlib.MeasureTheory.VectorMeasure.BoundedVariation`), `hf.rightLim` has type `BoundedVariationOn (Function.rightLim f) Set.univ`, and `BoundedVariationOn.vectorMeasure` constructs the Borel signed measure (`VectorMeasure ℝ ℝ`) satisfying `μ (Ioc a b) = Function.rightLim g b - Function.rightLim g a` for $a \le b$.
  - Since taking right limits is idempotent on functions of bounded variation (`Function.rightLim (Function.rightLim f) = Function.rightLim f`), `hf.rightLim.vectorMeasure` and `hf.vectorMeasure` agree on all half-open intervals `Ioc a b` (and closed intervals `Icc a b`), and by uniqueness of Borel finite signed measures on $\mathbb{R}$ they are equal (`hf.rightLim.vectorMeasure = hf.vectorMeasure`).
  - No vacuity, junk-value dependence, or weakened target is present.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{f : ℝ → ℝ}` | `source` | Real-valued function on $\mathbb{R}$. |
| `(hf : BoundedVariationOn f Set.univ)` | `source` | Bounded pointwise variation of $f$ on $\mathbb{R}$, also used to form `hf.rightLim` and `hf.vectorMeasure`. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is an equality of `VectorMeasure ℝ ℝ` objects determined by `f` and `hf`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - Uses only Mathlib definitions: `BoundedVariationOn`, `Set.univ`, `BoundedVariationOn.rightLim` (for `Function.rightLim f`), and `BoundedVariationOn.vectorMeasure`. No project-defined structures or definitions appear in the signature.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
