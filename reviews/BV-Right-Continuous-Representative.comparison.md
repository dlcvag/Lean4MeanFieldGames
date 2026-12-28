# Fidelity Audit Comparison: `BV-Right-Continuous-Representative`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From Evans & Gariepy (2015), *Measure Theory and Fine Properties of Functions*, Section 5.10.1 ("BV functions of one variable", Theorem 5.21 and pp. 245–247), together with Ambrosio, Fusco, & Pallara (2000), *Functions of Bounded Variation and Free Discontinuity Problems*, Section 3.2 ("Functions of bounded variation of one variable", Theorem 3.28, pp. 136–137):

- **Premises**:
  - $f : \mathbb{R} \to \mathbb{R}$ is a function of bounded pointwise variation on $\mathbb{R}$ (i.e., $V(f, \mathbb{R}) < \infty$).
- **Conclusion and Quantifiers**:
  - There exists a function $g : \mathbb{R} \to \mathbb{R}$ (specifically the right-limit representative $g(t) = f(t+) = \lim_{s \downarrow t} f(s)$) such that:
    1. $g$ has bounded pointwise variation on $\mathbb{R}$,
    2. $f = g$ Lebesgue almost everywhere on $\mathbb{R}$ (since a function of bounded variation on $\mathbb{R}$ has at most countably many points of discontinuity),
    3. $g$ is right-continuous at every $t \in \mathbb{R}$,
    4. For every open interval $(a, b) \subset \mathbb{R}$, the total variation of the Lebesgue–Stieltjes signed measure $\mu_f = Df$ on $(a, b)$ coincides with the pointwise variation $V(g, (a, b))$ of the right-continuous representative $g$ on $(a, b)$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/BV-Right-Continuous-Representative.md`)**:
  States that for every function $f : \mathbb{R} \to \mathbb{R}$ of bounded variation on $\mathbb{R}$, there exists a right-continuous function $g : \mathbb{R} \to \mathbb{R}$ of bounded variation on $\mathbb{R}$ such that $f = g$ almost everywhere with respect to Lebesgue measure and, for every $a, b \in \mathbb{R}$, the variation of the Stieltjes signed measure associated with $f$ on $(a, b)$ equals the pointwise variation of $g$ on $(a, b)$.
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/Sectional.lean`)**:
  ```lean
  theorem bv_exists_right_continuous_representative {f : ℝ → ℝ}
      (hf : BoundedVariationOn f univ) :
      ∃ g : ℝ → ℝ, BoundedVariationOn g univ ∧ f =ᵐ[volume] g ∧
        (∀ t : ℝ, ContinuousWithinAt g (Ici t) t) ∧
        ∀ a b : ℝ, hf.vectorMeasure.variation (Ioo a b) = eVariationOn g (Ioo a b)
  ```
- **Mathematical Fidelity & Edge Cases**:
  - Taking $g(t) = \lim_{s \to t^+} f(s)$ (`hf.rightLim`), $g$ is right-continuous at every $t \in \mathbb{R}$ (`ContinuousWithinAt g (Ici t) t`) and has bounded variation on `univ` (`hf.rightLim_boundedVariationOn`).
  - Because $f$ is a difference of monotone functions on $\mathbb{R}$, its set of discontinuity points is countable and hence Lebesgue null, so $f(t) = g(t)$ for Lebesgue-a.e. $t \in \mathbb{R}$ (`f =ᵐ[volume] g`).
  - In Mathlib (`Mathlib.MeasureTheory.Function.BoundedVariation`), `hf.vectorMeasure` is constructed directly from `hf.rightLim` via Stieltjes functions, and for any right-continuous function $g$ of bounded variation, the total variation measure of its Stieltjes signed measure on an open interval $(a, b)$ equals `eVariationOn g (Ioo a b)`.
  - For $a \ge b$, `Ioo a b = ∅`, and both `hf.vectorMeasure.variation ∅` and `eVariationOn g ∅` equal `0 : ℝ≥0∞`, so the equality holds for all $a, b \in \mathbb{R}$ without needing $a < b$.
  - No junk-value leakage, vacuity, or weakened conclusion is present.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{f : ℝ → ℝ}` | `source` | Real-valued function on $\mathbb{R}$. |
| `(hf : BoundedVariationOn f Set.univ)` | `source` | Bounded pointwise variation of $f$ on $\mathbb{R}$. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Witness dependencies**:
  - The existential witness `g : ℝ → ℝ` depends only on `f` (and `hf`). This matches the source (`g(t) = f(t+)`).
- **Definitions in closure**:
  - Uses only Mathlib definitions: `BoundedVariationOn`, `Set.univ`, `Filter.EventuallyEq` (`=ᵐ[volume]`), `MeasureTheory.volume`, `ContinuousWithinAt`, `Set.Ici`, `Set.Ioo`, `BoundedVariationOn.vectorMeasure`, `MeasureTheory.VectorMeasure.variation`, and `eVariationOn`. No project-defined structures or definitions appear in the signature.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- Running `python3 tools/mfg.py coherence` reports: `coherence: 244 notes, 0 problems`.
