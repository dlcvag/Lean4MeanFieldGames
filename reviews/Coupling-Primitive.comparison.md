# Fidelity Audit Comparison: `Coupling-Primitive`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@gomesTimeDependentFirstOrder2024` (`literature/papers/GomesRicciardi2026/final_version.tex`, equation (2.2) lines 445–449, Assumption 2.1 Item 3 lines 616–621, and lines 637–640):
- Let $q > 1$ and $C > 0$, and let $f : Z \times (0, \infty) \to \mathbb{R}$ (with $Z = \mathbb{T}^d \times (0, T)$ in the paper) be such that for every $z \in Z$, $m \mapsto f(z, m)$ is continuous and strictly increasing on $(0, \infty)$ and satisfies the uniform two-sided power growth bounds
  $$C^{-1} m^{q-1} - C \le f(z, m) \le C(m^{q-1} + 1) \qquad \forall m > 0.$$
- Define the coupling primitive $F(z, m) = \int_0^m f(z, s)\,ds$ for $m \ge 0$.
- Then there exists a constant $K > 0$ depending only on $(q, C)$ (independent of $z$ and $m$) such that for every $z \in Z$:
  1. $m \mapsto F(z, m)$ is strictly convex on $[0, \infty)$;
  2. for every $m \ge 0$, $f(z, \cdot)$ is integrable on $[0, m]$ and $K^{-1} m^q - K \le F(z, m) \le K(m^q + 1)$.

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Coupling-Primitive.md`) states the theorem for an arbitrary index type $Z$, matching the source's assumptions and conclusions, and explicitly includes `IntervalIntegrable (f z) volume 0 m` in the conclusion.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/CouplingPrimitive.lean` and `lean/AnalysisBase/Convex/CouplingPrimitive.lean` declare `AnalysisBase.Convex.coupling_primitive`:
  ```lean
  theorem coupling_primitive {Z : Type*} (f : Z → ℝ → ℝ) (q C : ℝ)
      (hq : 1 < q) (hC : 0 < C)
      (hcont : ∀ z, ContinuousOn (f z) (Ioi 0))
      (hmono : ∀ z, StrictMonoOn (f z) (Ioi 0))
      (hbound : ∀ z m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f z m ∧
        f z m ≤ C * (m ^ (q - 1) + 1)) :
      ∃ K : ℝ, 0 < K ∧ ∀ z,
        StrictConvexOn ℝ (Ici 0) (fun m => ∫ s in (0 : ℝ)..m, f z s) ∧
        ∀ m, 0 ≤ m →
          IntervalIntegrable (f z) volume 0 m ∧
          K⁻¹ * m ^ q - K ≤ ∫ s in (0 : ℝ)..m, f z s ∧
          (∫ s in (0 : ℝ)..m, f z s) ≤ K * (m ^ q + 1)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - `IntervalIntegrable (f z) volume 0 m` is proved explicitly as part of the conclusion for every $m \ge 0$, ensuring `∫ s in (0 : ℝ)..m, f z s` never evaluates to a junk value.
  - The constant $K > 0$ is existentially quantified before $\forall z$ and $\forall m$, ensuring uniformity in $z$ and $m$.
  - No hypothesis is placed on $f(z, 0)$, which is a null point for Lebesgue integration.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{Z : Type*}` | `ruled` | General parameter index type $Z$ in place of $\mathbb{T}^d \times (0, T)$, permitted by `plan.md` section 14. Proof sketch: the conclusion is pointwise in $z \in Z$ with a uniform constant $K$ determined solely by $(q, C)$ via integrating $C^{-1} s^{q-1} - C \le f(z, s) \le C(s^{q-1} + 1)$ over $(0, m)$ and applying Young's inequality to absorb $C m$ into $\frac{1}{2 C q} m^q + B(q, C)$, which does not use any structure on $Z$. |
| `(f : Z → ℝ → ℝ)` | `source` | Parametric coupling function $f(z, m)$ |
| `(q : ℝ)` | `source` | Growth exponent $q$ |
| `(C : ℝ)` | `source` | Growth bound constant $C$ |
| `(hq : 1 < q)` | `source` | Assumption $q > 1$ |
| `(hC : 0 < C)` | `source` | Assumption $C > 0$ |
| `(hcont : ∀ z, ContinuousOn (f z) (Ioi 0))` | `source` | Continuity of $m \mapsto f(z, m)$ on $(0, \infty)$ |
| `(hmono : ∀ z, StrictMonoOn (f z) (Ioi 0))` | `source` | Strict monotonicity of $m \mapsto f(z, m)$ on $(0, \infty)$ (Assumption 2.1 Item 3) |
| `(hbound : ∀ z m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f z m ∧ f z m ≤ C * (m ^ (q - 1) + 1))` | `source` | Uniform two-sided power growth bounds on $(0, \infty)$ (Assumption 2.1 Item 3) |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: $K > 0$ depends only on $q$ and $C$ (and is quantified before $\forall z$ and $\forall m$), matching the source.
- **Definitions in closure**: Uses Mathlib's `ContinuousOn`, `StrictMonoOn`, `StrictConvexOn`, `IntervalIntegrable`, `intervalIntegral`, `MeasureTheory.volume`, `Set.Ioi`, and `Set.Ici`. No project-defined bundles are used.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
