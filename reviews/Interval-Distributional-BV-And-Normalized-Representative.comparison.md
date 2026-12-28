# Fidelity Audit Comparison: `Interval-Distributional-BV-And-Normalized-Representative`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy`), *Measure Theory and Fine Properties of Functions*, §5.10.1 ("BV functions of one variable", Theorem 1, 1st ed. pp. 217–219; 2nd ed. Theorem 5.21, pp. 245–247), §5.1, Theorem 1 (p. 167), and Ambrosio, Fusco, & Pallara (2000), §3.2, Theorem 3.28.
- **Source context and premises**:
  - Let $(a, b) \subset \mathbb{R}$ be a bounded open interval (here $(0, T)$ with $T > 0$), let $f : \mathbb{R} \to \mathbb{R}$, and let $\nu$ be a finite signed Borel measure on $\mathbb{R}$.
- **Source conclusion and quantifiers**:
  - $f \in L^1((0, T))$ has distributional derivative $\nu$ on $(0, T)$ (extended by zero outside $(0, T)$) if and only if there exists a representative $v : \mathbb{R} \to \mathbb{R}$ of bounded pointwise variation on $\mathbb{R}$ that agrees with $f$ Lebesgue-almost everywhere on $(0, T)$, is right-continuous on $\mathbb{R}$, continuous at $T$, constant on $(-\infty, 0]$ and on $[T, \infty)$, has Lebesgue–Stieltjes measure $\nu$, and satisfies
    $$
    |\nu|(\mathbb{R}) = V(v, (0, T)) = \inf \left\{ V(w, (0, T)) \;\middle|\; w = f \text{ a.e. on } (0, T) \right\}.
    $$

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/Interval-Distributional-BV-And-Normalized-Representative.md`)**:
  States the equivalence for $T > 0$, $f : \mathbb{R} \to \mathbb{R}$, and a finite signed measure $\nu$ on $\mathbb{R}$ between:
  1. $f$ being integrable on $(0, T)$, $|\nu|(\mathbb{R} \setminus (0, T)) = 0$, and $\int \psi \,d\nu = -\int_0^T f \psi' \,dt$ (with explicit integrability of $\psi$ and $f\psi'$) for every $C^1$ compactly supported $\psi$ with $\operatorname{supp}(\psi) \subseteq (0, T)$, and
  2. The existence of $v : \mathbb{R} \to \mathbb{R}$ equal to $f$ a.e. on $(0, T)$ with bounded pointwise variation on $\mathbb{R}$, right-continuous everywhere, continuous at $T$, constant on $(-\infty, 0]$ and on $[T, \infty)$, with Stieltjes measure $\nu$, and $|\nu|(\mathbb{R}) = \operatorname{Var}(v; (0, T)) = \inf \{ \operatorname{Var}(w; (0, T)) \mid w = f \text{ a.e. on } (0, T) \}$.
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/SectionalBridge.lean`)**:
  ```lean
  theorem interval_derivative_iff_normalized {T : ℝ} (hT : 0 < T)
      (f : ℝ → ℝ) (ν : SignedMeasure ℝ) :
      (Integrable f (volume.restrict (Ioo 0 T)) ∧
        ν.variation (Ioo 0 T)ᶜ = 0 ∧
        ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ Ioo 0 T →
          ν.Integrable ψ ∧
          Integrable (fun t => f t * deriv ψ t) (volume.restrict (Ioo 0 T)) ∧
          (∫ᵛ t, ψ t ∂•ν) = -(∫ t in Ioo 0 T, f t * deriv ψ t)) ↔
      ∃ v : ℝ → ℝ,
        v =ᵐ[volume.restrict (Ioo 0 T)] f ∧
        ∃ hv : BoundedVariationOn v univ,
          (∀ t, ContinuousWithinAt v (Ici t) t) ∧ ContinuousAt v T ∧
          (∀ t ≤ 0, v t = v 0) ∧ (∀ t, T ≤ t → v t = v T) ∧
          ν = hv.vectorMeasure ∧
          ν.variation univ = eVariationOn v (Ioo 0 T) ∧
          ν.variation univ =
            ⨅ w : ℝ → ℝ, ⨅ (_ : w =ᵐ[volume.restrict (Ioo 0 T)] f),
              eVariationOn w (Ioo 0 T)
  ```
- **Mathematical Fidelity & Edge Cases**:
  - **Forward direction**: When $f \in L^1((0, T))$ has distributional derivative $\nu$ on $(0, T)$ and $|\nu|((0, T)^c) = 0$, the cumulative distribution $v_0(t) = \nu((0, t])$ (for $t > 0$, $0$ for $t \le 0$) is right-continuous everywhere, constant on $(-\infty, 0]$ and $[T, \infty)$, continuous at $T$ (since $\nu(\{T\}) = 0$), and has Stieltjes measure $\nu$; on the connected interval $(0, T)$, $f - v_0$ has zero distributional derivative and is therefore a.e. constant $c$, so $v = v_0 + c$ satisfies all conditions on the right-hand side.
  - **Backward direction**: Conversely, if $v$ satisfies the right-hand side, constancy on $(-\infty, 0]$ together with right-continuity at $0$ ensures $\nu((-\infty, 0]) = 0$, and constancy on $[T, \infty)$ together with `ContinuousAt v T` ensures $\nu(\{T\}) = 0$ and $\nu((T, \infty)) = 0$, so `ν.variation (Ioo 0 T)ᶜ = 0`. Since $v$ has bounded variation on $\mathbb{R}$ and $(0, T)$ is bounded, $v$ (and hence $f$) is integrable on $(0, T)$, and Stieltjes integration by parts gives the distributional identity on $(0, T)$.
  - Explicit integrability conjuncts (`ν.Integrable ψ` and `Integrable (fun t => f t * deriv ψ t) ...`) prevent any junk-integral fallback.
  - Non-vacuity: $f = 0$, $\nu = 0$, and $v = 0$ satisfy both sides for any $T > 0$.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{T : ℝ}` | `source` | Right endpoint of the interval $(0, T)$. |
| `(hT : 0 < T)` | `source` | Positivity of $T$ so $(0, T)$ is a nonempty open interval. |
| `(f : ℝ → ℝ)` | `source` | Scalar function on $\mathbb{R}$. |
| `(ν : SignedMeasure ℝ)` | `source` | Finite signed Borel measure on $\mathbb{R}$. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Witness dependencies**:
  - In the existential right-hand side of the equivalence, the normalized representative `v : ℝ → ℝ` depends on `T`, `f`, and `ν`, matching the source.
- **Definitions in closure**:
  - Uses only Mathlib definitions: `MeasureTheory.SignedMeasure`, `MeasureTheory.Integrable`, `MeasureTheory.volume`, `MeasureTheory.Measure.restrict`, `Set.Ioo`, `Set.Ici`, `Set.univ`, `MeasureTheory.VectorMeasure.variation`, `MeasureTheory.VectorMeasure.Integrable`, `MeasureTheory.VectorMeasure.integral`, `ContDiff`, `HasCompactSupport`, `tsupport`, `deriv`, `Filter.EventuallyEq`, `BoundedVariationOn`, `BoundedVariationOn.vectorMeasure`, `ContinuousWithinAt`, `ContinuousAt`, `eVariationOn`, `iInf`. No project-defined structures or definitions appear in the signature.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
