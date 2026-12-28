# Fidelity Audit Comparison: `BV-Variation-Bounded-By-Derivative-Mass`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy2015`), *Measure Theory and Fine Properties of Functions* (revised ed., 2015), §5.1, Theorem 5.1 ("Structure Theorem for BV functions"), pp. 194–197.
- **Source premises**:
  - Suppose $u \in L^1(\Omega)$ on $\Omega \subseteq \mathbb{R}^d$ admits a finite vector-valued distributional derivative measure $D$ (with $|D|(\mathbb{R}^d) < \infty$ and $|D|(\Omega^c) = 0$) satisfying the coordinate integration-by-parts identities
    $$
    \int_\Omega u \, \partial_i \varphi \,dx = -\left(\int_{\mathbb{R}^d} \varphi \,dD\right)_i \quad (i = 1, \dots, d)
    $$
    for all scalar test functions $\varphi \in C_c^1(\Omega)$.
- **Source conclusion and quantifiers**:
  - Summing over $i = 1, \dots, d$ for any vector test field $\Phi = (\varphi_1, \dots, \varphi_d) \in C_c^1(\Omega; \mathbb{R}^d)$ with $\|\Phi(x)\|_2 \le 1$ yields
    $$
    \int_\Omega u \operatorname{div} \Phi \,dx \le |D|(\mathbb{R}^d),
    $$
    so taking the supremum over all such unit test fields gives $V_\Omega(u) \le |D|(\mathbb{R}^d)$ in $[0, \infty]$ (the upper-bound direction of the mass identity $|D|(\mathbb{R}^d) = V_\Omega(u)$, stated separately in `BV-Derivative-Uniqueness-And-Mass`).

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/BV-Variation-Bounded-By-Derivative-Mass.md`)**:
  States that for $d \in \mathbb{N}$, $\Omega \subseteq \mathbb{R}^d$, $u : \mathbb{R}^d \to \mathbb{R}$, and a vector measure $D$ representing the weak gradient of $u$ on $\Omega$ (`HasBVGradient Ω u D`), the test-field variation satisfies $V_\Omega(u) \le |D|(\mathbb{R}^d)$, without requiring $\Omega$ to be open.
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/DerivativeInterface.lean`)**:
  ```lean
  theorem variation_le_gradient_mass {d : ℕ} {Ω : Set (E d)}
      {u : E d → ℝ} {D : VectorMeasure (E d) (E d)}
      (hD : HasBVGradient Ω u D) :
      variation Ω u ≤ D.variation univ
  ```
- **Mathematical Fidelity & Edge Cases**:
  - For any $\Phi : \text{UnitField } d\ \Omega$, each coordinate function $x \mapsto \Phi.\text{val } x\ i$ defines a valid `ScalarTest d Ω`.
  - Summing the coordinate integration-by-parts identities from `HasBVGradient Ω u D` and using $\|\Phi.\text{val}(x)\|_2 \le 1$ together with Cauchy–Schwarz on `E d = EuclideanSpace ℝ (Fin d)` bounds $\int_\Omega u \operatorname{div} \Phi \,dx$ by `D.variation univ` without needing `IsOpen Ω`.
  - The full equality on open sets is stated separately in `BV-Derivative-Uniqueness-And-Mass` (`gradient_unique_mass`), and both `Statement` and `Fidelity` clearly describe this result as the upper-bound half.
  - Non-vacuity: `u = 0` and `D = 0` on any $\Omega \subseteq \mathbb{R}^d$ satisfy `HasBVGradient Ω u D`.

---

## 3. Binder and Hypothesis Classification

Including all binders and hypotheses of `variation_le_gradient_mass` and all fields/conjuncts of `HasBVGradient`, `ScalarTest`, `variation`, and `UnitField` from `AnalysisBase.Spec.BoundedVariation.Basic`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$. |
| `{Ω : Set (E d)}` | `source` | Domain $\Omega \subseteq \mathbb{R}^d$. |
| `{u : E d → ℝ}` | `source` | Scalar function on $\mathbb{R}^d$. |
| `{D : VectorMeasure (E d) (E d)}` | `source` | Candidate vector-measure derivative on $\mathbb{R}^d$. |
| `(hD : HasBVGradient Ω u D)` — `Integrable u (volume.restrict Ω)` | `source` | $u \in L^1(\Omega)$ (Theorem 5.1, p. 194). |
| `(hD : HasBVGradient Ω u D)` — `D.variation univ < ⊤` | `source` | Finite total variation of $D$ (Theorem 5.1, p. 194). |
| `(hD : HasBVGradient Ω u D)` — `D.variation Ωᶜ = 0` | `ruled` | Zero-extension convention outside $\Omega$ (`docs/SPEC_CHANGES.md`, 3 November 2026, decisions D1–D4). |
| `(hD : HasBVGradient Ω u D)` — `∀ φ : ScalarTest d Ω, D.Integrable φ.val ∧ ∀ i : Fin d, Integrable (fun x => u x * coordDeriv φ.val i x) (volume.restrict Ω) ∧ (∫ x in Ω, u x * coordDeriv φ.val i x) = -(∫ᵛ x, φ.val x ∂•D) i` | `source` | Coordinate integration-by-parts identities (Theorem 5.1, p. 195) with explicit integrability guards. |
| `ScalarTest.val : E d → ℝ` | `typing` | Underlying scalar test function $\varphi$. |
| `ScalarTest.regular : ContDiff ℝ 1 val` | `source` | $\varphi \in C^1$ (Theorem 5.1, p. 195). |
| `ScalarTest.compact : HasCompactSupport val` | `source` | Compact support of $\varphi$ (Theorem 5.1, p. 195). |
| `ScalarTest.inside : tsupport val ⊆ Ω` | `source` | $\operatorname{supp}(\varphi) \subset \Omega$ (Theorem 5.1, p. 195). |
| `UnitField.val : E d → E d` | `typing` | Vector test field in `variation`. |
| `UnitField.regular : ContDiff ℝ 1 val` | `source` | $\Phi \in C^1$ in Definition 5.1 (p. 194). |
| `UnitField.compact : HasCompactSupport val` | `source` | Compact support of $\Phi$ in Definition 5.1 (p. 194). |
| `UnitField.inside : tsupport val ⊆ Ω` | `source` | $\operatorname{supp}(\Phi) \subset \Omega$ in Definition 5.1 (p. 194). |
| `UnitField.bound : ∀ x, ‖val x‖ ≤ 1` | `source` | $\|\Phi(x)\|_2 \le 1$ in Definition 5.1 (p. 194). |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is an inequality in `ℝ≥0∞` depending on `d`, `Ω`, `u`, and `D`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `AnalysisBase.BoundedVariation.E`, `coordDeriv`, `div`, `ScalarTest`, `UnitField`, `variation`, `HasBVGradient` (in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`), audited in `Bounded-Variation` and `BV-Derivative`.
  - Mathlib definitions: `MeasureTheory.VectorMeasure`, `MeasureTheory.VectorMeasure.variation`, `Set.univ`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
