# Fidelity Audit Comparison: `BV-Smooth-Variation-Upper-Bound`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy2015`), *Measure Theory and Fine Properties of Functions* (revised ed., 2015), §5.1, Example (1) ("Smooth functions / Sobolev functions"), p. 197.
- **Standing assumptions**:
  - $U \subseteq \mathbb{R}^n$ is an open set (§5.1, p. 193).
- **Source premises**:
  - $f \in C^1(U)$ (or $W^{1,1}_{\text{loc}}(U)$).
- **Source conclusion and quantifiers**:
  - By integration by parts against any $\varphi \in C_c^1(U; \mathbb{R}^n)$ with $|\varphi| \le 1$,
    $$
    \int_U f \operatorname{div} \varphi \,dx = -\int_U Df \cdot \varphi \,dx \le \int_U |Df(x)| \,dx,
    $$
    and taking the supremum over all such $\varphi$ gives the upper bound
    $$
    V_U(f) \le \int_U |Df(x)| \,dx \in [0, \infty],
    $$
    which is one half of the equality $V_U(f) = \int_U |Df(x)| \,dx$ (stated separately in `BV-Smooth-Variation-Identity`).

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/BV-Smooth-Variation-Upper-Bound.md`)**:
  - Explicitly states the upper bound $V_\Omega(u) \le \int_\Omega |Du(x)| \,dx$ in $[0, \infty]$ for $d \in \mathbb{N}$, open $\Omega \subseteq \mathbb{R}^d$, and $u \in C^1(\Omega)$.
  - Both `Statement` and `Fidelity` explicitly record that this is the upper-bound direction, while the full equality is stated as the separate target `[[BV-Smooth-Variation-Identity]]` (`AnalysisBase.BoundedVariation.variation_eq_lintegral_fderiv`).
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/VariationDensity.lean`)**:
  ```lean
  theorem variation_le_lintegral_fderiv_norm {d : ℕ} {Ω : Set (E d)}
      (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
      variation Ω u ≤ ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖
  ```
- **Mathematical Fidelity & Edge Cases**:
  - Because `hΩ : IsOpen Ω` and `hu : ContDiffOn ℝ 1 u Ω`, `u` is differentiable at every $x \in \Omega$ and `fderiv ℝ u x = fderivWithin ℝ u Ω x`, so `fderiv` never takes its non-differentiable zero fallback on $\Omega$.
  - On `E d = EuclideanSpace ℝ (Fin d)`, the operator norm `‖fderiv ℝ u x‖` coincides with the Euclidean norm $\|\nabla u(x)\|_2$.
  - Using the extended Lebesgue integral `∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖` in `ℝ≥0∞` handles both finite and infinite gradient integrals without any Bochner-integral zero fallback.
  - Non-vacuity: `u = 0` on any open $\Omega \subseteq \mathbb{R}^d$ satisfies `ContDiffOn ℝ 1 u Ω`.

---

## 3. Binder and Hypothesis Classification

Including all binders and hypotheses of `variation_le_lintegral_fderiv_norm` and the fields of `UnitField` used in `variation` (`AnalysisBase.Spec.BoundedVariation.Basic`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$. |
| `{Ω : Set (E d)}` | `source` | Subset $\Omega \subseteq \mathbb{R}^d$. |
| `(hΩ : IsOpen Ω)` | `standing` | Standing convention of Evans–Gariepy Chapter 5 (p. 193) that the domain is open. |
| `{u : E d → ℝ}` | `source` | Scalar function on $\mathbb{R}^d$. |
| `(hu : ContDiffOn ℝ 1 u Ω)` | `source` | Hypothesis that $u \in C^1(\Omega)$ (Example 1, p. 197). |
| `UnitField.val : E d → E d` | `typing` | Vector test field $\varphi : \mathbb{R}^d \to \mathbb{R}^d$ in `variation`. |
| `UnitField.regular : ContDiff ℝ 1 val` | `source` | $\varphi \in C^1$ in Definition 5.1 (p. 194). |
| `UnitField.compact : HasCompactSupport val` | `source` | Compact support of $\varphi$ in Definition 5.1 (p. 194). |
| `UnitField.inside : tsupport val ⊆ Ω` | `source` | $\operatorname{supp}(\varphi) \subset \Omega$ in Definition 5.1 (p. 194). |
| `UnitField.bound : ∀ x, ‖val x‖ ≤ 1` | `source` | $\|\varphi(x)\|_2 \le 1$ in Definition 5.1 (p. 194). |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is an inequality in `ℝ≥0∞` depending on `d`, `Ω`, and `u`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `AnalysisBase.BoundedVariation.E`, `coordDeriv`, `div`, `UnitField`, `variation` (in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`), audited in `Bounded-Variation`.
  - Mathlib definitions: `IsOpen`, `ContDiffOn`, `MeasureTheory.lintegral`, `MeasureTheory.volume`, `MeasureTheory.Measure.restrict`, `ENNReal.ofReal`, `Norm.norm`, `fderiv`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
