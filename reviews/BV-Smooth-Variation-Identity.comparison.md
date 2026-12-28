# Fidelity Audit Comparison: `BV-Smooth-Variation-Identity`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy2015`), *Measure Theory and Fine Properties of Functions* (revised ed., 2015), §5.1, Example (1) ("Smooth functions / Sobolev functions"), pp. 197–198.
- **Standing assumptions**:
  - $U \subseteq \mathbb{R}^n$ is an open set (§5.1, p. 193).
- **Source premises**:
  - $f \in C^1(U)$ (or more generally $W^{1,1}_{\text{loc}}(U)$).
- **Source conclusion and quantifiers**:
  - For every $f \in C^1(U)$, the divergence-test variation on $U$ satisfies
    $$
    \sup \left\{ \int_U f \operatorname{div} \varphi \,dx \;\middle|\; \varphi \in C_c^1(U; \mathbb{R}^n),\, |\varphi| \le 1 \right\} = \int_U |Df(x)| \,dx \in [0, \infty],
    $$
    where both sides take values in $[0, \infty]$ and are simultaneously finite or infinite.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/BV-Smooth-Variation-Identity.md`)**:
  States that for $d \in \mathbb{N}$, open $\Omega \subseteq \mathbb{R}^d$, and $u : \mathbb{R}^d \to \mathbb{R}$ that is $C^1$ on $\Omega$, the variation $V_\Omega(u)$ equals $\int_\Omega |Du(x)| \,dx$ in $[0, \infty]$, where $|Du(x)|$ is the operator norm of the derivative (equal to the Euclidean norm of the gradient) and the integral is the extended nonnegative Lebesgue integral.
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/SmoothVariation.lean`)**:
  ```lean
  theorem variation_eq_lintegral_fderiv {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
      {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
      variation Ω u = ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖
  ```
- **Mathematical Fidelity & Edge Cases**:
  - Since `hΩ : IsOpen Ω` and `hu : ContDiffOn ℝ 1 u Ω`, for every $x \in \Omega$ we have $\Omega \in \mathcal{N}(x)$, so `u` is differentiable at $x$ and `fderiv ℝ u x = fderivWithin ℝ u Ω x`. No junk-zero values of `fderiv` occur on $\Omega$.
  - On the Euclidean Hilbert space `E d = EuclideanSpace ℝ (Fin d)`, the operator norm `‖fderiv ℝ u x‖` of the linear functional `fderiv ℝ u x : E d →L[ℝ] ℝ` equals the Euclidean norm $\|\nabla u(x)\|_2$ of the gradient.
  - Using the extended Lebesgue integral `∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖` in `ℝ≥0∞` accurately captures both finite and infinite total variation without the Bochner-integral zero fallback.
  - For each test $\varphi \in \text{UnitField } d\ \Omega$, $\operatorname{tsupport}(\varphi) \subseteq \Omega$ is compact and $u$ is continuous on $\Omega$, so $u \operatorname{div} \varphi$ is continuous and compactly supported in $\Omega$, hence integrable on $\Omega$; thus no global $L^1(\Omega)$ hypothesis on $u$ is needed.
  - Non-vacuity: `u = 0` (or any affine function) on any open $\Omega \subseteq \mathbb{R}^d$ satisfies `ContDiffOn ℝ 1 u Ω`.

---

## 3. Binder and Hypothesis Classification

Including all binders and hypotheses of `variation_eq_lintegral_fderiv` and the fields of `UnitField` used in `variation` (`AnalysisBase.Spec.BoundedVariation.Basic`):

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
  - The conclusion is an equality in `ℝ≥0∞` depending on `d`, `Ω`, and `u`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `AnalysisBase.BoundedVariation.E`, `coordDeriv`, `div`, `UnitField`, `variation` (in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`), audited in `Bounded-Variation`.
  - Mathlib definitions: `IsOpen`, `ContDiffOn`, `MeasureTheory.lintegral`, `MeasureTheory.volume`, `MeasureTheory.Measure.restrict`, `ENNReal.ofReal`, `Norm.norm`, `fderiv`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
