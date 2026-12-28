# Fidelity Audit Comparison: `BV-Finite-Derivative-Representation`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (`evansgariepy2015`), Section 5.1 ("Structure Theorem for BV Functions", Definition on p. 193, Theorem 5.1 on pp. 194–195, and notation and Remarks (i)–(iii) on pp. 196–197):
- **Context and Quantifiers:** Let $U \subseteq \mathbb{R}^d$ be an open set and let $u : U \to \mathbb{R}$ be a scalar function.
- **Premises and Statement:** $u \in BV(U)$ (meaning $u \in L^1(U)$ and the distributional total variation $V_U(u) = \sup\{\int_U u\,\operatorname{div}\varphi\,dx \mid \varphi \in C_c^1(U; \mathbb{R}^d),\; |\varphi| \le 1\} < \infty$) if and only if $u \in L^1(U)$ and there exists a finite $\mathbb{R}^d$-valued Radon measure $D = [Du]$ on $U$ (extended by zero outside $U$, so $\|D\|(\mathbb{R}^d) < \infty$ and $\|D\|(U^c) = 0$) such that
  $$
  \int_U u\,\frac{\partial \varphi}{\partial x_i}\,dx = -\int_U \varphi\,dD_i \quad \forall \varphi \in C_c^1(U), \; i \in \{1, \dots, d\}.
  $$

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$ of $\mathbb{R}^d$ (`E d = EuclideanSpace ℝ (Fin d)`). |
| `{Ω : Set (E d)}` | `source` | Domain $\Omega \subseteq \mathbb{R}^d$ (corresponding to $U$ in the source). |
| `(hΩ : IsOpen Ω)` | `source` | Source premise that $\Omega \subseteq \mathbb{R}^d$ is open. |
| `(u : E d → ℝ)` | `source` | Scalar function $u : \mathbb{R}^d \to \mathbb{R}$. |
| `MemBV` conjunct 1: `Integrable u (volume.restrict Ω)` | `source` | Source requirement $u \in L^1(\Omega)$. |
| `MemBV` conjunct 2: `variation Ω u < ⊤` | `source` | Source requirement $V_\Omega(u) < \infty$. |
| `SubunitTest` fields (`val`, `regular`, `compact`, `inside`, `bound`) | `source` | Fields of `SubunitTest d Ω` appearing via `variation Ω u`, representing $\varphi \in C_c^1(\Omega; \mathbb{R}^d)$ with $\|\varphi(x)\|_2 \le 1$. |
| `HasBVGradient` field 1: `Integrable u (volume.restrict Ω)` | `source` | Source requirement $u \in L^1(\Omega)$. |
| `HasBVGradient` field 2: `D.variation univ < ⊤` | `source` | Source requirement $\|Du\|(\Omega) < \infty$ (finite total variation). |
| `HasBVGradient` field 3: `D.variation Ωᶜ = 0` | `source` | Canonical zero-extension convention on $\Omega^c$ (Section 14 of `plan.md`). |
| `HasBVGradient` field 4: `∀ φ : ScalarTest d Ω, ...` | `source` | Integration-by-parts identity $\int_\Omega u\,\partial_i \varphi\,dx = -\int \varphi\,dD_i$ for all $\varphi \in C_c^1(\Omega)$ and $i \in \{1, \dots, d\}$. |
| `ScalarTest.val : E d → ℝ` | `source` | Underlying scalar test function $\varphi : \mathbb{R}^d \to \mathbb{R}$. |
| `ScalarTest.regular : ContDiff ℝ 1 val` | `source` | Source test regularity $\varphi \in C^1(\mathbb{R}^d)$. |
| `ScalarTest.compact : HasCompactSupport val` | `source` | Source compact support requirement. |
| `ScalarTest.inside : tsupport val ⊆ Ω` | `source` | Source requirement $\operatorname{supp}(\varphi) \Subset \Omega$. |

## 3. Theorem Conclusion, Dependencies, and Definition Closure Check

- **Conclusion Dependencies:**
  - The conclusion `MemBV Ω u ↔ ∃ D, HasBVGradient Ω u D` characterizes membership in $BV(\Omega)$ by the existence of a weak gradient vector measure $D : \operatorname{VectorMeasure} (E\,d) (E\,d)$ depending on $(d, \Omega, u)$, matching Theorem 5.1 and Remark (iii) in `evansgariepy2015` §5.1.
- **Vacuity and Junk-Value Check:**
  - Non-vacuous: `Ω = Set.univ`, `hΩ = isOpen_univ`, `u = 0` satisfies both sides (`D = 0`).
  - No junk values affect the equivalence: both `MemBV Ω u` and `HasBVGradient Ω u D` explicitly require `Integrable u (volume.restrict Ω)`, ensuring all test integrals against compactly supported $C^1$ functions are genuine Lebesgue integrals of integrable functions.
- **Definitions in Closure:**
  - `AnalysisBase.BoundedVariation.E`, `ScalarTest`, `SubunitTest`, `divergence`, `variation`, `MemBV`, `HasBVGradient` (`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`): Faithful to `evansgariepy2015` §5.1.
  - Mathlib's `IsOpen` and `MeasureTheory.VectorMeasure`: Standard Mathlib definitions.
- **Note vs. Lean / Challenge:**
  - `Challenges/AnalysisBase/BoundedVariation/DerivativeInterface.lean` (`memBV_iff_gradient`) matches the prose and formal block in `vault/AnalysisBase/BoundedVariation/BV-Finite-Derivative-Representation.md`.

## 4. Mechanical Checks (`mfg.py coherence`)

Ran `python3 tools/mfg.py coherence`:
```text
coherence: 244 notes, 0 problems
```
No warnings or errors reported.
