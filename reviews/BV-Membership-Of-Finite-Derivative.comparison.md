# Fidelity Audit Comparison: `BV-Membership-Of-Finite-Derivative`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (`evansgariepy2015`), Section 5.1 ("Structure Theorem for BV Functions", Definition on p. 193, Theorem 5.1 on pp. 194–195, and Remark (iii) on p. 197):
- **Context and Quantifiers:** Let $U \subseteq \mathbb{R}^d$ be an open set, let $u : U \to \mathbb{R}$ be a scalar function, and let $D$ be a finite $\mathbb{R}^d$-valued Radon measure on $U$ (extended by zero outside $U$).
- **Premises:** Suppose $D$ represents the weak gradient of $u$ on $U$, i.e., $u \in L^1(U)$, $\|D\|(U) < \infty$, $\|D\|(U^c) = 0$, and for every $\varphi \in C_c^1(U)$ and $i \in \{1, \dots, d\}$,
  $$
  \int_U u\,\frac{\partial \varphi}{\partial x_i}\,dx = -\int_U \varphi\,dD_i.
  $$
- **Conclusion:** For every $\varphi \in C_c^1(U; \mathbb{R}^d)$ with $|\varphi| \le 1$, $\int_U u\,\operatorname{div}\varphi\,dx = -\sum_{i=1}^d \int_U \varphi_i\,dD_i \le \|D\|(U) < \infty$, so $V_U(u) \le \|D\|(U) < \infty$ and therefore $u \in BV(U)$.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$ of $\mathbb{R}^d$ (`E d = EuclideanSpace ℝ (Fin d)`). |
| `{Ω : Set (E d)}` | `source` | Domain $\Omega \subseteq \mathbb{R}^d$ (corresponding to $U$ in the source; openness of $\Omega$ is omitted from `HasBVGradient`, `MemBV`, and this implication because the coordinate sum and Cauchy–Schwarz inequality against `D.variation` hold for any set $\Omega \subseteq \mathbb{R}^d$). |
| `{u : E d → ℝ}` | `source` | Scalar function $u : \mathbb{R}^d \to \mathbb{R}$. |
| `{D : VectorMeasure (E d) (E d)}` | `source` | Weak gradient vector measure $D$. |
| `(hD : HasBVGradient Ω u D)` | `source` | Hypothesis that $D$ represents the weak gradient of $u$ on $\Omega$. |
| `HasBVGradient` field 1: `Integrable u (volume.restrict Ω)` | `source` | Source requirement $u \in L^1(\Omega)$. |
| `HasBVGradient` field 2: `D.variation univ < ⊤` | `source` | Source requirement $\|Du\|(\Omega) < \infty$ (finite total variation). |
| `HasBVGradient` field 3: `D.variation Ωᶜ = 0` | `source` | Canonical zero-extension convention on $\Omega^c$ (Section 14 of `plan.md`). |
| `HasBVGradient` field 4: `∀ φ : ScalarTest d Ω, ...` | `source` | Integration-by-parts identity $\int_\Omega u\,\partial_i \varphi\,dx = -\int \varphi\,dD_i$ for all $\varphi \in C_c^1(\Omega)$ and $i \in \{1, \dots, d\}$. |
| `ScalarTest.val : E d → ℝ` | `source` | Underlying scalar test function $\varphi : \mathbb{R}^d \to \mathbb{R}$. |
| `ScalarTest.regular : ContDiff ℝ 1 val` | `source` | Source test regularity $\varphi \in C^1(\mathbb{R}^d)$. |
| `ScalarTest.compact : HasCompactSupport val` | `source` | Source compact support requirement. |
| `ScalarTest.inside : tsupport val ⊆ Ω` | `source` | Source requirement $\operatorname{supp}(\varphi) \Subset \Omega$. |
| `MemBV` conjuncts (`Integrable u (volume.restrict Ω)`, `variation Ω u < ⊤`) | `source` | Conjuncts of `MemBV Ω u` in the conclusion. |
| `SubunitTest` fields (`val`, `regular`, `compact`, `inside`, `bound`) | `source` | Fields of `SubunitTest d Ω` appearing via `variation Ω u` in the conclusion, representing $\varphi \in C_c^1(\Omega; \mathbb{R}^d)$ with $\|\varphi(x)\|_2 \le 1$. |

## 3. Theorem Conclusion, Dependencies, and Definition Closure Check

- **Conclusion Dependencies:**
  - The conclusion `MemBV Ω u` depends on $(d, \Omega, u)$ and asserts `Integrable u (volume.restrict Ω) ∧ variation Ω u < ⊤`.
- **Vacuity and Junk-Value Check:**
  - Non-vacuous: `Ω = Set.univ`, `u = 0`, `D = 0` satisfies `HasBVGradient Ω u D` and `MemBV Ω u`.
  - No junk values affect the statement: `hD` provides `Integrable u (volume.restrict Ω)` and the coordinate integrability clauses needed to express `∫ x in Ω, u x * divergence φ.val x` as the sum of the coordinate integrals.
- **Definitions in Closure:**
  - `AnalysisBase.BoundedVariation.E`, `ScalarTest`, `SubunitTest`, `divergence`, `variation`, `MemBV`, `HasBVGradient` (`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`): Faithful to `evansgariepy2015` §5.1.
  - Mathlib's `MeasureTheory.VectorMeasure`: Standard Mathlib definition.
- **Note vs. Lean / Challenge:**
  - `Challenges/AnalysisBase/BoundedVariation/DerivativeInterface.lean` (`memBV_of_hasBVGradient`) matches the prose and formal block in `vault/AnalysisBase/BoundedVariation/BV-Membership-Of-Finite-Derivative.md`.

## 4. Mechanical Checks (`mfg.py coherence`)

Ran `python3 tools/mfg.py coherence`:
```text
coherence: 244 notes, 0 problems
```
No warnings or errors reported.
