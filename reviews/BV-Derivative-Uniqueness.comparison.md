# Fidelity Audit Comparison: `BV-Derivative-Uniqueness`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (`evansgariepy2015`), Section 5.1 ("Structure Theorem for BV Functions", Theorem 5.1 on pp. 194–195 and notation on p. 196):
- **Context and Quantifiers:** Let $U \subseteq \mathbb{R}^d$ be an open set, let $u \in BV(U)$, and let $D, D'$ be finite $\mathbb{R}^d$-valued Radon measures on $U$ (extended by zero outside $U$).
- **Premises:** Both $D$ and $D'$ represent the weak gradient $[Du]$ of $u$ on $U$, meaning that $u \in L^1(U)$, both $D$ and $D'$ have finite total variation and vanish on $U^c$, and for every $\varphi \in C_c^1(U)$ and $i \in \{1, \dots, d\}$,
  $$
  \int_U u\,\frac{\partial \varphi}{\partial x_i}\,dx = -\int_U \varphi\,dD_i = -\int_U \varphi\,dD'_i.
  $$
- **Conclusion:** $D = D'$. (Openness of $U$ is essential so that compactly supported $C^1$ functions in $U$ separate Borel measures on $U$.)

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$ of $\mathbb{R}^d$ (`E d = EuclideanSpace ℝ (Fin d)`). |
| `{Ω : Set (E d)}` | `source` | Domain $\Omega \subseteq \mathbb{R}^d$ (corresponding to $U$ in the source). |
| `(hΩ : IsOpen Ω)` | `source` | Source premise that the domain $\Omega \subseteq \mathbb{R}^d$ is open. |
| `{u : E d → ℝ}` | `source` | Scalar function $u : \mathbb{R}^d \to \mathbb{R}$. |
| `{D : VectorMeasure (E d) (E d)}` | `source` | First weak gradient vector measure $D$. |
| `{D' : VectorMeasure (E d) (E d)}` | `source` | Second weak gradient vector measure $D'$. |
| `(hD : HasBVGradient Ω u D)` | `source` | Hypothesis that $D$ represents the weak gradient of $u$ on $\Omega$. |
| `(hD' : HasBVGradient Ω u D')` | `source` | Hypothesis that $D'$ represents the weak gradient of $u$ on $\Omega$. |
| `HasBVGradient` field 1: `Integrable u (volume.restrict Ω)` | `source` | Source requirement $u \in L^1(\Omega)$. |
| `HasBVGradient` field 2: `D.variation univ < ⊤` | `source` | Source requirement $\|Du\|(\Omega) < \infty$ (finite total variation). |
| `HasBVGradient` field 3: `D.variation Ωᶜ = 0` | `source` | Canonical zero-extension convention on $\Omega^c$ (Section 14 of `plan.md`), ensuring uniqueness holds globally on $\mathbb{R}^d$ as well as on $\Omega$. |
| `HasBVGradient` field 4: `∀ φ : ScalarTest d Ω, ...` | `source` | Integration-by-parts identity $\int_\Omega u\,\partial_i \varphi\,dx = -\int \varphi\,dD_i$ for all $\varphi \in C_c^1(\Omega)$ and $i \in \{1, \dots, d\}$. |
| `ScalarTest.val : E d → ℝ` | `source` | Underlying scalar test function $\varphi : \mathbb{R}^d \to \mathbb{R}$. |
| `ScalarTest.regular : ContDiff ℝ 1 val` | `source` | Source test regularity $\varphi \in C^1(\mathbb{R}^d)$. |
| `ScalarTest.compact : HasCompactSupport val` | `source` | Source compact support requirement. |
| `ScalarTest.inside : tsupport val ⊆ Ω` | `source` | Source requirement $\operatorname{supp}(\varphi) \Subset \Omega$. |

## 3. Theorem Conclusion, Dependencies, and Definition Closure Check

- **Conclusion Dependencies:**
  - The conclusion `D = D'` asserts equality of the two vector measures in `VectorMeasure (E d) (E d)`, matching the uniqueness of the weak gradient vector measure $[Du]$ in `evansgariepy2015` Theorem 5.1.
- **Vacuity and Junk-Value Check:**
  - Non-vacuous: `Ω = Set.univ`, `hΩ = isOpen_univ`, `u = 0`, `D = D' = 0` satisfies all hypotheses.
  - Because `hΩ : IsOpen Ω` is included, `ScalarTest d Ω` separates finite Borel signed measures on `Ω`, while `D.variation Ωᶜ = 0` and `D'.variation Ωᶜ = 0` force `D` and `D'` to vanish on measurable subsets of `Ωᶜ`.
  - No junk values can make the conclusion hold spuriously.
- **Definitions in Closure:**
  - `AnalysisBase.BoundedVariation.E`, `ScalarTest`, `HasBVGradient` (`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`): Faithful to `evansgariepy2015` §5.1.
  - Mathlib's `IsOpen` and `MeasureTheory.VectorMeasure`: Standard Mathlib definitions.
- **Note vs. Lean / Challenge:**
  - `Challenges/AnalysisBase/BoundedVariation/DerivativeInterface.lean` (`gradient_unique`) matches the prose and formal block in `vault/AnalysisBase/BoundedVariation/BV-Derivative-Uniqueness.md`.

## 4. Mechanical Checks (`mfg.py coherence`)

Ran `python3 tools/mfg.py coherence`:
```text
coherence: 244 notes, 0 problems
```
No warnings or errors reported.
