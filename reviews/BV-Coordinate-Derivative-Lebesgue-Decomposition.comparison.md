# Fidelity Audit Comparison: `BV-Coordinate-Derivative-Lebesgue-Decomposition`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (`evansgariepy2015`), Section 1.6.2 (Theorem 1.31, Lebesgue Decomposition and Radon–Nikodym Theorem, p. 52) and Section 5.1 ("Structure Theorem for BV Functions" and "MORE NOTATION", pp. 193–198):
- **Context and Quantifiers:** Let $U \subseteq \mathbb{R}^d$ be an open set and let $u \in BV(U)$, so $u \in L^1(U)$ and the weak gradient of $u$ on $U$ is represented by a finite $\mathbb{R}^d$-valued Radon vector measure $[Du] = \|Du\| \mathbin{\llcorner} \sigma$ supported on $U$ with $\|Du\|(U) < \infty$.
- **Coordinate Signed Measures:** For each coordinate index $i \in \{1, \dots, d\}$, let $\mu^i = \|Du\| \mathbin{\llcorner} \sigma^i$ be the $i$-th coordinate signed Radon measure of $[Du]$ on $U$ (satisfying $\int_U u\,\frac{\partial \varphi}{\partial x_i}\,dx = -\int_U \varphi\,d\mu^i$ for all $\varphi \in C_c^1(U)$).
- **Lebesgue Decomposition:** Applying the Lebesgue Decomposition and Radon–Nikodym Theorem (Theorem 1.31) to the finite signed measure $\mu^i$ with respect to the restricted $d$-dimensional Lebesgue measure $\rho = \mathcal{L}^d \mathbin{\llcorner} U$:
  1. There exist a unique absolutamente continuous signed measure $\mu^i_{\mathrm{ac}} \ll \rho$ and a unique singular signed measure $\mu^i_{\mathrm{s}} \perp \rho$ such that $\mu^i = \mu^i_{\mathrm{ac}} + \mu^i_{\mathrm{s}}$.
  2. There exists a unique density $f_i \in L^1(U; \mathcal{L}^d)$ (the Radon–Nikodym derivative $\frac{d\mu^i}{d\rho}$) such that $\mu^i_{\mathrm{ac}} = \rho \mathbin{\llcorner} f_i$.
  3. Since $\mu^i$ and $\rho$ both vanish outside $U$, both the absolutely continuous part $\rho \mathbin{\llcorner} f_i$ and the singular part $\mu^i_{\mathrm{s}}$ have zero total variation on $U^c$.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$ of $\mathbb{R}^d$ (`E d = EuclideanSpace ℝ (Fin d)`). |
| `{Ω : Set (E d)}` | `source` | Domain $\Omega \subseteq \mathbb{R}^d$ (corresponding to $U$ in the source; openness of $\Omega$ is omitted from `HasBVGradient` and from this theorem because Lebesgue–Radon–Nikodym decomposition of a finite signed measure concentrated on $\Omega$ with respect to `volume.restrict Ω` holds for any set $\Omega \subseteq \mathbb{R}^d$). |
| `{u : E d → ℝ}` | `source` | Scalar function $u : \mathbb{R}^d \to \mathbb{R}$. |
| `{D : VectorMeasure (E d) (E d)}` | `source` | Candidate weak gradient vector measure $D$ of $u$ on $\Omega$. |
| `(hD : HasBVGradient Ω u D)` | `source` | Hypothesis that $D$ is the weak gradient vector measure of $u \in BV(\Omega)$ on $\Omega$. |
| `HasBVGradient` field 1: `Integrable u (volume.restrict Ω)` | `source` | Source requirement $u \in L^1(\Omega)$. |
| `HasBVGradient` field 2: `D.variation univ < ⊤` | `source` | Source requirement $\|Du\|(\Omega) < \infty$ (finite total variation). |
| `HasBVGradient` field 3: `D.variation Ωᶜ = 0` | `source` | Canonical zero-extension convention (Section 14 of `plan.md`): measures defined on $\Omega \subseteq \mathbb{R}^d$ are represented on the ambient space `E d` with zero variation on $\Omega^c$. Independent proof sketch: extending a finite vector measure on $\Omega$ by zero on $\Omega^c$ preserves total variation and integrals of functions supported in $\Omega$, and pushes forward under coordinate projection `EuclideanSpace.proj i` to a signed measure with zero variation on $\Omega^c$. |
| `HasBVGradient` field 4: `∀ φ : ScalarTest d Ω, ...` | `source` | Integration-by-parts identity $\int_\Omega u\,\partial_i \varphi\,dx = -\int \varphi\,dD_i$ for all compactly supported $C^1$ scalar test functions $\varphi$ in $\Omega$. |
| `ScalarTest.val : E d → ℝ` | `source` | Underlying scalar test function $\varphi : \mathbb{R}^d \to \mathbb{R}$. |
| `ScalarTest.regular : ContDiff ℝ 1 val` | `source` | Source test regularity $\varphi \in C^1(\mathbb{R}^d)$. |
| `ScalarTest.compact : HasCompactSupport val` | `source` | Source compact support requirement. |
| `ScalarTest.inside : tsupport val ⊆ Ω` | `source` | Source requirement $\operatorname{supp}(\varphi) \Subset \Omega$. |
| `(i : Fin d)` | `source` | Coordinate index $i \in \{1, \dots, d\}$. |

## 3. Theorem Conclusion, Dependencies, and Definition Closure Check

- **Conclusion Dependencies:**
  - The theorem defines `μ : SignedMeasure (E d) := D.mapRange (EuclideanSpace.proj i).toAddMonoidHom (EuclideanSpace.proj i).continuous` and `ρ : Measure (E d) := volume.restrict Ω`.
  - It concludes five conjuncts:
    1. `Integrable (μ.rnDeriv ρ) ρ`: the Radon–Nikodym derivative $f_i = \frac{d\mu^i}{d\rho}$ belongs to $L^1(\Omega; \mathcal{L}^d)$.
    2. `μ = ρ.withDensityᵥ (μ.rnDeriv ρ) + μ.singularPart ρ`: the coordinate signed measure decomposes as the sum of its absolutely continuous part with density `μ.rnDeriv ρ` and its singular part `μ.singularPart ρ`.
    3. `(μ.singularPart ρ).variation ⟂ₘ ρ`: the total variation of the singular part is mutually singular with respect to $\rho = \mathcal{L}^d \mathbin{\llcorner} \Omega$.
    4. `(μ.singularPart ρ).variation Ωᶜ = 0`: the singular part is concentrated on $\Omega$.
    5. `(ρ.withDensityᵥ (μ.rnDeriv ρ)).variation Ωᶜ = 0`: the absolutely continuous part is concentrated on $\Omega$.
  - All objects in the conclusion (`μ`, `ρ`, `μ.rnDeriv ρ`, `μ.singularPart ρ`) are canonically determined by $(d, \Omega, D, i)$, matching the source.
- **Vacuity and Junk-Value Check:**
  - Because `hD` guarantees `D.variation univ < ⊤` and `D.variation Ωᶜ = 0`, the continuous linear coordinate projection `EuclideanSpace.proj i` yields a genuine finite signed measure `μ` on `E d` with `μ.variation Ωᶜ = 0`.
  - Because `volume` on `E d` is $\sigma$-finite, `ρ := volume.restrict Ω` has a canonical `SigmaFinite ρ` instance, so `μ.rnDeriv ρ` and `μ.singularPart ρ` do not take junk fallback values (which in Mathlib only occur when `¬ SigmaFinite ρ` or when a measure is not $\sigma$-finite).
  - The statement is non-vacuous: `Ω = Set.univ`, `u = 0`, `D = 0` satisfies `HasBVGradient`.
- **Definitions in Closure:**
  - `AnalysisBase.BoundedVariation.E`, `ScalarTest`, and `HasBVGradient` (`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`): Faithful to `evansgariepy2015` §5.1.
  - Mathlib's `VectorMeasure.mapRange`, `SignedMeasure.rnDeriv`, `SignedMeasure.singularPart`, `Measure.withDensityᵥ`, `VectorMeasure.variation`, and `Measure.MutuallySingular` (`⟂ₘ`): Standard Mathlib measure theory definitions.
- **Note vs. Lean / Challenge:**
  - `Challenges/AnalysisBase/BoundedVariation/DerivativeInterface.lean` (`HasBVGradient.coord_decomposition`) and `lean/AnalysisBase/BoundedVariation/DerivativeInterface.lean` (`HasBVGradient.coord_decomposition`) have identical signatures, binders, and conclusions, and match the informal statement in `vault/AnalysisBase/BoundedVariation/BV-Coordinate-Derivative-Lebesgue-Decomposition.md`.

## 4. Mechanical Checks (`mfg.py coherence`)

Ran `python3 tools/mfg.py coherence`:
```text
coherence: 244 notes, 0 problems
```
No warnings or errors reported.
