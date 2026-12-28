# Fidelity Audit Comparison: `BV-Derivative-AE-Invariance`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (`evansgariepy2015`), Section 5.1 ("Structure Theorem for BV Functions", Definition on p. 193, Theorem 5.1 on pp. 194–195, and notation on pp. 196–197):
- **Context and Quantifiers:** Let $U \subseteq \mathbb{R}^d$ be an open set, let $u, v : U \to \mathbb{R}$ be functions such that $u = v$ $\mathcal{L}^d$-almost everywhere on $U$, and let $D$ be a finite $\mathbb{R}^d$-valued Radon measure on $U$.
- **Premises and Statement:** Since $L^1(U)$ is defined up to $\mathcal{L}^d$-almost everywhere equality on $U$ and the distributional integration-by-parts pairing
  $$
  \int_U u\,\frac{\partial \varphi}{\partial x_i}\,dx = -\int_U \varphi\,dD_i \quad \forall \varphi \in C_c^1(U), \; i \in \{1, \dots, d\}
  $$
  depends on $u$ only through Lebesgue integrals over $U$, $D$ represents the weak gradient $[Du]$ of $u \in BV(U)$ on $U$ if and only if $D$ represents the weak gradient $[Dv]$ of $v \in BV(U)$ on $U$.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$ of $\mathbb{R}^d$ (`E d = EuclideanSpace ℝ (Fin d)`). |
| `{Ω : Set (E d)}` | `source` | Domain $\Omega \subseteq \mathbb{R}^d$ (corresponding to $U$ in the source; openness of $\Omega$ is omitted from `HasBVGradient` and from this congruence theorem because Lebesgue integrability and integration on $\Omega$ are invariant under `volume.restrict Ω`-a.e. equality for any set $\Omega \subseteq \mathbb{R}^d$). |
| `{u : E d → ℝ}` | `source` | First scalar function $u : \mathbb{R}^d \to \mathbb{R}$. |
| `{v : E d → ℝ}` | `source` | Second scalar function $v : \mathbb{R}^d \to \mathbb{R}$. |
| `{D : VectorMeasure (E d) (E d)}` | `source` | Candidate weak gradient vector measure $D$ on $\mathbb{R}^d$. |
| `(huv : u =ᵐ[volume.restrict Ω] v)` | `source` | Source premise that $u = v$ $\mathcal{L}^d$-almost everywhere on $\Omega$. |
| `HasBVGradient` field 1: `Integrable u (volume.restrict Ω)` | `source` | Source requirement $u \in L^1(\Omega)$ (invariant under `u =ᵐ[volume.restrict Ω] v`). |
| `HasBVGradient` field 2: `D.variation univ < ⊤` | `source` | Source requirement $\|Du\|(\Omega) < \infty$ (independent of $u, v$). |
| `HasBVGradient` field 3: `D.variation Ωᶜ = 0` | `source` | Canonical zero-extension convention on $\Omega^c$ (independent of $u, v$). |
| `HasBVGradient` field 4: `∀ φ : ScalarTest d Ω, ...` | `source` | Integration-by-parts identity $\int_\Omega u\,\partial_i \varphi\,dx = -\int \varphi\,dD_i$ (invariant under `u =ᵐ[volume.restrict Ω] v`). |
| `ScalarTest.val : E d → ℝ` | `source` | Underlying scalar test function $\varphi : \mathbb{R}^d \to \mathbb{R}$. |
| `ScalarTest.regular : ContDiff ℝ 1 val` | `source` | Source test regularity $\varphi \in C^1(\mathbb{R}^d)$. |
| `ScalarTest.compact : HasCompactSupport val` | `source` | Source compact support requirement. |
| `ScalarTest.inside : tsupport val ⊆ Ω` | `source` | Source requirement $\operatorname{supp}(\varphi) \Subset \Omega$. |

## 3. Theorem Conclusion, Dependencies, and Definition Closure Check

- **Conclusion Dependencies:**
  - The conclusion `HasBVGradient Ω u D ↔ HasBVGradient Ω v D` is a logical equivalence depending on $(d, \Omega, u, v, D)$, matching the source property that the weak gradient relation depends only on the $\mathcal{L}^d \mathbin{\llcorner} \Omega$-a.e. equivalence class of the function.
- **Vacuity and Junk-Value Check:**
  - Non-vacuous: `u = v = 0`, `Ω = Set.univ`, `D = 0` satisfies `huv` and both sides of the equivalence.
  - No junk-value issues: `HasBVGradient` explicitly requires `Integrable u (volume.restrict Ω)` and `Integrable (fun x => u x * fderiv ℝ φ.val x (EuclideanSpace.single i 1)) (volume.restrict Ω)`, both of which are preserved by `Filter.EventuallyEq.mul huv Filter.EventuallyEq.rfl`, and `MeasureTheory.integral_congr_ae` equates the integrals.
- **Definitions in Closure:**
  - `AnalysisBase.BoundedVariation.E`, `ScalarTest`, `HasBVGradient` (`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`): Faithful to `evansgariepy2015` §5.1.
  - Mathlib's `Filter.EventuallyEq` (`=ᵐ[...]`), `MeasureTheory.Measure.restrict`, and `MeasureTheory.VectorMeasure`: Standard Mathlib definitions.
- **Note vs. Lean / Challenge:**
  - `Challenges/AnalysisBase/BoundedVariation/DerivativeInterface.lean` (`hasBVGradient_congr_ae`) matches the prose and formal block in `vault/AnalysisBase/BoundedVariation/BV-Derivative-AE-Invariance.md`.

## 4. Mechanical Checks (`mfg.py coherence`)

Ran `python3 tools/mfg.py coherence`:
```text
coherence: 244 notes, 0 problems
```
No warnings or errors reported.
