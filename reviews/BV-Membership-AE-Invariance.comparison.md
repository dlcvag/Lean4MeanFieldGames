# Fidelity Audit Comparison: `BV-Membership-AE-Invariance`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (`evansgariepy2015`), Section 5.1 ("Structure Theorem for BV Functions", Definition on p. 193):
- **Context and Quantifiers:** Let $U \subseteq \mathbb{R}^d$ be an open set and let $u, v : U \to \mathbb{R}$ be scalar functions such that $u = v$ $\mathcal{L}^d$-almost everywhere on $U$.
- **Premises and Statement:** Since $L^1(U)$ is defined up to $\mathcal{L}^d$-almost everywhere equality on $U$ and the distributional total variation
  $$
  V_U(u) = \sup \left\{ \int_U u\,\operatorname{div}\varphi\,dx \;\middle|\; \varphi \in C_c^1(U; \mathbb{R}^d), \; |\varphi| \le 1 \right\}
  $$
  depends on $u$ only through Lebesgue integrals over $U$, both $u \in L^1(U)$ and $V_U(u) < \infty$ are invariant under $\mathcal{L}^d$-almost everywhere equality on $U$. Hence $u \in BV(U)$ if and only if $v \in BV(U)$.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$ of $\mathbb{R}^d$ (`E d = EuclideanSpace ℝ (Fin d)`). |
| `{Ω : Set (E d)}` | `source` | Domain $\Omega \subseteq \mathbb{R}^d$ (corresponding to $U$ in the source; openness of $\Omega$ is omitted from `MemBV` and from this theorem because Lebesgue integrability and integration on $\Omega$ are invariant under `volume.restrict Ω`-a.e. equality for any set $\Omega \subseteq \mathbb{R}^d$). |
| `{u : E d → ℝ}` | `source` | First scalar function $u : \mathbb{R}^d \to \mathbb{R}$. |
| `{v : E d → ℝ}` | `source` | Second scalar function $v : \mathbb{R}^d \to \mathbb{R}$. |
| `(huv : u =ᵐ[volume.restrict Ω] v)` | `source` | Source premise that $u = v$ $\mathcal{L}^d$-almost everywhere on $\Omega$. |
| `MemBV` conjunct 1: `Integrable u (volume.restrict Ω)` | `source` | Source requirement $u \in L^1(\Omega)$ (invariant under `u =ᵐ[volume.restrict Ω] v`). |
| `MemBV` conjunct 2: `variation Ω u < ⊤` | `source` | Source requirement $V_\Omega(u) < \infty$ (invariant under `u =ᵐ[volume.restrict Ω] v`). |
| `SubunitTest` fields (`val`, `regular`, `compact`, `inside`, `bound`) | `source` | Fields of `SubunitTest d Ω` appearing via `variation Ω u`, representing $\varphi \in C_c^1(\Omega; \mathbb{R}^d)$ with $\|\varphi(x)\|_2 \le 1$. |

## 3. Theorem Conclusion, Dependencies, and Definition Closure Check

- **Conclusion Dependencies:**
  - The conclusion `MemBV Ω u ↔ MemBV Ω v` is a logical equivalence depending on $(d, \Omega, u, v)$, matching the source property that $BV(\Omega)$ is well-defined on $\mathcal{L}^d \mathbin{\llcorner} \Omega$-a.e. equivalence classes.
- **Vacuity and Junk-Value Check:**
  - Non-vacuous: `u = v = 0`, `Ω = Set.univ` satisfies `huv` and both sides of the equivalence.
  - No junk-value issues: `MemBV` explicitly requires `Integrable u (volume.restrict Ω)` and `Integrable v (volume.restrict Ω)`, which are equivalent under `huv`, and for each `φ : SubunitTest d Ω`, `integral_congr_ae` equates the divergence pairings over `Ω`.
- **Definitions in Closure:**
  - `AnalysisBase.BoundedVariation.E`, `SubunitTest`, `divergence`, `variation`, `MemBV` (`lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`): Faithful to `evansgariepy2015` §5.1.
  - Mathlib's `Filter.EventuallyEq` (`=ᵐ[...]`) and `MeasureTheory.Measure.restrict`: Standard Mathlib definitions.
- **Note vs. Lean / Challenge:**
  - `Challenges/AnalysisBase/BoundedVariation/DerivativeInterface.lean` (`memBV_congr_ae`) matches the prose and formal block in `vault/AnalysisBase/BoundedVariation/BV-Membership-AE-Invariance.md`.

## 4. Mechanical Checks (`mfg.py coherence`)

Ran `python3 tools/mfg.py coherence`:
```text
coherence: 244 notes, 0 problems
```
No warnings or errors reported.
