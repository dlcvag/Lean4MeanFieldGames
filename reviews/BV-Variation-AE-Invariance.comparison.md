# Fidelity Audit Comparison: `BV-Variation-AE-Invariance`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy2015`), *Measure Theory and Fine Properties of Functions* (revised ed., 2015), §5.1, Definition 5.1, p. 194.
- **Standing assumptions**:
  - Functions in $L^1(\Omega)$ (and Lebesgue integrals over $\Omega \subseteq \mathbb{R}^d$) depend only on the $\mathcal{L}^d$-almost-everywhere equivalence class on $\Omega$.
- **Source premises**:
  - $u, v : \mathbb{R}^d \to \mathbb{R}$ satisfy $u = v$ $\mathcal{L}^d$-almost everywhere on $\Omega \subseteq \mathbb{R}^d$.
- **Source conclusion and quantifiers**:
  - For every test field $\varphi \in C_c^1(\Omega; \mathbb{R}^d)$ with $|\varphi| \le 1$, $\int_\Omega u \operatorname{div} \varphi \,dx = \int_\Omega v \operatorname{div} \varphi \,dx$, and hence the variational suprema coincide: $V_\Omega(u) = V_\Omega(v)$ in $[0, \infty]$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/BV-Variation-AE-Invariance.md`)**:
  States that for $d \in \mathbb{N}$, $\Omega \subseteq \mathbb{R}^d$, and $u, v : \mathbb{R}^d \to \mathbb{R}$ that agree almost everywhere on $\Omega$ for Lebesgue measure, $V_\Omega(u) = V_\Omega(v)$ in $[0, \infty]$.
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/DerivativeInterface.lean`)**:
  ```lean
  theorem variation_congr_ae {d : ℕ} {Ω : Set (E d)} {u v : E d → ℝ}
      (huv : u =ᵐ[volume.restrict Ω] v) : variation Ω u = variation Ω v
  ```
- **Mathematical Fidelity & Edge Cases**:
  - For any $\varphi : \text{UnitField } d\ \Omega$, `huv : u =ᵐ[volume.restrict Ω] v` implies `(fun x => u x * div φ.val x) =ᵐ[volume.restrict Ω] (fun x => v x * div φ.val x)`.
  - By `MeasureTheory.integral_congr_ae`, the Bochner integrals over `volume.restrict Ω` agree term-by-term (whether the integrand is integrable or not, since integrability itself is invariant under `=ᵐ[volume.restrict Ω]`), so the suprema `variation Ω u` and `variation Ω v` are identical.
  - Openness of $\Omega$ and integrability of $u, v$ are not needed for this congruence, matching both the note and the Lean statement.
  - Non-vacuity: `u = v = 0` on any $\Omega \subseteq \mathbb{R}^d$ satisfies `u =ᵐ[volume.restrict Ω] v`.

---

## 3. Binder and Hypothesis Classification

Including all binders and hypotheses of `variation_congr_ae` and the fields of `UnitField` used in `variation` (`AnalysisBase.Spec.BoundedVariation.Basic`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$. |
| `{Ω : Set (E d)}` | `source` | Subset $\Omega \subseteq \mathbb{R}^d$. |
| `{u : E d → ℝ}` | `source` | First scalar function on $\mathbb{R}^d$. |
| `{v : E d → ℝ}` | `source` | Second scalar function on $\mathbb{R}^d$. |
| `(huv : u =ᵐ[volume.restrict Ω] v)` | `source` | Hypothesis that $u$ and $v$ agree Lebesgue-a.e. on $\Omega$. |
| `UnitField.val : E d → E d` | `typing` | Vector test field $\varphi : \mathbb{R}^d \to \mathbb{R}^d$ in `variation`. |
| `UnitField.regular : ContDiff ℝ 1 val` | `source` | $\varphi \in C^1$ in Definition 5.1 (p. 194). |
| `UnitField.compact : HasCompactSupport val` | `source` | Compact support of $\varphi$ in Definition 5.1 (p. 194). |
| `UnitField.inside : tsupport val ⊆ Ω` | `source` | $\operatorname{supp}(\varphi) \subset \Omega$ in Definition 5.1 (p. 194). |
| `UnitField.bound : ∀ x, ‖val x‖ ≤ 1` | `source` | $\|\varphi(x)\|_2 \le 1$ in Definition 5.1 (p. 194). |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is an equality in `ℝ≥0∞` depending on `d`, `Ω`, `u`, and `v`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `AnalysisBase.BoundedVariation.E`, `coordDeriv`, `div`, `UnitField`, `variation` (in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`), audited in `Bounded-Variation`.
  - Mathlib definitions: `Filter.EventuallyEq` (`=ᵐ[...]`), `MeasureTheory.volume`, `MeasureTheory.Measure.restrict`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
