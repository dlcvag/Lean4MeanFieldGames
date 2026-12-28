# Fidelity Audit Comparison: `BV-Variation-Lower-Semicontinuity`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy2015`), *Measure Theory and Fine Properties of Functions* (revised ed., 2015), §5.2.1, Theorem 5.2 ("Lower semicontinuity of variation measure"), p. 199.
- **Standing assumptions**:
  - $U \subseteq \mathbb{R}^n$ is an open set (§5.1, p. 193).
- **Source premises**:
  - $f_k \in BV(U)$ ($k = 1, 2, \dots$),
  - $f \in L^1_{\text{loc}}(U)$, and $f_k \to f$ in $L^1_{\text{loc}}(U)$ as $k \to \infty$ (i.e., $\int_K |f_k - f|\,dx \to 0$ for every compact $K \subseteq U$).
- **Source conclusion and quantifiers**:
  - $\|Df\|(U) \le \liminf_{k \to \infty} \|Df_k\|(U)$ in $[0, \infty]$ (where $\|Df\|(U)$ is the divergence-test variation $V_U(f)$).

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/BV-Variation-Lower-Semicontinuity.md`)**:
  States that for $d \in \mathbb{N}$, open $\Omega \subseteq \mathbb{R}^d$, $u_n \in BV(\Omega)$ for all $n$, and $v : \mathbb{R}^d \to \mathbb{R}$ locally integrable on $\Omega$ such that $\int_K |u_n - v|\,dx \to 0$ for every compact $K \subseteq \Omega$, we have $V_\Omega(v) \le \liminf_{n \to \infty} V_\Omega(u_n)$ in $[0, \infty]$.
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/VariationDensity.lean`)**:
  ```lean
  theorem variation_lowerSemicontinuous {d : ℕ} {Ω : Set (E d)} (_hΩ : IsOpen Ω)
      {u : ℕ → E d → ℝ} {v : E d → ℝ}
      (hu : ∀ n, MemBV Ω (u n)) (hv : LocallyIntegrableOn v Ω)
      (hconv : ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
        Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0)) :
      variation Ω v ≤ Filter.liminf (fun n => variation Ω (u n)) atTop
  ```
- **Mathematical Fidelity & Edge Cases**:
  - Exact match with Theorem 5.2 of Evans & Gariepy (2015), p. 199.
  - Because `hu n` includes `Integrable (u n) (volume.restrict Ω)` and `hv` is `LocallyIntegrableOn v Ω`, on every compact $K \subseteq \Omega$ both `u n` and `v` are integrable on $K$, so `eLpNorm (u n - v) 1 (volume.restrict K)` equals $\int_K |u_n - v|\,dx$ in `ℝ≥0∞` without any non-measurable `⊤` trap, and for every test field $\varphi : \text{UnitField } d\ \Omega$ (whose compact support $K = \operatorname{tsupport}(\varphi) \subseteq \Omega$), both $u_n \operatorname{div} \varphi$ and $v \operatorname{div} \varphi$ are integrable on $\Omega$.
  - Since `ℝ≥0∞` is a complete linear order, `Filter.liminf` is always well-defined without boundedness side conditions.
  - Non-vacuity: `u n = 0` and `v = 0` on any open $\Omega \subseteq \mathbb{R}^d$ satisfy all hypotheses.

---

## 3. Binder and Hypothesis Classification

Including all binders and hypotheses of `variation_lowerSemicontinuous` and the fields/conjuncts of `MemBV`, `variation`, and `UnitField` from `AnalysisBase.Spec.BoundedVariation.Basic`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$. |
| `{Ω : Set (E d)}` | `source` | Subset $\Omega \subseteq \mathbb{R}^d$. |
| `(_hΩ : IsOpen Ω)` | `standing` | Standing convention of Evans–Gariepy Chapter 5 (p. 193) that the domain is open. |
| `{u : ℕ → E d → ℝ}` | `source` | Sequence of functions $u_n$. |
| `{v : E d → ℝ}` | `source` | Limit function $v$. |
| `(hu : ∀ n, MemBV Ω (u n))` — `Integrable (u n) (volume.restrict Ω)` | `source` | $u_n \in L^1(\Omega)$ from $u_n \in BV(\Omega)$ (Theorem 5.2, p. 199). |
| `(hu : ∀ n, MemBV Ω (u n))` — `variation Ω (u n) < ⊤` | `source` | Finite variation of $u_n$ from $u_n \in BV(\Omega)$ (Theorem 5.2, p. 199). |
| `(hv : LocallyIntegrableOn v Ω)` | `source` | $v \in L^1_{\text{loc}}(\Omega)$ (Theorem 5.2, p. 199). |
| `(hconv : ∀ K : Set (E d), IsCompact K → K ⊆ Ω → Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0))` | `source` | Convergence $u_n \to v$ in $L^1_{\text{loc}}(\Omega)$ (Theorem 5.2, p. 199). |
| `UnitField.val : E d → E d` | `typing` | Vector test field $\varphi : \mathbb{R}^d \to \mathbb{R}^d$ in `variation`. |
| `UnitField.regular : ContDiff ℝ 1 val` | `source` | $\varphi \in C^1$ in Definition 5.1 (p. 194). |
| `UnitField.compact : HasCompactSupport val` | `source` | Compact support of $\varphi$ in Definition 5.1 (p. 194). |
| `UnitField.inside : tsupport val ⊆ Ω` | `source` | $\operatorname{supp}(\varphi) \subset \Omega$ in Definition 5.1 (p. 194). |
| `UnitField.bound : ∀ x, ‖val x‖ ≤ 1` | `source` | $\|\varphi(x)\|_2 \le 1$ in Definition 5.1 (p. 194). |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is an inequality in `ℝ≥0∞` depending on `d`, `Ω`, `u`, and `v`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `AnalysisBase.BoundedVariation.E`, `coordDeriv`, `div`, `UnitField`, `variation`, `MemBV` (in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`), audited in `Bounded-Variation`.
  - Mathlib definitions: `IsOpen`, `MeasureTheory.LocallyIntegrableOn`, `IsCompact`, `Filter.Tendsto`, `Filter.atTop`, `Filter.liminf`, `nhds`, `MeasureTheory.eLpNorm`, `MeasureTheory.volume`, `MeasureTheory.Measure.restrict`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
