# Fidelity Audit Comparison: `BV-Smooth-L1-Approximation`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy2015`), *Measure Theory and Fine Properties of Functions* (revised ed., 2015), §5.2.2, Theorem 5.3 ("Approximation by smooth functions"), pp. 199–202.
- **Standing assumptions**:
  - $U \subseteq \mathbb{R}^n$ is an open set (§5.1, p. 193).
- **Source premises**:
  - $f \in BV(U)$ (meaning $f \in L^1(U)$ and $\|Df\|(U) < \infty$).
- **Source conclusion and quantifiers**:
  - Full Theorem 5.3 asserts the existence of a sequence $\{f_k\}_{k=1}^\infty \subset BV(U) \cap C^\infty(U)$ such that:
    (i) $f_k \to f$ in $L^1(U)$ as $k \to \infty$, and
    (ii) $\|Df_k\|(U) \to \|Df\|(U)$ as $k \to \infty$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/BV-Smooth-L1-Approximation.md`)**:
  - Explicitly states the $L^1$-approximation component (item (i) of Theorem 5.3): for $d \in \mathbb{N}$, open $\Omega \subseteq \mathbb{R}^d$, and $u \in BV(\Omega)$, there exist functions $v_n : \mathbb{R}^d \to \mathbb{R}$ such that for all $n$, $v_n \in BV(\Omega)$ and $v_n \in C^\infty(\Omega)$, and $\int_\Omega |v_n - u|\,dx \to 0$ as $n \to \infty$, with nothing asserted about the variations $V_\Omega(v_n)$.
  - Both the `Statement` section and the `Fidelity` section explicitly state that the convergence of variations (item (ii) of Theorem 5.3) is omitted here and that the full strict approximation theorem is stated separately in `[[BV-Smooth-Strict-Approximation]]` (`AnalysisBase.BoundedVariation.smooth_strict_approximation` in `Challenges.AnalysisBase.BoundedVariation.SmoothVariation`). This complies with `plan.md` §5 ("If Lean proves a restricted case of a source's theorem, the Statement is that restricted case, and the Fidelity section records how it differs") and §7 (not a weak target standing in for an unstated theorem, since `BV-Smooth-Strict-Approximation` states the full Theorem 5.3).
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/VariationDensity.lean`)**:
  ```lean
  theorem smooth_l1_approximation {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
      {u : E d → ℝ} (hu : MemBV Ω u) :
      ∃ v : ℕ → E d → ℝ,
        (∀ n, MemBV Ω (v n) ∧ ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (v n) Ω) ∧
        Tendsto (fun n => eLpNorm (v n - u) 1 (volume.restrict Ω)) atTop (𝓝 0)
  ```
- **Mathematical Fidelity & Edge Cases**:
  - Smoothness on $\Omega$ is expressed as `ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (v n) Ω`, which is $C^\infty(\Omega)$ (avoiding the bare `⊤ : WithTop ℕ∞` analytic trap at this Mathlib pin).
  - Since `hu : MemBV Ω u` and `MemBV Ω (v n)` both include `Integrable _ (volume.restrict Ω)`, each difference `v n - u` is integrable (and hence a.e. strongly measurable) on $\Omega$, so `eLpNorm (v n - u) 1 (volume.restrict Ω)` equals $\int_\Omega |v_n - u|\,dx$ in `ℝ≥0∞` without any junk-value fallback.
  - Non-vacuity: `u = 0` on any open $\Omega \subseteq \mathbb{R}^d$ satisfies `MemBV Ω u`.

---

## 3. Binder and Hypothesis Classification

Including all binders and hypotheses of `smooth_l1_approximation` and the fields/conjuncts of `MemBV`, `variation`, and `UnitField` from `AnalysisBase.Spec.BoundedVariation.Basic`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$. |
| `{Ω : Set (E d)}` | `source` | Subset $\Omega \subseteq \mathbb{R}^d$. |
| `(hΩ : IsOpen Ω)` | `standing` | Standing convention of Evans–Gariepy Chapter 5 (p. 193) that the domain is open. |
| `{u : E d → ℝ}` | `source` | Scalar function on $\mathbb{R}^d$. |
| `(hu : MemBV Ω u)` — `Integrable u (volume.restrict Ω)` | `source` | $u \in L^1(\Omega)$ from Definition 5.1 (p. 194). |
| `(hu : MemBV Ω u)` — `variation Ω u < ⊤` | `source` | Finite total variation on $\Omega$ from Definition 5.1 (p. 194). |
| `UnitField.val : E d → E d` | `typing` | Vector test field $\varphi : \mathbb{R}^d \to \mathbb{R}^d$ in `variation`. |
| `UnitField.regular : ContDiff ℝ 1 val` | `source` | $\varphi \in C^1$ in Definition 5.1 (p. 194). |
| `UnitField.compact : HasCompactSupport val` | `source` | Compact support of $\varphi$ in Definition 5.1 (p. 194). |
| `UnitField.inside : tsupport val ⊆ Ω` | `source` | $\operatorname{supp}(\varphi) \subset \Omega$ in Definition 5.1 (p. 194). |
| `UnitField.bound : ∀ x, ‖val x‖ ≤ 1` | `source` | $\|\varphi(x)\|_2 \le 1$ in Definition 5.1 (p. 194). |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Witness dependencies**:
  - The approximating sequence `v : ℕ → E d → ℝ` may depend on `d`, `Ω`, and `u` (and the proof obligations `hΩ`, `hu`), matching the source.
- **Definitions in closure**:
  - `AnalysisBase.BoundedVariation.E`, `coordDeriv`, `div`, `UnitField`, `variation`, `MemBV` (in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean`), audited in `Bounded-Variation`.
  - Mathlib definitions: `IsOpen`, `ContDiffOn`, `Filter.Tendsto`, `Filter.atTop`, `nhds`, `MeasureTheory.eLpNorm`, `MeasureTheory.volume`, `MeasureTheory.Measure.restrict`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
