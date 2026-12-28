# Fidelity Audit Comparison: `Coupling-Endpoint`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@gomesTimeDependentFirstOrder2024` (`literature/papers/GomesRicciardi2026/final_version.tex`, equation (2.2) lines 445–449, Assumption 2.1 Item 3 lines 616–620, and Remark 2.3 lines 649–658):
- Let $q > 1$ and $C > 0$, and let $f : (0, \infty) \to \mathbb{R}$ be a continuous nondecreasing function satisfying the power growth bounds
  $$C^{-1} m^{q-1} - C \le f(m) \le C(m^{q-1} + 1) \qquad \forall m > 0,$$
  with coupling primitive $F(m) = \int_0^m f(s)\,ds$ for $m \ge 0$.
- Because $f$ is nondecreasing on $(0, \infty)$ and bounded below near $0^+$ (for instance by $-C$), the right-hand limit $a := \lim_{m \to 0^+} f(m) \in \mathbb{R}$ exists, and $F$ has right-hand derivative $a$ at $m = 0$ and derivative $f(m)$ within $[0, \infty)$ for every $m > 0$.

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/Coupling-Endpoint.md`) states that for $f : \mathbb{R} \to \mathbb{R}$, $q > 1$, and $C > 0$, if $f$ is continuous and nondecreasing on $(0, \infty)$ and satisfies $C^{-1} m^{q-1} - C \le f(m) \le C(m^{q-1} + 1)$ for all $m > 0$, then the right-hand limit $a = \lim_{m \to 0^+} f(m) \in \mathbb{R}$ exists, and the primitive $F(n) = \int_0^n f(s)\,ds$ has derivative within $[0, \infty)$ at every $m \ge 0$ equal to $a$ when $m = 0$ and to $f(m)$ when $m > 0$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/CouplingPrimitive.lean` and `lean/AnalysisBase/Convex/CouplingPrimitive.lean` declare `AnalysisBase.Convex.coupling_endpoint`:
  ```lean
  theorem coupling_endpoint (f : ℝ → ℝ) (q C : ℝ) (hq : 1 < q) (hC : 0 < C)
      (hcont : ContinuousOn f (Ioi 0)) (hmono : MonotoneOn f (Ioi 0))
      (hbound : ∀ m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f m ∧
        f m ≤ C * (m ^ (q - 1) + 1)) :
      ∃ a : ℝ, Filter.Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds a) ∧
        ∀ m, 0 ≤ m →
          HasDerivWithinAt (fun n => ∫ s in (0 : ℝ)..n, f s)
            (if m = 0 then a else f m) (Ici 0) m
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - `Filter.Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds a)` expresses the finite right-hand limit $\lim_{m \to 0^+} f(m) = a$.
  - `HasDerivWithinAt` on `Ici 0` implies differentiability within $[0, \infty)$ at $m = 0$ (right-hand derivative $a$) and at $m > 0$ (derivative $f(m)$).
  - The statement is readable and matches the challenge verbatim.

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `(f : ℝ → ℝ)` | `source` | Coupling function $f$ |
| `(q : ℝ)` | `source` | Growth exponent $q$ |
| `(C : ℝ)` | `source` | Growth bound constant $C$ |
| `(hq : 1 < q)` | `source` | Assumption $q > 1$ |
| `(hC : 0 < C)` | `source` | Assumption $C > 0$ |
| `(hcont : ContinuousOn f (Ioi 0))` | `source` | Continuity of $f$ on $(0, \infty)$ |
| `(hmono : MonotoneOn f (Ioi 0))` | `source` | Monotonicity of $f$ on $(0, \infty)$ |
| `(hbound : ∀ m, 0 < m → C⁻¹ * m ^ (q - 1) - C ≤ f m ∧ f m ≤ C * (m ^ (q - 1) + 1))` | `source` | Two-sided power growth bounds on $(0, \infty)$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: The witness $a \in \mathbb{R}$ depends only on $f$ (specifically its right-hand limit at $0^+$), and is quantified outside $\forall m \ge 0$, matching the source.
- **Definitions in closure**: Uses Mathlib's `ContinuousOn`, `MonotoneOn`, `Filter.Tendsto`, `nhdsWithin`, `HasDerivWithinAt`, `intervalIntegral`, `Set.Ioi`, and `Set.Ici`. No project-defined structures are used.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
