# Fidelity Audit Comparison: `HalfLine-Conjugate-Optimizer`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

From `@gomesTimeDependentFirstOrder2024` (`literature/papers/GomesRicciardi2026/final_version.tex`, equation (2.2) lines 445–449, Assumption 2.1 Item 3 lines 616–621, equation (2.6) lines 637–640, and Remark 2.3 lines 649–659) and `@Ekeland` (Chapter I, §5, Proposition 5.1, p. 21):
- Let $q > 1$ and $C > 0$, and let $F, f : \mathbb{R} \to \mathbb{R}$ be such that:
  1. $F$ is strictly convex on $[0, \infty)$;
  2. for every $m \ge 0$, $F$ has derivative within $[0, \infty)$ at $m$ equal to $f(m)$ (in particular, $f(0) = F'(0^+)$ is the right-hand derivative at $0$);
  3. for every $m \ge 0$, $F(m) \ge C^{-1} m^q - C$.
- Extend $F$ to $\mathbb{R}$ by $+\infty$ for $m < 0$, and let $F^*(s) = \sup_{m \ge 0} (s m - F(m))$ be its Fenchel conjugate.
- Then:
  - $F^*$ is finite on $\mathbb{R}$, differentiable everywhere on $\mathbb{R}$, and strictly convex on the active half-line $(f(0), \infty)$;
  - for every $s \in \mathbb{R}$, there exists a unique $m \ge 0$ attaining $F^*(s) = s m - F(m)$, and this $m$ satisfies $(F^*)'(s) = m$, $m = 0 \iff s \le f(0)$, and $m > 0 \implies f(m) = s$.

## 2. Comparison: Source vs. Note vs. Lean

- **Source vs. Note**: The note (`vault/AnalysisBase/Convex/HalfLine-Conjugate-Optimizer.md`) states the exact properties above for $F, f : \mathbb{R} \to \mathbb{R}$ with $q > 1$ and $C > 0$.
- **Note vs. Lean**: Both `Challenges/AnalysisBase/Convex/ConjugateOptimizer.lean` and `lean/AnalysisBase/Convex/ConjugateOptimizer.lean` declare `AnalysisBase.Convex.halfLine_conjugate_optimizer`:
  ```lean
  theorem halfLine_conjugate_optimizer (F f : ℝ → ℝ) (q C : ℝ)
      (hq : 1 < q) (hC : 0 < C) (hstrict : StrictConvexOn ℝ (Ici 0) F)
      (hderiv : ∀ m, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)
      (hlower : ∀ m, 0 ≤ m → C⁻¹ * m ^ q - C ≤ F m) :
      StrictConvexOn ℝ (Ioi (f 0)) (fun s =>
        (conjugate (fun m => if 0 ≤ m then (F m : EReal) else ⊤)
          (s • ContinuousLinearMap.id ℝ ℝ)).toReal) ∧
      ∀ s, ∃! m, 0 ≤ m ∧
        conjugate (fun n => if 0 ≤ n then (F n : EReal) else ⊤)
          (s • ContinuousLinearMap.id ℝ ℝ) = ((s * m - F m : ℝ) : EReal) ∧
        HasDerivAt (fun t =>
          (conjugate (fun n => if 0 ≤ n then (F n : EReal) else ⊤)
            (t • ContinuousLinearMap.id ℝ ℝ)).toReal) m s ∧
        (m = 0 ↔ s ≤ f 0) ∧ (0 < m → f m = s)
  ```
- **Vacuity, Junk Values, Readability, and Weak Targets**:
  - The equality `conjugate (...) (s • ContinuousLinearMap.id ℝ ℝ) = ((s * m - F m : ℝ) : EReal)` proves that the `EReal`-valued conjugate is a finite real at every $s \in \mathbb{R}$, so `.toReal` is never a junk value.
  - Strict convexity is stated on `Ioi (f 0)` where $m(s) > 0$ is strictly increasing (whereas on $(-\infty, f(0)]$, $F^*(s) = -F(0)$ is constant).

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `(F : ℝ → ℝ)` | `source` | Coupling primitive $F$ on $[0, \infty)$ |
| `(f : ℝ → ℝ)` | `source` | Coupling derivative $f$ on $[0, \infty)$ |
| `(q : ℝ)` | `source` | Coercivity exponent $q$ |
| `(C : ℝ)` | `source` | Coercivity constant $C$ |
| `(hq : 1 < q)` | `source` | Superlinear exponent $q > 1$ |
| `(hC : 0 < C)` | `source` | Positivity of constant $C > 0$ |
| `(hstrict : StrictConvexOn ℝ (Ici 0) F)` | `source` | Strict convexity of $F$ on $[0, \infty)$ |
| `(hderiv : ∀ m, 0 ≤ m → HasDerivWithinAt F (f m) (Ici 0) m)` | `source` | Derivative of $F$ within $[0, \infty)$ equals $f(m)$ for all $m \ge 0$ |
| `(hlower : ∀ m, 0 ≤ m → C⁻¹ * m ^ q - C ≤ F m)` | `source` | Lower power growth bound on $[0, \infty)$ |

## 4. Constant and Witness Dependencies and Definitions in Closure

- **Existential witness dependencies**: For each $s \in \mathbb{R}$, the unique maximizer $m \ge 0$ depends on $(F, f, s)$, matching the source.
- **Definitions in closure**:
  - `AnalysisBase.Convex.conjugate` (`lean/AnalysisBase/Spec/Convex/Basic.lean`): Audited (`Fenchel-Conjugate`, `PASS`).
  - Mathlib's `StrictConvexOn`, `HasDerivWithinAt`, `HasDerivAt`, `ContinuousLinearMap.id`, `Set.Ici`, `Set.Ioi`, `EReal.toReal`.

## 5. Mechanical Warnings (`mfg.py coherence`)

- No mechanical warnings from `mfg.py coherence`.
