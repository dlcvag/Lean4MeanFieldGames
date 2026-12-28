# Fidelity audit: `Almost-Periodic-Function`

- **Note:** `vault/AnalysisBase/FunctionalAnalysis/Almost-Periodic-Function.md`
- **Lean declarations:**
  - `AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic`
  - `AnalysisBase.FunctionalAnalysis.translate`
- **Spec file:** `lean/AnalysisBase/Spec/FunctionalAnalysis/AlmostPeriodic.lean` (lines 29–46)
- **Challenge:** none (definition note)
- **Fingerprint:** `864524fefacda62f19be8e169b7aae4ccd421197fe821cd804cef3efcd894974`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Definition 5.1 (`chapter-almostperiodic.tex`, lines 58–65).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `chapter-almostperiodic.tex` (lines 58–65):
- **Definition 5.1:** Let $f \in \mathrm{BUC}(\mathbb{R}^n)$ (bounded uniformly continuous real-valued functions on $\mathbb{R}^n$, equipped with the uniform/supremum norm). We say that $f$ is *almost periodic* if the family of translates $\{f(\cdot + z) : z \in \mathbb{R}^n\}$ is relatively compact in $\mathrm{BUC}(\mathbb{R}^n)$.
- Auxiliary operation: for $f \in \mathrm{BUC}(\mathbb{R}^n)$ and $z \in \mathbb{R}^n$, the translate $f(\cdot + z)$ is the function $x \mapsto f(x + z)$, which also belongs to $\mathrm{BUC}(\mathbb{R}^n)$ with the same uniform norm.

## Binder and hypothesis audit

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` (in `IsAlmostPeriodic`) | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (explicit Euclidean setting per section 14; includes $n = 0$, where $\mathbb{R}^0$ is a singleton and every function is constant and almost periodic). |
| `f` (in `IsAlmostPeriodic`) | `(f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)` | source | Bounded continuous function $f : \mathbb{R}^n \to \mathbb{R}$; uniform continuity is placed as the first conjunct in the body so the domain of the predicate matches $f \in \mathrm{BUC}(\mathbb{R}^n)$. |
| `n` (in `translate`) | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (explicit Euclidean setting per section 14). |
| `f` (in `translate`) | `(f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)` | source | Bounded continuous function being translated. |
| `z` (in `translate`) | `(z : EuclideanSpace ℝ (Fin n))` | source | Translation vector $z \in \mathbb{R}^n$ in $f(\cdot + z)$. |

No `excess` hypotheses appear.

## Five separate definition verdicts

### 1. Body
- **`IsAlmostPeriodic` — PASS:** `UniformContinuous f ∧ IsCompact (closure (Set.range (translate f)))`. Requiring `f ∈ C_b(ℝⁿ)` together with `UniformContinuous f` is equivalent to $f \in \mathrm{BUC}(\mathbb{R}^n)$. Because $\mathrm{BUC}(\mathbb{R}^n)$ is a closed subspace of $C_b(\mathbb{R}^n)$ under the uniform norm and every translate `translate f z` of a uniformly continuous function is uniformly continuous (since $x \mapsto x + z$ is an isometry), the closure of `Set.range (translate f)` in $C_b(\mathbb{R}^n)$ lies in $\mathrm{BUC}(\mathbb{R}^n)$ and agrees with its closure in $\mathrm{BUC}(\mathbb{R}^n)$. Compactness in the subspace topology equals compactness in the ambient space, so this matches Tran's Definition 5.1 identically.
- **`translate` — PASS:** `BoundedContinuousFunction.mkOfBound ⟨fun x => f (x + z), ...⟩ (2 * ‖f‖) ...` defines the bounded continuous function $x \mapsto f(x + z)$, with pointwise evaluation `translate f z x = f (x + z)` by `rfl`.

### 2. Carrier / type
- **`IsAlmostPeriodic` — PASS:** Predicate `Prop` on `EuclideanSpace ℝ (Fin n) →ᵇ ℝ` (`C_b(ℝⁿ)` with the supremum norm), parameterized by `{n : ℕ}`. Using Mathlib's `BoundedContinuousFunction` avoids defining a bespoke `BUC` Banach-space type while capturing the exact same class of functions (`f ∈ BUC(ℝⁿ)`) via the `UniformContinuous f` conjunct; matches section 14's explicit Euclidean setting.
- **`translate` — PASS:** Maps `EuclideanSpace ℝ (Fin n) →ᵇ ℝ` and `EuclideanSpace ℝ (Fin n)` into `EuclideanSpace ℝ (Fin n) →ᵇ ℝ`.

### 3. Well-definedness independently of representatives
- **`IsAlmostPeriodic` — PASS:** `BoundedContinuousFunction` is extensional (`BoundedContinuousFunction.ext`), with no quotient or representative ambiguity.
- **`translate` — PASS:** The oscillation bound `2 * ‖f‖` and the continuity/bound proofs passed to `BoundedContinuousFunction.mkOfBound` do not affect equality in `BoundedContinuousFunction`, which is determined solely by the pointwise map `x ↦ f (x + z)`.

### 4. Characterization vs consistency
- **`IsAlmostPeriodic` — PASS:** Exact biconditional characterization of Tran's Definition 5.1 (relative compactness of translates in $\mathrm{BUC}(\mathbb{R}^n)$ for $f \in \mathrm{BUC}(\mathbb{R}^n)$), not merely a weaker or stronger condition.
- **`translate` — PASS:** Exact definition of the translation map $z \mapsto f(\cdot + z)$ on $C_b(\mathbb{R}^n)$.

### 5. Arbitrary choice / junk values
- **`IsAlmostPeriodic` — PASS:** Uses no `Classical.choose` and no junk values. For every `n : ℕ`, `EuclideanSpace ℝ (Fin n)` is nonempty and `f` is bounded, so the uniform norm on `EuclideanSpace ℝ (Fin n) →ᵇ ℝ` is the genuine supremum of $\lvert f(x) \rvert$.
- **`translate` — PASS:** Marked `noncomputable` only because `‖f‖` inside the oscillation bound `2 * ‖f‖` uses `Real.sSup`; that bound is purely a proof witness for boundedness, and the defined function `x ↦ f (x + z)` involves no arbitrary choice or junk values.

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** Satisfied by constants and all continuous $\mathbb{Z}^n$-periodic functions (and finite sums of periodic functions with arbitrary periods); falsified for $n \ge 1$ by $f(x) = \arctan(x_1) \in \mathrm{BUC}(\mathbb{R}^n)$, whose translates $f(\cdot + k e_1)$ converge pointwise to $\pi/2$ while maintaining uniform distance $\pi$ from $\pi/2$, so no subsequence converges uniformly.
- **Vault note accuracy:** The note's statement, behaviour section (including all cited library lemma names `isAlmostPeriodic_iff_seq`, `isAlmostPeriodic_iff_totallyBounded`, `isAlmostPeriodic_zero`, `IsAlmostPeriodic.add`, `isAlmostPeriodic_sum`), fidelity section (Definition 5.1, `chapter-almostperiodic.tex`, lines 58–65; `docs/SPEC_CHANGES.md` entry of 11 December 2026), and vacuity check all accurately match `lean/AnalysisBase/Spec/FunctionalAnalysis/AlmostPeriodic.lean` and Tran (2021).
- **Coherence:** `mfg.py coherence` on this branch reports `1193 notes, 0 problems`.
