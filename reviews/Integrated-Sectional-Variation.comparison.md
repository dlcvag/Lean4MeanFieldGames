# Fidelity Audit Comparison: `Integrated-Sectional-Variation`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy`), *Measure Theory and Fine Properties of Functions*, §5.10.2 ("BV functions of several variables", Lemma 1 and Theorem 2, 1st ed. pp. 219–220; 2nd ed. Theorem 5.22, pp. 247–249), and Ambrosio, Fusco, & Pallara (2000), §3.11, Theorem 3.103 ("Slicing of BV functions").
- **Source context and premises**:
  - In the directional slicing of BV derivatives on product domains (adapted here to the time-torus product $\mathbb{R} \times \mathbb{T}^d$ with normalized Haar measure on $\mathbb{T}^d$), suppose $\mu$ is a finite signed Borel measure on $\mathbb{R} \times \mathbb{T}^d$ and $\{\nu_x\}_{x \in \mathbb{T}^d}$ is a measurable family of finite signed Borel measures on $\mathbb{R}$ such that:
    1. For every Borel set $A \subseteq \mathbb{R}$, $x \mapsto \nu_x(A)$ is measurable and integrable on $\mathbb{T}^d$, and $x \mapsto |\nu_x|(A)$ is measurable,
    2. $\int_{\mathbb{T}^d} |\nu_x|(\mathbb{R}) \,dx < \infty$,
    3. For every measurable rectangle $A \times B \subseteq \mathbb{R} \times \mathbb{T}^d$, $\mu(A \times B) = \int_B \nu_x(A) \,dx$.
- **Source conclusion and quantifiers**:
  - For every measurable $A \subseteq \mathbb{R}$ and $B \subseteq \mathbb{T}^d$, the total variation measure $|\mu|$ of $\mu$ on $A \times B$ equals the integrated sectional variation:
    $$
    |\mu|(A \times B) = \int_B |\nu_x|(A) \,dx \in [0, \infty].
    $$

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/Integrated-Sectional-Variation.md`)**:
  States that for $d \in \mathbb{N}$, a finite signed measure $\mu$ on $\mathbb{R} \times \mathbb{T}^d$, and finite signed measures $\nu_x$ on $\mathbb{R}$ ($x \in \mathbb{T}^d$) satisfying measurability and integrability of $x \mapsto \nu_x(A)$, measurability of $x \mapsto |\nu_x|(A)$, $\int |\nu_x|(\mathbb{R})\,dx < \infty$, and $\mu(A \times B) = \int_B \nu_x(A)\,dx$ on all measurable rectangles $A \times B$, the total variation satisfies $|\mu|(A \times B) = \int_B |\nu_x|(A)\,dx$ for all measurable $A \subseteq \mathbb{R}$ and $B \subseteq \mathbb{T}^d$.
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/SectionalBridge.lean`)**:
  ```lean
  theorem sectional_variation_eq {d : ℕ}
      {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
      {ν : UnitAddTorus (Fin d) → SignedMeasure ℝ}
      (hmeas : ∀ A : Set ℝ, MeasurableSet A →
        Measurable (fun x => ν x A) ∧
        Integrable (fun x => ν x A) (torusMeasure d) ∧
        Measurable (fun x => (ν x).variation A))
      (hfinite : (∫⁻ x, (ν x).variation univ ∂torusMeasure d) < ⊤)
      (hrect : ∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
        MeasurableSet A → MeasurableSet B →
        μ (A ×ˢ B) = ∫ x in B, ν x A ∂torusMeasure d) :
      ∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
        MeasurableSet A → MeasurableSet B →
        μ.variation (A ×ˢ B) = ∫⁻ x in B, (ν x).variation A ∂torusMeasure d
  ```
- **Mathematical Fidelity & Edge Cases**:
  - **Upper bound $|\mu|(A \times B) \le \int_B |\nu_x|(A)\,dx$**: The set function $A \times B \mapsto \int_B |\nu_x|(A)\,dx$ defines a finite positive Borel product-kernel measure $\lambda$ on $\mathbb{R} \times \mathbb{T}^d$ (by `hmeas` and `hfinite`), and $|\mu(A \times B)| \le \int_B |\nu_x(A)|\,dx \le \lambda(A \times B)$ on measurable rectangles extends to all Borel sets via the $\pi$-$\lambda$ theorem, giving $|\mu| \le \lambda$.
  - **Lower bound $|\mu|(A \times B) \ge \int_B |\nu_x|(A)\,dx$**: Let $\mathcal{A}_0$ be the countable algebra of finite unions of rational-endpoint intervals in $\mathbb{R}$, and let $\mathcal{Q}_n$ be an increasing sequence of finite partitions in $\mathcal{A}_0$ of $A \in \mathcal{A}_0$ exhausting all finite partitions of $A$ in $\mathcal{A}_0$. Splitting $B$ on each cell $C \in \mathcal{Q}_n$ into the measurable sets $B_{C,+} = \{x \in B \mid \nu_x(C) \ge 0\}$ and $B_{C,-} = \{x \in B \mid \nu_x(C) < 0\}$ produces a finite measurable partition of $A \times B$ on which $\sum_C (|\mu(C \times B_{C,+})| + |\mu(C \times B_{C,-})|) = \int_B \sum_{C \in \mathcal{Q}_n} |\nu_x(C)|\,dx$, which converges monotonically to $\int_B |\nu_x|(A)\,dx$ as $n \to \infty$.
  - Notice `hmeas` includes `Integrable (fun x => ν x A) (torusMeasure d)` so that the Bochner integral `∫ x in B, ν x A ∂torusMeasure d` in `hrect` is never a non-integrable zero fallback, and `Measurable (fun x => (ν x).variation A)` so the Lebesgue integral in the conclusion is over a measurable integrand.
  - Non-vacuity: $\mu = 0$ and $\nu_x = 0$ satisfy all hypotheses.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$. |
| `{μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}` | `source` | Finite signed measure on the time-torus product. |
| `{ν : UnitAddTorus (Fin d) → SignedMeasure ℝ}` | `source` | Family of 1D signed slice measures on $\mathbb{R}$. |
| `(hmeas : ∀ A : Set ℝ, MeasurableSet A → Measurable (fun x => ν x A) ∧ Integrable (fun x => ν x A) (torusMeasure d) ∧ Measurable (fun x => (ν x).variation A))` | `source` | Measurability and integrability of the signed kernel and its variation (matching the conclusion of `temporal_sectional_reconstruction`). |
| `(hfinite : (∫⁻ x, (ν x).variation univ ∂torusMeasure d) < ⊤)` | `source` | Finite integrated sectional variation over $\mathbb{T}^d$. |
| `(hrect : ∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))), MeasurableSet A → MeasurableSet B → μ (A ×ˢ B) = ∫ x in B, ν x A ∂torusMeasure d)` | `source` | Rectangle reconstruction identity for $\mu$. |
| `(A : Set ℝ)` | `source` | Time subset $A \subseteq \mathbb{R}$. |
| `(B : Set (UnitAddTorus (Fin d)))` | `source` | Spatial subset $B \subseteq \mathbb{T}^d$. |
| `MeasurableSet A` | `source` | Borel measurability of $A$. |
| `MeasurableSet B` | `source` | Borel measurability of $B$. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is an equality in `ℝ≥0∞` depending on `d`, `μ`, `ν`, `A`, and `B`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `AnalysisBase.Domains.torusMeasure` (`Measure.pi (fun _ => AddCircle.haarAddCircle)` in `lean/AnalysisBase/Spec/Domains/Torus.lean`, adopted in `docs/SPEC_CHANGES.md` decisions D1–D4).
  - Mathlib definitions: `MeasureTheory.SignedMeasure`, `MeasureTheory.VectorMeasure.variation`, `MeasurableSet`, `Measurable`, `MeasureTheory.Integrable`, `MeasureTheory.integral`, `MeasureTheory.lintegral`, `Set.prod`, `Set.univ`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
