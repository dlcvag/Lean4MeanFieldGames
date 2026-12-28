# Fidelity Audit Comparison: `Temporal-Sectional-Derivative-Reconstruction`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy`), *Measure Theory and Fine Properties of Functions*, §5.10.1, Theorem 1 (1st ed. p. 217; 2nd ed. Theorem 5.21, p. 245) and §5.10.2, Lemma 1 and Theorem 2 (1st ed. pp. 219–220; 2nd ed. Lemma 5.6 and Theorem 5.22, pp. 247–249), and Ambrosio, Fusco, & Pallara (2000), §3.11, Theorem 3.103.
- **Source context and premises**:
  - Let $T > 0$, let $u \in L^1((0, T) \times \mathbb{T}^d)$, and let $\mu$ be a finite signed Borel measure on $\mathbb{R} \times \mathbb{T}^d$ concentrated on $(0, T) \times \mathbb{T}^d$ ($|\mu|(((0, T) \times \mathbb{T}^d)^c) = 0$) that represents the weak time derivative of $u$:
    $$
    \int_{\mathbb{R} \times \mathbb{T}^d} \varphi \,d\mu = -\int_{(0, T) \times \mathbb{T}^d} u \, \partial_t \varphi \,dt\,dx
    $$
    for every spatially periodic $C^1$ test function $\varphi$ vanishing at $t = 0$ and $t = T$.
- **Source conclusion and quantifiers**:
  - There exist a jointly Borel-measurable representative $v : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$ equal to $u$ almost everywhere on $(0, T) \times \mathbb{T}^d$ and a family of finite signed Borel measures $\{\nu_x\}_{x \in \mathbb{T}^d}$ on $\mathbb{R}$ such that:
    1. For Haar-almost every $x \in \mathbb{T}^d$, $t \mapsto v(t, x)$ has bounded pointwise variation on $\mathbb{R}$, is right-continuous everywhere, continuous at $T$, constant on $(-\infty, 0]$ and $[T, \infty)$, is integrable on $(0, T)$, and has Stieltjes measure $\nu_x$ supported in $(0, T)$ satisfying the 1D distributional derivative identity on $(0, T)$;
    2. For every Borel set $A \subseteq \mathbb{R}$, $x \mapsto \nu_x(A)$ is measurable and integrable on $\mathbb{T}^d$, and $x \mapsto |\nu_x|(A)$ is measurable, with $\int_{\mathbb{T}^d} |\nu_x|(\mathbb{R}) \,dx < \infty$;
    3. For all measurable $A \subseteq \mathbb{R}$ and $B \subseteq \mathbb{T}^d$, $\mu(A \times B) = \int_B \nu_x(A) \,dx$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/Temporal-Sectional-Derivative-Reconstruction.md`)**:
  States the existence of a jointly measurable $v$ equal to $u$ a.e. for $\mu_{d,T}$ and signed slice measures $\nu_x$ on $\mathbb{R}$ satisfying all four bullet points above.
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/SectionalBridge.lean`)**:
  ```lean
  theorem temporal_sectional_reconstruction {d : ℕ} {T : ℝ} (hT : 0 < T)
      {u : ℝ × UnitAddTorus (Fin d) → ℝ}
      {μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
      (hu : Integrable u (cylinderMeasure d T))
      (hμ : μ.variation (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))))ᶜ = 0)
      (htime : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
        μ.Integrable φ.toCylinder ∧
        Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧
        (∫ᵛ z, φ.toCylinder z ∂•μ) =
          -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T)) :
      ∃ (v : ℝ × UnitAddTorus (Fin d) → ℝ)
        (ν : UnitAddTorus (Fin d) → SignedMeasure ℝ),
        Measurable v ∧ v =ᵐ[cylinderMeasure d T] u ∧
        (∀ᵐ x ∂torusMeasure d,
          ∃ hv : BoundedVariationOn (fun t => v (t, x)) univ,
            (∀ t, ContinuousWithinAt (fun s => v (s, x)) (Ici t) t) ∧
            ContinuousAt (fun t => v (t, x)) T ∧
            (∀ t ≤ 0, v (t, x) = v (0, x)) ∧
            (∀ t, T ≤ t → v (t, x) = v (T, x)) ∧
            ν x = hv.vectorMeasure ∧ (ν x).variation (Ioo 0 T)ᶜ = 0 ∧
            Integrable (fun t => v (t, x)) (volume.restrict (Ioo 0 T)) ∧
            ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
              tsupport ψ ⊆ Ioo 0 T →
              (ν x).Integrable ψ ∧
              Integrable (fun t => v (t, x) * deriv ψ t) (volume.restrict (Ioo 0 T)) ∧
              (∫ᵛ t, ψ t ∂•ν x) = -(∫ t in Ioo 0 T, v (t, x) * deriv ψ t)) ∧
        (∀ A : Set ℝ, MeasurableSet A →
          Measurable (fun x => ν x A) ∧
          Integrable (fun x => ν x A) (torusMeasure d) ∧
          Measurable (fun x => (ν x).variation A)) ∧
        (∫⁻ x, (ν x).variation univ ∂torusMeasure d) < ⊤ ∧
        (∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
          MeasurableSet A → MeasurableSet B →
          μ (A ×ˢ B) = ∫ x in B, ν x A ∂torusMeasure d)
  ```
- **Mathematical Fidelity & Edge Cases**:
  - Testing `htime` with separated functions $\varphi(t, x) = \psi(t)\chi(x)$ ($\psi \in C_c^1((0, T))$, $\chi \in C^1(\mathbb{T}^d)$) shows that for every fixed $\psi \in C_c^1((0, T))$, the signed spatial measure $B \mapsto \int_{(0, T) \times B} \psi(t)\,d\mu(t, x)$ has $L^1(\mathbb{T}^d)$ density $-\int_0^T u(t, x)\psi'(t)\,dt$ with respect to `torusMeasure d`. Consequently, if `torusMeasure d B = 0`, then $\mu(A \times B') = 0$ for all Borel $A \subseteq \mathbb{R}$ and $B' \subseteq B$, so the spatial marginal of $|\mu|$ is absolutely continuous with respect to `torusMeasure d`.
  - Disintegrating $\mu$ with respect to `torusMeasure d` produces a measurable signed kernel $\nu_x$ on $(0, T)$ with $\int |\nu_x|(\mathbb{R})\,dx = |\mu|(\mathbb{R} \times \mathbb{T}^d) < \infty$ and $\mu(A \times B) = \int_B \nu_x(A)\,dx$, and applying the 1D normalization of `interval_derivative_iff_normalized` fiberwise (using a jointly measurable cumulative distribution $v_0(t, x) = \nu_x((0, t])$ plus the a.e.-constant section offset) yields the jointly Borel-measurable representative $v$.
  - Every integral identity in the hypotheses and conclusions carries explicit integrability guards, preventing any junk-integral fallback.
  - Non-vacuity: $u = 0$, $\mu = 0$, $v = 0$, and $\nu_x = 0$ satisfy all hypotheses and conclusions for any $T > 0$.

---

## 3. Binder and Hypothesis Classification

Including all binders and hypotheses of `temporal_sectional_reconstruction` and the fields/conjuncts of `C1PeriodicTest` and `InteriorTime` from `AnalysisBase.Spec.Sobolev.Cylinder`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$. |
| `{T : ℝ}` | `source` | Time horizon $T$. |
| `(hT : 0 < T)` | `source` | Positivity of the time horizon $T > 0$. |
| `{u : ℝ × UnitAddTorus (Fin d) → ℝ}` | `source` | Scalar function $u$ on the cylinder. |
| `{μ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}` | `source` | Finite signed time-derivative measure $\mu$. |
| `(hu : Integrable u (cylinderMeasure d T))` | `source` | Integrability of $u$ on $(0, T) \times \mathbb{T}^d$. |
| `(hμ : μ.variation (Ioo 0 T ×ˢ univ)ᶜ = 0)` | `ruled` | Zero-extension convention outside $(0, T) \times \mathbb{T}^d$ (`docs/SPEC_CHANGES.md`, 3 November 2026, decisions D1–D4). |
| `(htime : ∀ φ : C1PeriodicTest d, φ.InteriorTime T → μ.Integrable φ.toCylinder ∧ Integrable (fun z => u z * φ.timeDeriv z) (cylinderMeasure d T) ∧ (∫ᵛ z, φ.toCylinder z ∂•μ) = -(∫ z, u z * φ.timeDeriv z ∂cylinderMeasure d T))` | `source` | Weak time-derivative equation against interior-time periodic $C^1$ tests with explicit integrability guards. |
| `C1PeriodicTest.toFun : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` | `typing` | Underlying Euclidean test function on $\mathbb{R} \times \mathbb{R}^d$. |
| `C1PeriodicTest.contDiff : ContDiff ℝ 1 toFun` | `source` | $C^1$ regularity of test functions. |
| `C1PeriodicTest.periodic : ∀ t, IsPeriodic (fun x => toFun (t, x))` | `source` | Spatial $\mathbb{Z}^d$-periodicity of test functions. |
| `C1PeriodicTest.InteriorTime T` — `φ.VanishesAt 0 ∧ φ.VanishesAt T` | `source` | Vanishing on the initial and terminal time faces $t = 0$ and $t = T$. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Witness dependencies**:
  - The existential witnesses `v : ℝ × UnitAddTorus (Fin d) → ℝ` and `ν : UnitAddTorus (Fin d) → SignedMeasure ℝ` depend on `d`, `T`, `u`, and `μ`, matching the source.
- **Definitions in closure**:
  - `AnalysisBase.Domains.torusMeasure`, `IsPeriodic` (in `lean/AnalysisBase/Spec/Domains/Torus.lean`, decisions D1–D4 in `docs/SPEC_CHANGES.md`).
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`, `C1PeriodicTest`, `C1PeriodicTest.InteriorTime`, `C1PeriodicTest.VanishesAt`, `C1PeriodicTest.toCylinder`, `C1PeriodicTest.timeDeriv` (in `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`, decisions D1–D4 in `docs/SPEC_CHANGES.md`).
  - Mathlib definitions: `UnitAddTorus`, `MeasureTheory.SignedMeasure`, `MeasureTheory.Integrable`, `MeasureTheory.VectorMeasure.variation`, `MeasureTheory.VectorMeasure.Integrable`, `MeasureTheory.VectorMeasure.integral`, `Set.Ioo`, `Set.Ici`, `Set.univ`, `Set.prod`, `Measurable`, `MeasurableSet`, `Filter.EventuallyEq`, `BoundedVariationOn`, `BoundedVariationOn.vectorMeasure`, `ContinuousWithinAt`, `ContinuousAt`, `ContDiff`, `HasCompactSupport`, `tsupport`, `deriv`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
