# Fidelity Audit Comparison: `Spatial-Weak-Derivative-Sections`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Evans & Gariepy (`evansgariepy`), *Measure Theory and Fine Properties of Functions*, §4.9.2, Theorem 2 ("Characterization of Sobolev functions by ACL / sections", 1st ed. pp. 164–165; 2nd ed. Theorem 4.20, pp. 191–192).
- **Source context and premises**:
  - For an integrable function $u$ on a product domain (adapted here to the periodic cylinder $(0, T) \times \mathbb{T}^d$ with product measure $dt|_{(0,T)} \otimes m$) whose weak spatial gradient $g = (\partial_{x_1} u, \dots, \partial_{x_d} u)$ is integrable on $(0, T) \times \mathbb{T}^d$,
- **Source conclusion and quantifiers**:
  - For Lebesgue-almost every $t \in (0, T)$, the spatial section $x \mapsto u(t, x)$ and gradient section $x \mapsto g(t, x)$ are integrable on $\mathbb{T}^d$, and for every coordinate $i = 1, \dots, d$, $x \mapsto g_i(t, x)$ is the weak $i$th partial derivative of $x \mapsto u(t, x)$ on $\mathbb{T}^d$ (with a single exceptional null set in $(0, T)$ common to all coordinates and all smooth periodic test functions).

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges`)

- **Vault Note (`vault/AnalysisBase/BoundedVariation/Spatial-Weak-Derivative-Sections.md`)**:
  States that for $d \in \mathbb{N}$, $T \in \mathbb{R}$, and $u : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$, $g : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}^d$ integrable for the cylinder measure $\mu_{d,T}$ such that $g_i$ is the weak $i$th spatial derivative of $u$ on the cylinder for each $i$, for almost every $t \in (0, T)$ the sections $u(t, \cdot)$ and $g(t, \cdot)$ are integrable on $\mathbb{T}^d$ and $g_i(t, \cdot)$ is the weak $i$th spatial derivative of $u(t, \cdot)$ on $\mathbb{T}^d$.
- **Challenge (`Challenges/AnalysisBase/BoundedVariation/Sectional.lean`)**:
  ```lean
  theorem spatial_weakDeriv_sections {d : ℕ} {T : ℝ}
      {u : ℝ × UnitAddTorus (Fin d) → ℝ}
      {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
      (hu : Integrable u (cylinderMeasure d T))
      (hg : Integrable g (cylinderMeasure d T))
      (hspace : ∀ i : Fin d,
        HasWeakSpaceDeriv (T := T) i u (fun z => g z i)) :
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        Integrable (fun x => u (t, x)) (torusMeasure d) ∧
        Integrable (fun x => g (t, x)) (torusMeasure d) ∧
        ∀ i : Fin d,
          HasWeakDeriv i (fun x => u (t, x)) (fun x => g (t, x) i)
  ```
- **Mathematical Fidelity & Edge Cases**:
  - By Fubini's theorem on `cylinderMeasure d T = (volume.restrict (Ioo 0 T)).prod (torusMeasure d)`, `hu` and `hg` imply that `x ↦ u (t, x)` and `x ↦ g (t, x)` are integrable with respect to `torusMeasure d` for `volume.restrict (Ioo 0 T)`-a.e. $t$.
  - Testing `HasWeakSpaceDeriv` with separated $C^1$ tests $(t, x) \mapsto a(t)\varphi(x)$ shows that for each $\varphi : \text{SmoothPeriodic } d$ and $i : \text{Fin } d$, the torus weak-derivative identity holds for a.e. $t \in (0, T)$; separability of $L^1(\mathbb{T}^d) \times L^1(\mathbb{T}^d)$ (or a countable dense subset of `SmoothPeriodic d` in $C^1$) yields a single exceptional null set for all tests $\varphi$ and coordinates $i$.
  - When $T \le 0$, `Ioo 0 T = ∅` and `volume.restrict (Ioo 0 T) = 0`, so the conclusion holds automatically.
  - Both `HasWeakSpaceDeriv` and `HasWeakDeriv` include explicit integrability of the function and derivative, preventing any junk-integral fallback.
  - Non-vacuity: $u = 0$ and $g = 0$ satisfy all hypotheses for any $d \in \mathbb{N}$ and $T \in \mathbb{R}$.

---

## 3. Binder and Hypothesis Classification

Including all binders and hypotheses of `spatial_weakDeriv_sections` and the fields/conjuncts of `HasWeakSpaceDeriv` and `C1PeriodicTest` from `AnalysisBase.Spec.Sobolev.Cylinder`:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$. |
| `{T : ℝ}` | `source` | Time horizon $T$. |
| `{u : ℝ × UnitAddTorus (Fin d) → ℝ}` | `source` | Scalar function on the cylinder. |
| `{g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}` | `source` | Candidate weak spatial gradient on the cylinder. |
| `(hu : Integrable u (cylinderMeasure d T))` | `source` | Integrability of $u$ on $(0, T) \times \mathbb{T}^d$. |
| `(hg : Integrable g (cylinderMeasure d T))` | `source` | Integrability of $g$ on $(0, T) \times \mathbb{T}^d$. |
| `(hspace : ∀ i : Fin d, HasWeakSpaceDeriv i u (fun z => g z i))` — `Integrable u (cylinderMeasure d T)` | `source` | Integrability of $u$ in `HasWeakSpaceDeriv`. |
| `(hspace : ∀ i : Fin d, HasWeakSpaceDeriv i u (fun z => g z i))` — `Integrable (fun z => g z i) (cylinderMeasure d T)` | `source` | Coordinate integrability of $g_i$ in `HasWeakSpaceDeriv`. |
| `(hspace : ∀ i : Fin d, HasWeakSpaceDeriv i u (fun z => g z i))` — `∀ φ : C1PeriodicTest d, (∫ z, g z i * φ.toCylinder z ∂cylinderMeasure d T) = -(∫ z, u z * φ.spaceDeriv i z ∂cylinderMeasure d T)` | `source` | Cylinder weak spatial derivative identity (`docs/SPEC_CHANGES.md`, decisions D1–D4). |
| `C1PeriodicTest.toFun : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` | `typing` | Underlying Euclidean test function on $\mathbb{R} \times \mathbb{R}^d$. |
| `C1PeriodicTest.contDiff : ContDiff ℝ 1 toFun` | `source` | $C^1$ regularity of test functions. |
| `C1PeriodicTest.periodic : ∀ t, IsPeriodic (fun x => toFun (t, x))` | `source` | Spatial $\mathbb{Z}^d$-periodicity of test functions. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is an almost-everywhere statement on `volume.restrict (Ioo 0 T)` depending on `d`, `T`, `u`, and `g`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `AnalysisBase.Domains.torusMeasure`, `HasWeakDeriv`, `SmoothPeriodic`, `IsPeriodic`, `partialDeriv`, `euclideanCell`, `torusQuotient` (in `lean/AnalysisBase/Spec/Domains/Torus.lean`, decisions D1–D4 in `docs/SPEC_CHANGES.md`).
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`, `C1PeriodicTest`, `HasWeakSpaceDeriv` (in `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`, decisions D1–D4 in `docs/SPEC_CHANGES.md`).
  - Mathlib definitions: `UnitAddTorus`, `EuclideanSpace`, `MeasureTheory.Integrable`, `MeasureTheory.ae`, `MeasureTheory.volume`, `MeasureTheory.Measure.restrict`, `Set.Ioo`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
