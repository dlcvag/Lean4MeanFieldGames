# Fidelity Comparison: `Cylinder-Fundamental-Lemma`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: `@Brezis2011`, Corollary 4.24, p. 110 (fundamental lemma of the calculus of variations) and Section 9.1, p. 263, footnote 2, adapted to the cylinder $Q_T = (0, T) \times \mathbb{T}^d$ with $C^1$ spatially periodic test functions vanishing at the time boundaries $t = 0$ and $t = T$ (Decision D2 in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md`).
- **Premises and quantifiers**:
  - For dimension $d \ge 0$, time horizon $T \in \mathbb{R}$, and an integrable function $f \in L^1(Q_T, \mu_{Q_T})$:
  - Suppose that for every $C^1$ spatially $1$-periodic test function $\varphi$ on $\mathbb{R} \times \mathbb{T}^d$ vanishing at $t = 0$ and $t = T$ ($\varphi(0, \cdot) = 0$ and $\varphi(T, \cdot) = 0$),
    $$\int_{Q_T} f(z) \, \varphi(z) \, d\mu_{Q_T}(z) = 0.$$
  - **Conclusion**: $f(z) = 0$ for $\mu_{Q_T}$-almost every $z \in Q_T$.

## 2. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial torus dimension $d$. |
| `{T : ℝ}` | `source` | Time horizon $T$. |
| `{f : ℝ × UnitAddTorus (Fin d) → ℝ}` | `source` | Function on the cylinder $\mathbb{R} \times \mathbb{T}^d$. |
| `(hf : Integrable f (cylinderMeasure d T))` | `source` | Integrability of $f$ on $Q_T$. |
| `(h_int : ∀ φ : C1PeriodicTest d, φ.InteriorTime T → ∫ z, f z * φ.toCylinder z ∂cylinderMeasure d T = 0)` | `ruled` | Orthogonality against all $C^1$ spatially periodic cylinder test functions vanishing at $t = 0$ and $t = T$; ruled in `comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md` (Decision D2). |
| `C1PeriodicTest.toFun : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` | `source` | Underlying function of a test $\varphi$ on $\mathbb{R} \times \mathbb{R}^d$. |
| `C1PeriodicTest.contDiff : ContDiff ℝ 1 toFun` | `source` | $C^1$ regularity in $(t, x)$. |
| `C1PeriodicTest.periodic : ∀ t, IsPeriodic (fun x => toFun (t, x))` | `source` | Spatial $\mathbb{Z}^d$-periodicity at each time $t$. |

## 3. Theorem Dependency & Closure Checks

- **Quantifier order and dependencies**: Universal implication (`f =ᵐ[cylinderMeasure d T] 0`); no existential witness.
- **Definitions in closure**:
  - `AnalysisBase.Sobolev.Cylinder.cylinderMeasure`: product measure `(volume.restrict (Set.Ioo 0 T)).prod (torusMeasure d)`, previously audited and verified (`Cylinder-Measure`).
  - `AnalysisBase.Sobolev.Cylinder.C1PeriodicTest`, `C1PeriodicTest.toCylinder`, `C1PeriodicTest.InteriorTime`: previously audited and verified (`Cylinder-Test-Function`).
- **Vacuity & junk-value check**: Since `hf : Integrable f (cylinderMeasure d T)` is an explicit hypothesis and `φ.toCylinder` is essentially bounded (`φ.toCylinder_memLp_top T`), the product `f z * φ.toCylinder z` is integrable on $Q_T$ for every $\varphi$, so the Bochner integral in `h_int` never defaults to `0` by non-integrability.
- **Challenge match**: `Challenges/AnalysisBase/Sobolev/Cylinder.lean` has the identical signature for `ae_eq_zero_of_integral_c1PeriodicTest_interiorTime`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports no warnings for `Cylinder-Fundamental-Lemma`.
