# Fidelity Audit Comparison: `Cylinder-Measure`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Brezis (2011), §9.1 (printed pp. 263–264) together with project decision D3 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md` and `docs/SPEC_CHANGES.md`).

- **Dimension and time horizon:** Let $d \in \mathbb{N}$ be the spatial dimension and $T \in \mathbb{R}$ be the time horizon.
- **Cylinder measure:** On the ambient space-time carrier $\mathbb{R} \times \mathbb{T}^d$, define the cylinder measure
  $$\mu_{d,T} = (\mathcal{L}^1\restriction_{(0, T)}) \otimes m_{\mathbb{T}^d},$$
  the product of Lebesgue measure on $\mathbb{R}$ restricted to the open interval $(0, T)$ and the normalized Haar probability measure $m_{\mathbb{T}^d}$ on $\mathbb{T}^d$.
- **Finite measure and $L^p$ classes:** Since $\mathcal{L}^1((0, T)) = \max(T, 0) < \infty$ and $m_{\mathbb{T}^d}(\mathbb{T}^d) = 1 < \infty$, $\mu_{d,T}$ is a finite measure, and for $p \in [0, \infty]$ the space `CylinderLp d T p` is the real-valued $L^p(\mu_{d,T})$ space of a.e. equivalence classes.

## 2. Binder and Hypothesis Classification (`AnalysisBase.Sobolev.Cylinder.cylinderMeasure`, `CylinderLp`, `cylinder_isFiniteMeasure`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(d : ℕ)` | `source` | Spatial dimension $d$ of the torus $\mathbb{T}^d$. |
| `(T : ℝ)` | `source` | Time horizon $T$. |
| `(p : ℝ≥0∞)` | `source` | Lebesgue exponent $p \in [0, \infty]$ in `CylinderLp`. |

## 3. Five Definition Verdicts

1. **Verdict on body — PASS:** `cylinderMeasure d T` is `(volume.restrict (Ioo 0 T)).prod (AnalysisBase.Domains.torusMeasure d)`, and `CylinderLp d T p` is `Lp ℝ p (cylinderMeasure d T)`, matching decision D3 (`docs/SPEC_CHANGES.md`).
2. **Verdict on carrier or type — PASS:** `cylinderMeasure d T` has type `Measure (ℝ × UnitAddTorus (Fin d))` and `CylinderLp d T p` is `Lp ℝ p (cylinderMeasure d T)`.
3. **Verdict on representative independence — PASS:** Both `volume.restrict (Ioo 0 T)` and `torusMeasure d` are intrinsic measures on `ℝ` and `UnitAddTorus (Fin d)`, and `CylinderLp` uses Mathlib's quotient `Lp` of $\mu_{d,T}$-a.e. equivalence classes.
4. **Verdict on characterization of source meaning — PASS:** Exactly implements the open-time unnormalized Lebesgue-times-Haar product measure on $(0, T) \times \mathbb{T}^d$ (viewed as a measure on $\mathbb{R} \times \mathbb{T}^d$ supported on $(0, T) \times \mathbb{T}^d$) and its $L^p$ space as specified in decision D3.
5. **Verdict on arbitrary choice / junk values — PASS:** No arbitrary choices, `Classical.choose`, or junk values are used in the definitions.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Cylinder-Measure`.
