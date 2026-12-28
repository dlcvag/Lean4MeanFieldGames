# Fidelity comparison: `Torus-Weak-Derivative`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In standard periodic Sobolev theory on $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ (the periodic adaptation of Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Section 9.1, recorded in `docs/SPEC_CHANGES.md` under decisions D1–D2):
- **Setting:** $d \in \mathbb{N}$ is the spatial dimension, $\mathbb{T}^d$ is the $d$-dimensional unit torus with normalized Haar probability measure $\mu$, and $i \in \{1, \dots, d\}$ is a coordinate index.
- **Definition:** For functions $f, g : \mathbb{T}^d \to \mathbb{R}$, $g$ is the $i$-th weak partial derivative of $f$ on $\mathbb{T}^d$ if $f, g \in L^1(\mathbb{T}^d)$ and for every smooth periodic test function $\varphi \in C^\infty(\mathbb{T}^d)$,
  $$\int_{(0, 1]^d} g(q(x)) \, \varphi(x) \, dx = -\int_{(0, 1]^d} f(q(x)) \, \partial_i \varphi(x) \, dx,$$
  where $q : \mathbb{R}^d \to \mathbb{T}^d$ is the quotient map.

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note states: "Let $i\in\{1,\ldots,d\}$ and let $f,g:\mathbb T^d\to\mathbb R$. The relation that $g$ is the $i$th weak derivative of $f$ requires $f,g\in L^1(\mathbb T^d)$ and, for every smooth periodic Euclidean test $\varphi$, $\int_{(0,1]^d} g(q(x))\varphi(x)\,dx = -\int_{(0,1]^d} f(q(x))\partial_i\varphi(x)\,dx$, where $q$ is the coordinatewise quotient map." This matches the hybrid torus weak-derivative definition adopted in decisions D1–D2 (`docs/SPEC_CHANGES.md`, 3 November 2026).
- **Note vs. Lean (`AnalysisBase.Domains.HasWeakDeriv` in `AnalysisBase.Spec.Domains.Torus`):**
  ```lean
  def HasWeakDeriv {d : ℕ} (i : Fin d) (f g : UnitAddTorus (Fin d) → ℝ) : Prop :=
    Integrable f (torusMeasure d) ∧ Integrable g (torusMeasure d) ∧
      ∀ φ : SmoothPeriodic d,
        (∫ x in euclideanCell d, g (torusQuotient d x) * φ x) =
          -(∫ x in euclideanCell d, f (torusQuotient d x) * partialDeriv i φ x)
  ```

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ |
| `(i : Fin d)` | `source` | Coordinate index $i \in \{0, \dots, d-1\}$ |
| `(f g : UnitAddTorus (Fin d) → ℝ)` | `source` | Candidate function $f$ and weak partial derivative $g$ on $\mathbb{T}^d$ |
| `SmoothPeriodic.toFun : EuclideanSpace ℝ (Fin d) → ℝ` | `ruled` | Underlying Euclidean test function (`docs/SPEC_CHANGES.md`, decisions D1–D2) |
| `SmoothPeriodic.smooth : ContDiff ℝ ∞ toFun` | `source` | Smoothness of the test function |
| `SmoothPeriodic.periodic : IsPeriodic toFun` | `source` | $\mathbb{Z}^d$-periodicity of the test function |

## Five Separate Definition Verdicts

1. **Verdict on body: PASS.** `HasWeakDeriv` conjoins `Integrable f (torusMeasure d)`, `Integrable g (torusMeasure d)`, and the integration-by-parts identity over `euclideanCell d` against every `φ : SmoothPeriodic d`.
2. **Verdict on carrier or type: PASS.** `HasWeakDeriv` is a `Prop`-valued relation on functions `UnitAddTorus (Fin d) → ℝ` indexed by `i : Fin d`.
3. **Verdict on representative independence: PASS.** Because `torusQuotient d` is measure-preserving from `volume.restrict (euclideanCell d)` to `torusMeasure d` (`torusQuotient_measurePreserving`), `HasWeakDeriv i f g` is invariant under `torusMeasure d`-almost-everywhere modifications of `f` and `g` (`hasWeakDeriv_congr`).
4. **Verdict on whether it characterizes what the source means: PASS.** It characterizes distributional partial derivatives in $L^1(\mathbb{T}^d)$ via periodic integration by parts (`docs/SPEC_CHANGES.md`, decisions D1–D2).
5. **Verdict on arbitrary choice (`Classical.choose` or junk value): PASS.** Both `f` and `g` are explicitly required to be `Integrable` with respect to `torusMeasure d`, and `φ` and `partialDeriv i φ` are continuous (hence bounded on the precompact cell `euclideanCell d`), so both Bochner integrals are genuinely integrable (`integrable_mul_continuous_cell`) and never evaluate to `0` by non-integrability junk. Similarly, `φ.smooth` prevents `partialDeriv i φ` from hitting `fderiv`'s `0` junk value.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
