# Fidelity comparison: `Smooth-Periodic-Function`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In standard periodic analysis on the flat torus $\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$ (and the periodic adaptation of Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Section 9.1, recorded in `docs/SPEC_CHANGES.md` under decisions D1–D4):
- **Setting:** $d \in \mathbb{N}$ is the spatial dimension, $\mathbb{R}^d$ is $d$-dimensional Euclidean space, and $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ is the $d$-dimensional unit torus.
- **Definition:**
  1. A function $f : \mathbb{R}^d \to E$ is $\mathbb{Z}^d$-periodic if $f(x + k) = f(x)$ for all $k \in \mathbb{Z}^d$ and $x \in \mathbb{R}^d$.
  2. A smooth periodic test function $\varphi \in C^\infty(\mathbb{T}^d)$ is a smooth function $\varphi \in C^\infty(\mathbb{R}^d; \mathbb{R})$ that is $\mathbb{Z}^d$-periodic.
  3. The $i$-th partial derivative $\partial_i \varphi(x) = D\varphi(x)(e_i)$ is also smooth and $\mathbb{Z}^d$-periodic, so both $\varphi$ and $\partial_i \varphi$ descend uniquely to functions on the quotient torus $\mathbb{T}^d$.

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note defines `SmoothPeriodic`, `IsPeriodic`, `partialDeriv`, `torusSection`, `SmoothPeriodic.toTorus`, and `SmoothPeriodic.derivToTorus`, matching the hybrid torus model adopted in decisions D1–D4 (`docs/SPEC_CHANGES.md`, 3 November 2026).
- **Note vs. Lean (`AnalysisBase.Domains.SmoothPeriodic` et al. in `AnalysisBase.Spec.Domains.Torus`):**
  ```lean
  def IsPeriodic {d : ℕ} {E : Type*} (f : EuclideanSpace ℝ (Fin d) → E) : Prop :=
    ∀ (k : Fin d → ℤ) x, f (x + WithLp.toLp 2 (fun i => (k i : ℝ))) = f x

  def partialDeriv {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    fderiv ℝ f x (EuclideanSpace.single i 1)

  def torusSection (d : ℕ) (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 ((cellEquiv d) x).val

  structure SmoothPeriodic (d : ℕ) where
    toFun : EuclideanSpace ℝ (Fin d) → ℝ
    smooth : ContDiff ℝ ∞ toFun
    periodic : IsPeriodic toFun

  def SmoothPeriodic.toTorus {d : ℕ} (φ : SmoothPeriodic d) : UnitAddTorus (Fin d) → ℝ :=
    fun x => φ (torusSection d x)

  def SmoothPeriodic.derivToTorus {d : ℕ} (φ : SmoothPeriodic d) (i : Fin d) :
      UnitAddTorus (Fin d) → ℝ := fun x => partialDeriv i φ (torusSection d x)
  ```

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `(d : ℕ)` / `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ |
| `{E : Type*}` | `typing` | Target type for `IsPeriodic` |
| `(f : EuclideanSpace ℝ (Fin d) → E)` | `source` | Function on $\mathbb{R}^d$ tested for $\mathbb{Z}^d$-periodicity |
| `(i : Fin d)` | `source` | Coordinate index $i \in \{0, \dots, d-1\}$ |
| `(f : EuclideanSpace ℝ (Fin d) → ℝ)` | `source` | Real-valued function on $\mathbb{R}^d$ in `partialDeriv` |
| `(x : EuclideanSpace ℝ (Fin d))` | `source` | Evaluation point in $\mathbb{R}^d$ |
| `(x : UnitAddTorus (Fin d))` | `source` | Point on the unit torus $\mathbb{T}^d$ |
| `SmoothPeriodic.toFun : EuclideanSpace ℝ (Fin d) → ℝ` | `ruled` | Underlying Euclidean function (hybrid torus model per `docs/SPEC_CHANGES.md`, decisions D1–D4) |
| `SmoothPeriodic.smooth : ContDiff ℝ ∞ toFun` | `source` | Global $C^\infty$ regularity |
| `SmoothPeriodic.periodic : IsPeriodic toFun` | `source` | $\mathbb{Z}^d$-periodicity |
| `(φ : SmoothPeriodic d)` | `source` | Bundled smooth periodic test function |

## Five Separate Definition Verdicts

1. **Verdict on body: PASS.** `IsPeriodic` expresses invariance under all integer-lattice translations `k : Fin d → ℤ`; `SmoothPeriodic` bundles `toFun`, `ContDiff ℝ ∞ toFun`, and `IsPeriodic toFun`; `partialDeriv` evaluates `fderiv ℝ f x` on the $i$-th standard basis vector `EuclideanSpace.single i 1`; `torusSection` lifts `UnitAddTorus (Fin d)` to $(0, 1]^d \subset \mathbb{R}^d$; `toTorus` and `derivToTorus` evaluate `φ` and `partialDeriv i φ` via `torusSection`.
2. **Verdict on carrier or type: PASS.** `EuclideanSpace ℝ (Fin d)` carries the standard Euclidean norm and smooth structure, and `UnitAddTorus (Fin d)` carries the product torus topology and Haar measure (`docs/SPEC_CHANGES.md`, decisions D1–D4).
3. **Verdict on representative independence: PASS.** Because `φ` and `partialDeriv i φ` are $\mathbb{Z}^d$-periodic, their values at `torusSection d x` depend only on the coset $x \in \mathbb{T}^d$ and not on the choice of fundamental cell $(0, 1]^d$ (verified by `SmoothPeriodic.toTorus_lift` and `SmoothPeriodic.derivToTorus_lift`).
4. **Verdict on whether it characterizes what the source means: PASS.** Every smooth function on $\mathbb{T}^d = \mathbb{R}^d/\mathbb{Z}^d$ lifts uniquely to a smooth $\mathbb{Z}^d$-periodic function on $\mathbb{R}^d$, and vice versa.
5. **Verdict on arbitrary choice (`Classical.choose` or junk value): PASS.** For `φ : SmoothPeriodic d`, `φ.smooth : ContDiff ℝ ∞ φ.toFun` guarantees differentiability everywhere on $\mathbb{R}^d$, so `partialDeriv i φ` never hits `fderiv`'s `0` junk value. As documented in the note, standalone `partialDeriv` is a total wrapper around `fderiv` and requires a differentiability hypothesis when applied to unbundled functions.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
