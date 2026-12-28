# Fidelity comparison: `Torus-Measure`

Verdict: PASS

## Step 2: Source premises and quantifiers (reconstructed before reading note or Lean)

In standard periodic analysis on the flat torus $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ (and the periodic adaptation of Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Section 9.1, recorded in `docs/SPEC_CHANGES.md` under decisions D1–D4):
- **Setting:** $d \in \mathbb{N}$ is the spatial dimension, $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ is the $d$-dimensional unit torus, and $\mathbb{R}^d$ is $d$-dimensional Euclidean space.
- **Definition:**
  1. The normalized Haar probability measure on $\mathbb{T}^d$ is the $d$-fold product of the normalized Haar measure on $\mathbb{R}/\mathbb{Z}$.
  2. The fundamental coordinate cell is $(0, 1]^d \subset \mathbb{R}^d$, which is in measurable bijection with $\mathbb{T}^d$ via the quotient projection $q : \mathbb{R}^d \to \mathbb{T}^d$, $q(x)_i = x_i \bmod 1$, and pushes Lebesgue measure restricted to $(0, 1]^d$ forward to the normalized Haar measure on $\mathbb{T}^d$.

## Comparison: Source vs. Note vs. Lean

- **Source vs. Note:** The note defines `torusMeasure`, `Cell`, `cellEquiv`, `euclideanCell`, and `torusQuotient`, matching the hybrid torus model adopted in decision D1 (`docs/SPEC_CHANGES.md`, 3 November 2026).
- **Note vs. Lean (`AnalysisBase.Domains.torusMeasure` et al. in `AnalysisBase.Spec.Domains.Torus`):**
  ```lean
  noncomputable abbrev torusMeasure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
    Measure.pi (fun _ => AddCircle.haarAddCircle)

  abbrev Cell (d : ℕ) := {x : Fin d → ℝ // ∀ i, x i ∈ Ioc (0 : ℝ) (0 + 1)}

  abbrev cellEquiv (d : ℕ) : UnitAddTorus (Fin d) ≃ᵐ Cell d :=
    UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)

  def euclideanCell (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1}

  def torusQuotient (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
    fun i => (x i : UnitAddCircle)
  ```

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `(d : ℕ)` | `source` | Spatial dimension $d \in \mathbb{N}$ |
| `(x : EuclideanSpace ℝ (Fin d))` | `source` | Point in $\mathbb{R}^d$ mapped by `torusQuotient` to $\mathbb{T}^d$ |

## Five Separate Definition Verdicts

1. **Verdict on body: PASS.** `torusMeasure d` is the product measure `Measure.pi (fun _ => AddCircle.haarAddCircle)` on `UnitAddTorus (Fin d)`; `Cell d` and `euclideanCell d` represent $(0, 1]^d$ in coordinate and Euclidean spaces; `cellEquiv d` is Mathlib's measurable equivalence `UnitAddTorus.measurableEquivPiIoc 0`; and `torusQuotient d` is the coordinatewise quotient map into `UnitAddCircle`.
2. **Verdict on carrier or type: PASS.** `UnitAddTorus (Fin d)` is Mathlib's unit additive torus `Fin d → UnitAddCircle`, and `EuclideanSpace ℝ (Fin d)` is $d$-dimensional Euclidean space (`docs/SPEC_CHANGES.md`, decision D1).
3. **Verdict on representative independence: PASS.** `torusMeasure d` and `torusQuotient d` are intrinsic to the quotient group `UnitAddTorus (Fin d)`. Changing the fundamental cell convention (e.g. $[0, 1)^d$ vs. $(0, 1]^d$) leaves the restricted Lebesgue measure and all $L^p$ classes unchanged (`cellIco_eq_Ioc`, `torusQuotient_measurePreserving`).
4. **Verdict on whether it characterizes what the source means: PASS.** Product Haar probability measure on $(\mathbb{R}/\mathbb{Z})^d$ and the quotient projection $\mathbb{R}^d \to (\mathbb{R}/\mathbb{Z})^d$ are the standard mathematical objects.
5. **Verdict on arbitrary choice (`Classical.choose` or junk value): PASS.** None of the definitions depend on junk values; `cellEquiv` uses the canonical fundamental domain $(0, 1]^d$ matching Mathlib's `UnitAddTorus.measurableEquivPiIoc`.

## Mechanical Checks (`mfg.py coherence`)

No mechanical warnings from `mfg.py coherence` apply to this note.
