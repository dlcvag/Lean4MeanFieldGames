Verdict: PASS

# Audit Comparison: Cylinder-Test-Spatial-Gradient

- **Note:** `vault/MFG/Potential/Cylinder-Test-Spatial-Gradient.md`
- **Lean declaration:** `MFG.Potential.c1SpaceGrad` (in `lean/MFG/Spec/Potential/Basic.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `c98e4b06678bd87082b389b8ce2c07be22adc39336fbe21973d3863882a70d6f`
- **Source:** Gomes, Pimentel, and Voskanyan (2016), *Regularity Theory for Mean-Field Game Systems* (`GPV`), §1.2.4.

## Source Reconstruction

In Gomes, Pimentel, and Voskanyan (2016), §1.2.4, for a $C^1$ spatially periodic function $\varphi : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$, its spatial gradient $D_x \varphi(t, x) \in \mathbb{R}^d$ is the vector $(\partial_{x_1}\varphi(t,x), \ldots, \partial_{x_d}\varphi(t,x))$ of classical spatial partial derivatives, endowed with the Euclidean inner product and norm of $\mathbb{R}^d$.

## Definition Verdicts

1. **Body:** `WithLp.toLp 2 (fun i => φ.spaceDeriv i z)` — exact vector of the $d$ classical spatial partial derivatives of `φ` at `z`. **PASS.**
2. **Carrier / type:** `EuclideanSpace ℝ (Fin d)` — exact Euclidean space $\mathbb{R}^d$ with its standard inner product and norm, matching the source. **PASS.**
3. **Well-definedness independent of representatives:** `φ : C1PeriodicTest d` bundles $\mathbb{Z}^d$-periodicity in the spatial variable and global $C^1$ regularity, so each spatial partial derivative is also $\mathbb{Z}^d$-periodic; thus `φ.spaceDeriv i z` (evaluated via `torusSection d z.2`) does not depend on which representative of `z.2` in $\mathbb{R}^d$ is chosen. **PASS.**
4. **Characterization vs. mere consistency:** Exactly defines and characterizes the spatial gradient $\nabla_x \varphi(t, x) \in \mathbb{R}^d$ used in GPV §1.2.4. **PASS.**
5. **Arbitrary choice / junk values:** None. Bundled `ContDiff ℝ 1` regularity ensures `φ.spaceDeriv i` is the genuine classical partial derivative everywhere (no junk 0 from non-differentiability), and periodicity eliminates any dependence on the section representative. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity accurately describe the definition, its `EuclideanSpace ℝ (Fin d)` codomain, and the move to `MFG.Spec.Potential.Basic`.
- **Coherence:** No coherence warnings for `Cylinder-Test-Spatial-Gradient`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Spatial torus dimension for the periodic cylinder setting (plan.md section 14). |
| `(φ : C1PeriodicTest d)` | source | The $C^1$ spatially periodic cylinder test function whose spatial gradient is taken (GPV §1.2.4). |
| `(z : ℝ × UnitAddTorus (Fin d))` | source | Point $(t, x) \in \mathbb{R} \times \mathbb{T}^d$ at which the spatial gradient is evaluated (GPV §1.2.4). |
