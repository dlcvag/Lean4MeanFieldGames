Verdict: PASS

# Audit Comparison: Smooth-Torus-Test-Gradient-And-Laplacian

- **Note:** `vault/MFG/Potential/Smooth-Torus-Test-Gradient-And-Laplacian.md`
- **Lean declarations:** `MFG.Potential.smoothTorusGrad`, `MFG.Potential.smoothTorusLaplacian` (in `lean/MFG/Spec/Potential/Basic.lean`)
- **Challenge:** none (definitions)
- **Fingerprint:** `b8d7cb99321ff28891fb08ed2b1b21f1164dc22639bf96c776b8538ba7244147`
- **Source:** Gomes, Pimentel, and Voskanyan (2016), *Regularity Theory for Mean-Field Game Systems* (`GPV`), §1.2.4 and §4.3.2.

## Source Reconstruction

In Gomes, Pimentel, and Voskanyan (2016), §1.2.4 and §4.3.2, for a smooth $\mathbb{Z}^d$-periodic function $\varphi : \mathbb{T}^d \to \mathbb{R}$, its classical gradient $\nabla \varphi(x) = (\partial_1 \varphi(x), \ldots, \partial_d \varphi(x)) \in \mathbb{R}^d$ and classical Laplacian $\Delta \varphi(x) = \sum_{i=1}^d \partial_i \partial_i \varphi(x) \in \mathbb{R}$ are evaluated pointwise on $\mathbb{T}^d$.

## Definition Verdicts

1. **Body:**
   - `smoothTorusGrad`: `WithLp.toLp 2 (fun i => φ.derivToTorus i x)` — exact gradient vector of first partial derivatives. **PASS.**
   - `smoothTorusLaplacian`: `∑ i : Fin d, partialDeriv i (partialDeriv i φ) (torusSection d x)` — exact sum of pure second partial derivatives. **PASS.**
2. **Carrier / type:** `EuclideanSpace ℝ (Fin d)` for `smoothTorusGrad` and `ℝ` for `smoothTorusLaplacian` — exact Euclidean gradient and real-valued Laplacian types. **PASS.**
3. **Well-definedness independent of representatives:** `φ : SmoothPeriodic d` bundles global smoothness (`ContDiff ℝ ⊤`) and $\mathbb{Z}^d$-periodicity, so all first and second partial derivatives are $\mathbb{Z}^d$-periodic; hence evaluation at `torusSection d x` is independent of which $\mathbb{Z}^d$-equivalent representative of `x` is chosen. **PASS.**
4. **Characterization vs. mere consistency:** Both abbreviations exactly define and characterize $\nabla \varphi(x)$ and $\Delta \varphi(x)$ on $\mathbb{T}^d$ as used in GPV §1.2.4 and §4.3.2. **PASS.**
5. **Arbitrary choice / junk values:** None. Bundled smoothness guarantees all first and second partial derivatives exist classically everywhere (no junk 0 from non-differentiability), and periodicity eliminates dependence on the section representative. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match for both declarations. Statement and Fidelity match `MFG.Spec.Potential.Basic` accurately.
- **Coherence:** No coherence warnings for `Smooth-Torus-Test-Gradient-And-Laplacian`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Spatial torus dimension for the periodic setting (plan.md section 14). |
| `(φ : SmoothPeriodic d)` | source | Smooth $\mathbb{Z}^d$-periodic test function on $\mathbb{T}^d$ (GPV §1.2.4 and §4.3.2). |
| `(x : UnitAddTorus (Fin d))` | source | Point $x \in \mathbb{T}^d$ at which the gradient and Laplacian are evaluated (GPV §1.2.4 and §4.3.2). |
