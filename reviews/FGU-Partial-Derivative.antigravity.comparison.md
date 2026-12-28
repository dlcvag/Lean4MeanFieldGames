Verdict: PASS

# Audit Comparison: FGU-Partial-Derivative

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Partial-Derivative.md`
- **Lean declarations:** `StationaryMFGChallenge.Periodic.SmoothPeriodic.gradient`, `StationaryMFGChallenge.Gradient` (in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`)
- **Challenge:** none (definitions)
- **Fingerprint:** `2582f509f2525edf1ad4e7719ec0f45e5233269431bcb4b27bafcab9c9c3f2c0`
- **Source:** Ferreira, Gomes, and Ucer (2025), *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`).

## Source Reconstruction

In FGU2025, for a smooth $\mathbb{Z}^d$-periodic test function $\varphi \in C^\infty(\mathbb{T}^d)$, its classical gradient $D\varphi : \mathbb{T}^d \to \mathbb{R}^d$ has $i$-th component $\partial_i \varphi(x) = D\varphi(x)(e_i)$, and gradient fields are vector-valued functions on the torus/coordinate space $\mathbb{R}^d \to \mathbb{R}^d$.

## Definition Verdicts

1. **Body:**
   - `Gradient d := Point d → Point d` — exact vector-field type on the coordinate space `Point d = Fin d → ℝ`. **PASS.**
   - `SmoothPeriodic.gradient φ := fun x i => fderiv ℝ (φ : Field d) x (Pi.basisFun ℝ (Fin d) i)` — exact vector of classical partial derivatives of `φ` at `x`. **PASS.**
2. **Carrier / type:** `Gradient d` (`Point d → Point d`), adopted verbatim from the Palomar challenge (recorded in `docs/SPEC_CHANGES.md`). **PASS.**
3. **Well-definedness independent of representatives:** Operates directly on smooth periodic functions `Point d → ℝ`; no quotient or representative choice is involved. **PASS.**
4. **Characterization vs. mere consistency:** Exactly characterizes the classical gradient $D\varphi$ of a smooth periodic test function on $\mathbb{R}^d$. **PASS.**
5. **Arbitrary choice / junk values:** None. Because `SmoothPeriodic d` bundles `ContDiff ℝ ∞`, `fderiv ℝ` is the genuine classical Fréchet derivative everywhere (no junk 0), and no `Classical.choose` is used. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match for both `SmoothPeriodic.gradient` and `Gradient`. Statement and Fidelity match `Spec/Definitions.lean` verbatim.
- **Coherence:** No coherence warnings for `FGU-Partial-Derivative`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` (or `(d : ℕ)` in `Gradient`) | source | Spatial dimension $d$ in FGU2025. |
| `(φ : SmoothPeriodic d)` | source | Smooth $\mathbb{Z}^d$-periodic test function whose gradient $D\varphi$ is computed (cube model recorded in `docs/SPEC_CHANGES.md` / `FGU-CUBE-MODEL`). |
