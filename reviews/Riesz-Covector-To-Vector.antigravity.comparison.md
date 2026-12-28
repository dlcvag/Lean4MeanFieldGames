# Fidelity audit: Riesz-Covector-To-Vector

- **Note:** `Riesz-Covector-To-Vector` (`vault/PDEBase/Parabolic/Riesz-Covector-To-Vector.md`)
- **Lean declaration:** `PDEBase.Parabolic.rieszSymm` (`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:53-58`)
- **Challenge:** none (definition note)
- **Source:** Project-internal bridge definition implementing the canonical Euclidean Riesz identification `(\mathbb{R}^n)^* \cong \mathbb{R}^n` (used implicitly throughout Tran 2021 and Evans 2010 when identifying the Fréchet differential `Du` with the gradient vector `\nabla u`), moved unchanged to `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean` on 11 December 2026 (`docs/SPEC_CHANGES.md`).
- **Auditor:** `antigravity` (`antigravity-audit-1`)
- **Fingerprint:** `01f4b96772a4fdce50b238f0ff2654da60eb889c685c4efc93cdcc14567093f4`

## Reconstructed premises from source

Textbooks on Hamilton–Jacobi equations identify the cotangent vector `Df(x) \in (\mathbb{R}^n)^*` with the Euclidean gradient vector `\nabla f(x) \in \mathbb{R}^n` via the Riesz representation isomorphism `v \mapsto \langle v, \cdot \rangle`. In Lean4MFG, `PDEBase.HamiltonJacobi.IsViscositySolution` passes the spatial differential as a continuous linear functional `Eucl n →L[ℝ] ℝ`, whereas `PDEBase.Parabolic` Hamiltonians `H : Eucl n → Eucl n → ℝ` take a vector argument `p : Eucl n`. The inverse Riesz isomorphism `J_n : (\mathbb{R}^n)^* \to \mathbb{R}^n`, mapping `\ell` to the unique `v \in \mathbb{R}^n` with `\langle v, w \rangle = \ell(w)` for all `w \in \mathbb{R}^n`, bridges the two representations as a real-linear isometric continuous linear map (norm `\le 1`, equal to `1` for `n \ge 1` and `0` for `n = 0`).

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(n : ℕ)` | typing | Dimension of the Euclidean space `Eucl n = EuclideanSpace ℝ (Fin n)`. |

## Definition audit (five required verdicts)

1. **Body:**
   - `rieszSymm n` constructs a continuous linear map via `LinearMap.mkContinuous` whose underlying function is `fun ℓ => (InnerProductSpace.toDual ℝ (Eucl n)).symm ℓ`, with linearity proved from `simp` and continuity bound `1` proved from `simp` (since `toDual.symm` is a linear isometry, `\lVert \mathrm{toDual.symm}\; \ell \rVert = \lVert \ell \rVert \le 1 \cdot \lVert \ell \rVert`).
   - For any differentiable `f : Eucl n → ℝ`, `rieszSymm n (fderiv ℝ f x) = gradient f x`, matching the definition of `gradient` in Mathlib. At `n = 0`, it is the unique zero map on the one-point space.
   - **Verdict on body:** Sound.

2. **Carrier / type:**
   - `(Eucl n →L[ℝ] ℝ) →L[ℝ] Eucl n`.
   - Packaging the inverse Riesz isomorphism as a `ContinuousLinearMap` preserves both continuity and smoothness under composition with Hamiltonians.
   - **Verdict on carrier / type:** Sound.

3. **Representative independence:**
   - No quotient or representative choice is involved; for every `\ell \in (\mathbb{R}^n)^*`, the Riesz vector `v` satisfying `\langle v, w \rangle = \ell(w)` for all `w` is unique.
   - **Verdict on representative independence:** Sound.

4. **Characterization of the source:**
   - Accurately characterizes the canonical Euclidean identification between covectors (differentials) and vectors (gradients) used implicitly in Tran (2021) and Evans (2010), and matches `vault/PDEBase/Parabolic/Riesz-Covector-To-Vector.md` (`## Statement` and `## Fidelity`) verbatim.
   - **Verdict on characterization:** Sound.

5. **Arbitrary choices and junk values:**
   - Depends on no arbitrary choice and introduces no junk value (no division, supremum/infimum, or unguarded derivative).
   - **Verdict on arbitrary choices / junk values:** Sound.

## Mechanical warnings from `mfg.py coherence`

None (`mfg.py coherence` reports zero warnings for `Riesz-Covector-To-Vector`).

Verdict: PASS
