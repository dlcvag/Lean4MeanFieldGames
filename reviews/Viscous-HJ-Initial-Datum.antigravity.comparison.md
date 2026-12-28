# Fidelity audit: Viscous-HJ-Initial-Datum

Rechecked on 12 December 2026; the statement is unchanged. (Updated fingerprint `b784be0dca0a407530cb0ca710389445c448a9f8484eb81d3f47175dc98b4df6`; `git diff 1ba7748a HEAD` confirms that only the auto-generated constructor `"PDEBase.Parabolic.InitialDatum.mk"` was added to the `lean:` list of `vault/PDEBase/Parabolic/Viscous-HJ-Initial-Datum.md`, leaving the mathematical statement and Lean definitions unchanged.)

- **Note:** `Viscous-HJ-Initial-Datum` (`vault/PDEBase/Parabolic/Viscous-HJ-Initial-Datum.md`)
- **Lean declaration:** `PDEBase.Parabolic.InitialDatum` (`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:71-75`)
- **Challenge:** none (definition note)
- **Source:** H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `\eqref{Lec7-u-0}` (`chapter1-HJ.tex`, lines 1283–1285); moved unchanged to `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean` on 11 December 2026 (`docs/SPEC_CHANGES.md`).
- **Auditor:** `antigravity` (`antigravity-audit-1`)
- **Fingerprint:** `00aa9050b10f1a9d6847023d950ab5e883344947b32040efc83193e1f6eab51c`

## Reconstructed premises from source

In Section 1.6 of Tran (2021) (`\eqref{Lec7-u-0}`, `chapter1-HJ.tex`, lines 1283–1285), the initial datum `u_0 : \mathbb{R}^n \to \mathbb{R}` for the viscous Hamilton–Jacobi Cauchy problem satisfies
`u_0 \in C^2(\mathbb{R}^n)` and `\lVert u_0 \rVert_{C^2(\mathbb{R}^n)} < \infty`,
meaning `u_0` is twice continuously differentiable on `\mathbb{R}^n` with `u_0`, `Du_0`, and `D^2 u_0` uniformly bounded on `\mathbb{R}^n`.

## Binder and hypothesis audit

Covers every parameter and field of `InitialDatum`.

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | typing | Ambient spatial dimension for `Eucl n = EuclideanSpace ℝ (Fin n)`. |
| `(u₀ : Eucl n → ℝ)` | source | Initial datum `u_0 : \mathbb{R}^n \to \mathbb{R}` (`\eqref{Lec7-u-0}`). |
| `(A0 A1 A2 : ℝ)` | source | Explicit uniform upper bounds on `u_0`, `Du_0`, and `D^2 u_0` expressing `\lVert u_0 \rVert_{C^2(\mathbb{R}^n)} < \infty`. |
| `contDiff : ContDiff ℝ 2 u₀` (`InitialDatum` field) | source | `u_0 \in C^2(\mathbb{R}^n)` (`\eqref{Lec7-u-0}`). |
| `bound0 : ∀ y, ‖u₀ y‖ ≤ A0` (`InitialDatum` field) | source | Uniform bound on `\lvert u_0(y) \rvert` over `\mathbb{R}^n`. |
| `bound1 : ∀ y, ‖fderiv ℝ u₀ y‖ ≤ A1` (`InitialDatum` field) | source | Uniform bound on the operator norm of `Du_0(y)` over `\mathbb{R}^n`. |
| `bound2 : ∀ y, ‖fderiv ℝ (fderiv ℝ u₀) y‖ ≤ A2` (`InitialDatum` field) | source | Uniform bound on the operator norm of `D^2 u_0(y)` over `\mathbb{R}^n`. |

## Definition audit (five required verdicts)

1. **Body:**
   - Bundles `ContDiff ℝ 2 u₀` together with uniform bounds `‖u₀ y‖ ≤ A0`, `‖fderiv ℝ u₀ y‖ ≤ A1`, and `‖fderiv ℝ (fderiv ℝ u₀) y‖ ≤ A2` for all `y : Eucl n`.
   - Because `Eucl n` is nonempty for every `n : ℕ` (containing `0`), evaluating at `y = 0` forces `0 ≤ A0`, `0 ≤ A1`, `0 ≤ A2` automatically.
   - `fderiv ℝ (fderiv ℝ u₀) y` has the operator norm on `Eucl n →L[ℝ] (Eucl n →L[ℝ] ℝ)`, which is isometrically isomorphic to the bilinear second derivative `iteratedFDeriv ℝ 2 u₀ y` and equivalent to all finite-dimensional Hessian norms.
   - **Verdict on body:** Sound.

2. **Carrier / type:**
   - `InitialDatum : {n : ℕ} → (Eucl n → ℝ) → ℝ → ℝ → ℝ → Prop`.
   - Exposing the three real bounds `(A0, A1, A2)` lets quantitative theorems depend on them cleanly while existential quantification over `(A0, A1, A2)` recovers `\lVert u_0 \rVert_{C^2(\mathbb{R}^n)} < \infty`.
   - **Verdict on carrier / type:** Sound.

3. **Representative independence:**
   - No quotient or representative choice is involved; the predicate depends only on the extensional values of `u₀`. Equivalence of finite-dimensional matrix/operator norms ensures existence of finite `(A0, A1, A2)` is independent of norm convention.
   - **Verdict on representative independence:** Sound.

4. **Characterization of the source:**
   - Characterizes Tran's `\eqref{Lec7-u-0}` (`u_0 \in C^2(\mathbb{R}^n)` and `\lVert u_0 \rVert_{C^2(\mathbb{R}^n)} < \infty`) faithfully and matches `vault/PDEBase/Parabolic/Viscous-HJ-Initial-Datum.md` (`## Statement`) verbatim.
   - **Verdict on characterization:** Sound.

5. **Arbitrary choices and junk values:**
   - None. Because `contDiff : ContDiff ℝ 2 u₀` is bundled in the structure, both `fderiv ℝ u₀ y` and `fderiv ℝ (fderiv ℝ u₀) y` are genuine Fréchet derivatives at every point `y`, never junk values. No `Classical.choose`, integral, division, or `sSup`/`sInf` occurs.
   - **Verdict on arbitrary choices / junk values:** Sound.

## Mechanical warnings from `mfg.py coherence`

Adding `PDEBase.Parabolic.InitialDatum.mk` to `lean:` cleared the earlier `.mk` constructor notice; `mfg.py coherence` now reports `1160 notes, 0 problems`, and there is no zero-argument `Prop` in its closure.

Verdict: PASS
