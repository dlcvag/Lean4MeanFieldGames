# Fidelity audit: Bernstein-Coercivity

- **Note:** `Bernstein-Coercivity` (`vault/PDEBase/Parabolic/Bernstein-Coercivity.md`)
- **Lean declarations:** `PDEBase.Parabolic.hjPhi`, `PDEBase.Parabolic.IsCoercivePhi` (`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:62-68`)
- **Challenge:** none (definition note)
- **Source:** H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), third line of `\eqref{Lec7-coercivity of H}` (`chapter1-HJ.tex`, line 1291), third line of `\eqref{con:H-static}` (`chapter1-HJ.tex`, line 1427), and line 2081; moved unchanged to `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean` on 11 December 2026 (`docs/SPEC_CHANGES.md`).
- **Auditor:** `antigravity` (`antigravity-audit-1`)
- **Fingerprint:** `627e70197dbd02ec9b7e016907555999ce0c20e82dd15dc201b40fc40325832e`

## Reconstructed premises from source

In Tran (2021) (`\eqref{Lec7-coercivity of H}`, lines 1287–1293, and `\eqref{con:H-static}`, lines 1423–1429), alongside smoothness and boundedness of `H` on `\mathbb{R}^n \times B(0, R)`, Bernstein's gradient-bound method assumes the coercivity condition
`\lim_{\lvert p \rvert \to \infty} \inf_{x \in \mathbb{R}^n} (\frac{1}{2} H(x, p)^2 + D_x H(x, p) \cdot p) = +\infty`.
Writing `\Phi(x, p) = \frac{1}{2} H(x, p)^2 + D_x H(x, p) \cdot p`, this means: for every `N \in \mathbb{R}`, there exists `R \ge 0` such that `\Phi(x, p) \ge N` for all `x \in \mathbb{R}^n` and all `p \in \mathbb{R}^n` with `\lvert p \rvert \ge R`. In Lean4MFG, this third clause of `\eqref{Lec7-coercivity of H}` is factored from `IsBoundedHamiltonian k H` (lines 1–2) so that the regularity order `k` can be changed independently of coercivity.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` (`hjPhi`, `IsCoercivePhi`) | typing | Ambient spatial dimension of `Eucl n = EuclideanSpace ℝ (Fin n)`. |
| `(H : Eucl n → Eucl n → ℝ)` (`hjPhi`, `IsCoercivePhi`) | source | Autonomous Hamiltonian `H(x, p)` in `\eqref{Lec7-coercivity of H}` and `\eqref{con:H-static}`. |
| `(x p : Eucl n)` (`hjPhi`) | source | Position `x` and momentum `p` at which `\Phi(x, p)` is evaluated. |

## Definition audit (five required verdicts)

1. **Body:**
   - `hjPhi H x p := 1 / 2 * H x p ^ 2 + fderiv ℝ (hamF H) (x, p) (p, 0)`. When `hamF H` is differentiable at `(x, p)`, `fderiv ℝ (hamF H) (x, p) (p, 0)` equals the directional derivative `D_x H(x, p) \cdot p`, matching `\Phi(x, p) = \frac{1}{2} H(x, p)^2 + D_x H(x, p) \cdot p` with the exact factor `1/2` and sign.
   - `IsCoercivePhi H := ∀ N : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ x p : Eucl n, R ≤ ‖p‖ → N ≤ hjPhi H x p`. Quantifying `N ≤ hjPhi H x p` directly over `x` and `p` avoids `iInf`/`sInf` on `\mathbb{R}` and therefore eliminates any infimum junk value if `x ↦ hjPhi H x p` is unbounded below.
   - **Verdict on body:** Sound.

2. **Carrier / type:**
   - `hjPhi : {n : ℕ} → (Eucl n → Eucl n → ℝ) → Eucl n → Eucl n → ℝ` and `IsCoercivePhi : {n : ℕ} → (Eucl n → Eucl n → ℝ) → Prop`.
   - Appropriate real-valued expression and `Prop` predicate types.
   - **Verdict on carrier / type:** Sound.

3. **Representative independence:**
   - No quotients or equivalence classes; both `hjPhi` and `IsCoercivePhi` depend only on the extensional values of `H`.
   - **Verdict on representative independence:** Sound.

4. **Characterization of the source:**
   - For differentiable `H` and `n \ge 1`, `IsCoercivePhi H` characterizes the exact third line of `\eqref{Lec7-coercivity of H}` (`chapter1-HJ.tex`, line 1291) and `\eqref{con:H-static}` (line 1427), matching `vault/PDEBase/Parabolic/Bernstein-Coercivity.md` (`## Statement`) accurately.
   - Boundary cases noted: at `n = 0`, `Eucl 0 = \{0\}` has bounded momenta so `IsCoercivePhi H` holds vacuously for every `H` (matching the empty `cobounded` filter; every theorem using `IsCoercivePhi` assumes `0 < n`). As a factored predicate (paired with `IsBoundedHamiltonian`), `IsCoercivePhi H` does not itself bundle differentiability of `hamF H`.
   - Minor non-blocking editorial remark: `## Fidelity` (line 36) cites `chapter1-HJ.tex` line 1290 for the coercivity line of `\eqref{Lec7-coercivity of H}`; in the LaTeX file, line 1290 is `H, D_p H \in \mathrm{BUC}` and line 1291 is the coercivity line.
   - **Verdict on characterization:** Sound (as the factored coercivity clause of `\eqref{Lec7-coercivity of H}`).

5. **Arbitrary choices and junk values:**
   - No `Classical.choose`, integral, division, or `sInf`/`iInf` appears.
   - Because `hjPhi` uses Mathlib's totalized `fderiv`, at points where `hamF H` is not differentiable `fderiv` defaults to `0` and `hjPhi H x p` falls back to `\frac{1}{2} H(x, p)^2` (so a non-differentiable `H` with `\lvert H(x, p) \rvert \to \infty` satisfies `IsCoercivePhi H` via `fderiv = 0`). This follows the standard Mathlib convention for differential expressions factored from regularity predicates, is explicitly disclosed in `## Statement` ("when `\hat H` is differentiable at `(x, p)`") and `## Behaviour`, and never arises in any theorem using `IsCoercivePhi` because every such theorem pairs it as a hypothesis with `IsBoundedHamiltonian 3 H` (`\hat H \in C^3`).
   - **Verdict on arbitrary choices / junk values:** Sound (junk-value behavior outside the differentiable domain is explicitly documented and guarded at every use site).

## Mechanical warnings from `mfg.py coherence`

None (`mfg.py coherence` reports zero warnings for `Bernstein-Coercivity`).

Verdict: PASS
