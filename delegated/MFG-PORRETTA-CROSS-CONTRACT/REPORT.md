# Report: `MFG-PORRETTA-CROSS-CONTRACT`

## Notes and challenges written

- **Challenge:**
  - `Challenges/MFG/Weak/CrossEstimates.lean` (imports `Mathlib` and `AnalysisBase.Spec.Domains.Torus` only; exact character-for-character signatures for all three public theorems in `MFG.Weak.CrossEstimates`, with `sorry` proofs and no file-level `variable` or `universe` lines).
  - `Challenges/MFG/Weak/CrossEstimates.json` (lists `MFG.Weak.porretta_cross_identity`, `MFG.Weak.porretta_reorganized_cross_identity`, and `MFG.Weak.porretta_polynomial_cross_estimate`, pointing to `MFG.Weak.CrossEstimates` with standard axioms `propext`, `Quot.sound`, `Classical.choice`).
- **Vault notes** (all citing canonical bibliography key `"GPV"`, linking `[[Smooth-Periodic-Function]]` and `[[Torus-Measure]]`, with `authored_by: ["antigravity"]` and no `task` or generated sections):
  - `vault/MFG/Weak/Porretta-Cross-Identity.md` (`MFG.Weak.porretta_cross_identity`)
  - `vault/MFG/Weak/Porretta-Reorganized-Cross-Identity.md` (`MFG.Weak.porretta_reorganized_cross_identity`)
  - `vault/MFG/Weak/Porretta-Polynomial-Cross-Estimate.md` (`MFG.Weak.porretta_polynomial_cross_estimate`)

## Results left out / unmapped headline results / blocking definitions

- **Results left out:** None. All three results in `docs/proposals/MFG-PORRETTA-CROSS.md` are proved in `lean/MFG/Weak/CrossEstimates.lean` and included in both the vault notes and `Challenges/MFG/Weak/CrossEstimates.lean`.
- **Headline results with no note name:** None. `lean/MFG/Weak/CrossEstimates.lean` has exactly three non-private declarations (`porretta_cross_identity`, `porretta_reorganized_cross_identity`, `porretta_polynomial_cross_estimate`).
- **Definitions blocking a challenge:** None. All project definitions used in the signatures (`AnalysisBase.Domains.IsPeriodic`, `AnalysisBase.Domains.partialDeriv`, `AnalysisBase.Domains.euclideanCell`) live in `AnalysisBase.Spec.Domains.Torus`.

## Build and validation

- Built `lake build Challenges.MFG.Weak.CrossEstimates`: succeeded cleanly (only expected `sorry` warnings and the standard Mathlib module-system notice; zero style/linter warnings).
- Verified character-for-character signature equality between `lean/MFG/Weak/CrossEstimates.lean` and `Challenges/MFG/Weak/CrossEstimates.lean` for all three theorems.
- Verified all three notes and the challenge JSON with read-only Python checks (`tools/project.py`: `load_notes`, `load_challenges`, `bibliography_keys`; `tools/book.py`: `check_statement`, `fragment`): all passed with zero errors.

## Vacuity, fidelity, and uncertainties

- **No vacuous or false statements found.** All three theorems are non-vacuous and mathematically faithful to Gomes–Pimentel–Voskanyan (2016) (`GPV`), Chapter 6, §§6.7–6.8:
  - *Satisfiability:* `porretta_cross_identity` and `porretta_reorganized_cross_identity` are satisfied by constant-density solutions $m \equiv c$, $u(t, x) = u_T - F(c)(t - T)$ as well as non-constant periodic solutions. `porretta_polynomial_cross_estimate` is satisfied for all admissible parameters $0 < \kappa_0 \le 1 \le M_1, M_2$ (e.g., $m \equiv 1$, $u_T \equiv 1$, $u(t, x) = 1 + F(1)(T - t)$); for inadmissible parameters ($\kappa_0 > 1$, $M_1 < 1$, or $M_2 < 1$), no data satisfies the inner bounds, which is standard for an *a priori* estimate parameterized by arbitrary real bounds.
  - *Derivatives, integrals, powers, and division:* Global `ContDiff ℝ ∞` on $u, m$ and `ContDiff ℝ 2` on $\phi, \psi$ ensure all `deriv` and `partialDeriv` are genuine classical derivatives (no `fderiv = 0` fallback). Continuity on $[0, T] \times [0, 1]^d$ (with $F(m)$ agreeing on $[0, T]$ with the continuous Hamilton–Jacobi left-hand side) ensures all Bochner integrals are genuine. In `porretta_polynomial_cross_estimate`, the periodic parabolic minimum principle gives $u \ge 1 > 0$ on $[0, T] \times \mathbb{R}^d$, so `Real.rpow` $(u(t, x))^{r - 1}$ never hits zero- or negative-base edge cases. Only division by the constant `2` appears.
  - *Differences from printed source:* (1) Hybrid Euclidean-cell torus model (`IsPeriodic`, `partialDeriv`, `euclideanCell`) and global `ContDiff ℝ ∞` on $\mathbb{R} \times \mathbb{R}^d$. (2) `porretta_reorganized_cross_identity` corrects the omitted `+` sign before the boundary integral $\int_{\mathbb{T}^d} (\psi(m_0) - \psi(m_T))\phi(u_T)\,dx$ on printed p. 70 (confirmed by the proof on p. 70). (3) `porretta_polynomial_cross_estimate` makes explicit the quantifier order `∃ C > 0, ∀ r ≥ 1, ∃ c_r > 0` and the dependence on ambient parameters $(d, T, \kappa_0, M_1, M_2, F)$; its proof only uses the $C^0$ part of the $C^2$ bound on $u_T$, while the statement preserves Corollary 6.16's $C^2$ hypothesis.
- **Uncertainties:** None.
