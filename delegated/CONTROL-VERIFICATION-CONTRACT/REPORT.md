# Report: `CONTROL-VERIFICATION-CONTRACT`

## Written files

### Challenge files
- `Challenges/PDEBase/Control/Verification.lean` — target statements copied character-for-character from `lean/PDEBase/Control/Verification.lean` (importing `Mathlib` only, with `open MeasureTheory`, no file-level `variable`/`universe` lines, and `sorry` proofs) for all three public theorems:
  - `PDEBase.Control.legendre_maximizer_eq_neg_gradient`
  - `PDEBase.Control.verification_subsolution_action_le`
  - `PDEBase.Control.verification_theorem`
- `Challenges/PDEBase/Control/Verification.json` — lists all three theorem names, `challenge_module = "Challenges.PDEBase.Control.Verification"`, `solution_module = "PDEBase.Control.Verification"`, and the three standard permitted axioms.

### Vault notes
- `vault/PDEBase/Control/Legendre-Maximizer-Eq-Neg-Gradient.md` (`PDEBase.Control.legendre_maximizer_eq_neg_gradient`)
- `vault/PDEBase/Control/Verification-Subsolution-Action-Le.md` (`PDEBase.Control.verification_subsolution_action_le`)
- `vault/PDEBase/Control/Verification-Theorem.md` (`PDEBase.Control.verification_theorem`)

All three notes cite canonical bibliography key `GPV` (Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems*, SpringerBriefs in Mathematics, 2016) from `bibliography/mfgv10_nn.bib`, use `authored_by: ["antigravity"]`, omit `task`, and contain no generated sections.

## Unmatched / omitted results and blocking definitions

- **Results left out:** None. All three note names in `packet.toml` match proved public theorems in `lean/PDEBase/Control/Verification.lean` one-to-one.
- **Unmatched headline declarations:** None. The only other declarations in `lean/PDEBase/Control/Verification.lean` are three `private` helpers (`continuousOn_trajectory`, `intervalIntegrable_runningCost`, `integral_chain_rule_along_trajectory`), and there are no new definitions or structures.
- **Blocking definitions outside `Spec/` and `Interface/`:** None. All three signatures use only Mathlib / Lean core symbols.

## Build and validation

- Built `lake build Challenges.PDEBase.Control.Verification`: succeeded (exit code 0, only the three expected `sorry` warnings and the standard Mathlib `module` lint note).
- Ran read-only Python validation with `tools/project.py` (`load_notes`, `load_challenges`, `bibliography_keys`) and `tools/book.py` (`check_statement`, `fragment`):
  - All three notes and the challenge JSON load cleanly.
  - `GPV` is present in `bibliography_keys`.
  - `book.check_statement` returned zero errors for all three notes, and `book.fragment` rendered clean LaTeX for each.
- Verified exact character-for-character signature equality between `lean/PDEBase/Control/Verification.lean` and `Challenges/PDEBase/Control/Verification.lean`.

## Vacuity and fidelity audit

No vacuity bugs or false statements were found.

- **`legendre_maximizer_eq_neg_gradient`:** `DifferentiableAt ℝ H p` guarantees `gradient H p` is the genuine Fréchet gradient rather than a junk zero. Expressing the Legendre relation via pointwise upper bound plus attainment avoids conditional `sSup` issues on `ℝ` and does not require `H` to equal the supremum at `q ≠ p`. Hypotheses are satisfiable (e.g., quadratic $L(v) = \tfrac{1}{2}\|v\|^2$, $H(q) = \tfrac{1}{2}\|q\|^2$, $v^* = -p$). Matches `GPV` Section 1.1.1, eqs. (1.7)–(1.8), p. 10 (with $(x, t)$ parameters suppressed).
- **`verification_subsolution_action_le`:** `t₀ < T` gives `UniqueDiffOn ℝ (Set.Icc t₀ T)`, so together with `ContDiffOn ℝ 1 u (Set.univ ×ˢ Set.Icc t₀ T)`, both `derivWithin (fun r => u (x, r)) (Set.Icc t₀ T) s` and `gradient (fun y => u (y, s)) x` are genuine derivatives everywhere on `ℝ^d × [t₀, T]`. Joint continuity of `L` with continuity of `x` (from `HasDerivWithinAt`) and `v` ensures `s ↦ L (x s) (v s) s` is continuous on `[t, T]` and genuinely `IntervalIntegrable`. At the endpoint `t = T`, `HasDerivWithinAt` on `{T}` is vacuous, which is harmless because the integral is `0` and the conclusion reduces to `u (x₀, T) ≤ uT (x₀)`. Differs from `GPV` Section 1.1.1, proof of Theorem 1.1, eqs. (1.13)–(1.14), p. 11, by isolating the lower bound for classical subsolutions and restricting from $L^\infty$ controls to continuous controls with $C^1$ trajectories.
- **`verification_theorem`:** All derivatives and interval integrals are genuine as above, plus `hH_diff` ensures the momentum gradient of `H` is genuine. Proving `IsLeast` alongside `u (x₀, t) = sInf ...` certifies that the admissible cost set is nonempty (witnessed by `(xStar, vStar)`) and bounded below, so `sInf` cannot return a default zero. Differs from `GPV` Theorem 1.1, p. 11, by restricting admissible controls from $L^\infty$ to continuous controls with $C^1$ trajectories and making `t₀ < T`, joint continuity of `L`, and momentum differentiability of `H` explicit; as in `GPV`, existence of the feedback trajectory `(xStar, vStar)` is assumed.

## Uncertainties

None.
