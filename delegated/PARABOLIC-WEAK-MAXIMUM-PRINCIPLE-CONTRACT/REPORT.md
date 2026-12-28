# Report: PARABOLIC-WEAK-MAXIMUM-PRINCIPLE-CONTRACT

## Notes and challenges written

### Vault notes (`vault/PDEBase/Parabolic/`)
- `Parabolic-Weak-Maximum-Principle.md` (`PDEBase.Parabolic.weak_maximum_principle`)
- `Parabolic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order.md` (`PDEBase.Parabolic.weak_maximum_principle_nonneg_zeroth_order`)
- `Parabolic-Classical-Comparison.md` (`PDEBase.Parabolic.classical_comparison`)

### Challenge files (`Challenges/PDEBase/Parabolic/`)
- `Challenges/PDEBase/Parabolic/WeakMaximumPrinciple.lean` (exact signatures of all three public theorems in `PDEBase.Parabolic`, with `sorry` proofs, importing only `Mathlib`)
- `Challenges/PDEBase/Parabolic/WeakMaximumPrinciple.json` (listing all three targets under `theorem_names` and `PDEBase.Parabolic.WeakMaximumPrinciple` as `solution_module`)

## Results left out / unlisted headline results / blocking definitions

- **Results left out:** None. All three proposed results are proved as public theorems in `lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean` and are included in both the vault notes and the challenge.
- **Unlisted headline results:** None. The module declares no other public theorems or definitions (all helper lemmas are `private`).
- **Definitions blocking a challenge:** None. All three theorem signatures use only Mathlib definitions; no project definitions outside `Spec/` and `Interface/` are referenced.

## Build verification

- Built `Challenges.PDEBase.Parabolic.WeakMaximumPrinciple` via `lake build Challenges.PDEBase.Parabolic.WeakMaximumPrinciple`: succeeded with only the expected `sorry` warnings on the three challenge targets (and the standard Mathlib module-system notice).
- Verified character-for-character equality between all three theorem signatures in `Challenges/PDEBase/Parabolic/WeakMaximumPrinciple.lean` and `lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean`.
- Verified `evansPartialDifferentialEquations2010` exists in `bibliography/mfgv10_nn.bib`.

## Vacuity, fidelity, and uncertainties

- **Vacuity:** None of the three statements are vacuous or weaker than intended:
  - Hypotheses are satisfiable (e.g., $n = 1$, $U = (0, 1)$, $T = 1$, $a^{11} \equiv 1$, $b^1 \equiv 0$, $c \equiv 0$, $\theta = 1$, $u \equiv v \equiv 0$).
  - Spatial derivatives use `fderiv` and iterated `fderiv` on an open set `U` where `ContDiffOn ℝ 2` holds, so they are genuine classical derivatives everywhere on `U ×ˢ Ioc 0 T`.
  - Time derivatives use `derivWithin ... (Ioc 0 T)` where `ContDiffOn ℝ 1 ... (Ioc 0 T)` holds; since `Ioc 0 T` has unique derivatives, this is a genuine time derivative (two-sided on $(0, T)$ and left-hand at $T$) and never defaults to zero at $t = T$.
  - `0 < n` and `U.Nonempty` ensure $\overline{U_T}$ and $\Gamma_T$ are nonempty compact sets so `sSup`/`sInf` are genuine extrema.
  - No integrals or divisions appear in any signature.
- **Fidelity differences from Evans (2010), §7.1.4, Theorems 8–9 (pp. 389–391):**
  - $C^2_1(U_T)$ is spelled out explicitly via slicewise `ContDiffOn ℝ 2` in space, slicewise `ContDiffOn ℝ 1` in time on `(0, T]`, and joint `ContinuousOn` of spatial partials and `derivWithin` on `U ×ˢ Ioc 0 T`.
  - `0 < n` and `U.Nonempty` are explicit hypotheses, and both the existence of an extremizer $q \in \Gamma_T$ and the `sSup`/`sInf` identity/inequality are included in the conclusion.
  - Note: the proof of `weak_maximum_principle` and `weak_maximum_principle_nonneg_zeroth_order` uses only positive semidefiniteness of $a$ (derived from uniform parabolicity) and does not use `hn`, `ha_cont`, `hb_cont`, `hc_cont`, `hux_cont`, `huxx_cont`, or `hut_cont`, which are kept in the signatures to match Evans's hypotheses.
- **Uncertainties:** None.
