# Report: TAUCETI-STRONG-MAXIMUM-INTERFACE

## Summary of results and verdicts

| Evans §6.4.2 result | Interface declaration (`PDEBase.Elliptic.*`) | Upstream | Verdict |
|---|---|---|---|
| Lemma (p. 347), Hopf's lemma ($c \ge 0$, drift $b$) | `hopf_lemma_laplacian_drift_mass` | `TauCeti.fderiv_pos_of_mul_le_laplacian_add_fderiv_of_lt_ball_of_le_sphere` | **narrower** (Laplacian $-\Delta$ instead of general $a^{ij}$; stated on a ball rather than interior-ball condition on a $C^2$ domain) |
| Lemma (p. 347), Hopf's lemma ($b = 0, c = 0$) | `hopf_lemma_laplacian` | `TauCeti.fderiv_pos_of_laplacian_nonneg_of_lt_ball_of_le_sphere` | **narrower** (Laplacian with $b = 0, c = 0$ on a ball) |
| Theorem 3 (p. 349), strong maximum principle ($c = 0$) | `strong_maximum_principle_subharmonic` | `TauCeti.eqOn_const_of_laplacian_nonneg_of_isMaxOn` | **narrower** (Laplacian with $b = 0, c = 0$ instead of general $a^{ij}$ and drift $b$) |
| Theorem 4 (p. 350), strong maximum principle ($c \ge 0$) | `strong_maximum_principle_laplacian_drift_mass` | `TauCeti.eqOn_const_of_mul_le_laplacian_add_fderiv_of_isMaxOn` | **narrower** (Laplacian $-\Delta$ instead of general uniformly elliptic $a^{ij}$) |
| Theorem 4 (p. 350), strong minimum principle ($c \ge 0$) | `strong_minimum_principle_laplacian_drift_mass` | `TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn` | **narrower** (Laplacian $-\Delta$ instead of general uniformly elliptic $a^{ij}$) |
| Theorem 3 (p. 349), weak divergence-form counterpart | `strong_maximum_principle_weak_subsolution` | `TauCeti.PDE.UniformlyEllipticOn.ae_value_eq_of_frequently_sub_lt` | **narrower** in lower-order terms ($b = 0, c = 0$); **more general** in regularity and principal part (measurable uniformly elliptic $a^{ij}$, weak $H^1$ subsolutions) |
| Theorem 3 (p. 349), weak divergence-form supersolution counterpart | `strong_minimum_principle_weak_supersolution` | `TauCeti.PDE.UniformlyEllipticOn.ae_value_eq_of_frequently_lt_add` | **narrower** in lower-order terms ($b = 0, c = 0$); **more general** in regularity and principal part (measurable uniformly elliptic $a^{ij}$, weak $H^1$ supersolutions) |

## TauCeti modules imported

- `TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma`
- `TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple`
- `TauCeti.Analysis.PDE.MaximumPrinciple.Strong`

## New definitions

- **None.** No new definitions or `abbrev`s were introduced in `StrongMaximum.lean` (avoiding duplicate `abbrev`s with `DirichletProblem.lean`).

## What is narrower or missing vs. Evans §6.4.2

- **Classical nondivergence-form general principal part $a^{ij}$:** TauCeti's classical Hopf lemma and classical strong maximum/minimum principles (`HopfLemma.lean`, `StrongMaximumPrinciple.lean`) are proved only for the Laplacian principal part $-\Delta$ (with bounded/locally bounded drift $b$ and $c \ge 0$), not for a general uniformly elliptic matrix $a^{ij}(x)$.
- **Classical $c = 0$ with nonzero drift $b$:** For `c = 0` and nonzero drift `b`, TauCeti's `eqOn_const_of_mul_le_laplacian_add_fderiv_of_isMaxOn` requires `0 ≤ u a` (unlike `c = 0` where subtracting `u a` removes the sign condition); TauCeti's `b = 0, c = 0` corollary removes the sign condition only for `b = 0`.
- **Weak divergence-form strong maximum principle:** Covers general measurable uniformly elliptic $a^{ij}$ in divergence form, but only for $b = 0, c = 0$.

## Checks run

- `lake build PDEBase.Interface.StrongMaximum check_axioms`: passed.
- `lake exe check_axioms PDEBase.Interface.StrongMaximum`: `check_axioms: OK (7 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK`, `check_axioms: OK`, `coherence: 456 notes, 0 problems`).

## Uncertainties

- None.
