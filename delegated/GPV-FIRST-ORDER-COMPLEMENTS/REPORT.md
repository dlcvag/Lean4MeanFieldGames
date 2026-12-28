# Report for GPV-FIRST-ORDER-COMPLEMENTS

## Summary

All four requested results from Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (Springer, 2016), Chapter 6, were stated and proved in full without `sorry`, new axioms, or metaprogramming:

1. **Proposition 6.7 (p. 64)** — `MFG.TimeDependentExistence.timeDependent_mfg_grad_log_sqrt_bound` in `lean/MFG/TimeDependentExistence/FirstOrderComplements.lean`.
   - Proves $\int_0^T \int_{\mathbb{T}^d} (|D \ln m|^2 + |D(m^{1/2})|^2)\,dx\,dt \le C$ for smooth periodic solutions $(u, m)$ with $m > 0$ of the quadratic time-dependent second-order MFG system under the coupling growth condition (6.4) and lower bound $z F(z) \ge -c_F$.
2. **Corollary 6.8 (p. 64)** — `MFG.TimeDependentExistence.timeDependent_mfg_grad_m_lq_bound` in `lean/MFG/TimeDependentExistence/FirstOrderComplements.lean`.
   - Proves $\int_0^T \int_{\mathbb{T}^d} |Dm(x, t)|^q\,dx\,dt \le C$ for $q = \frac{2(1+\alpha)}{2+\alpha}$ when $F(m) = m^\alpha$ ($\alpha > 0$), via Proposition 6.6, Proposition 6.7, and pointwise Young's inequality.
3. **Proposition 6.12 (p. 65)** — `MFG.TimeDependentExistence.timeDependent_mfg_div_flux_l1_bound` in `lean/MFG/TimeDependentExistence/SecondOrderComplements.lean`.
   - Proves $\int_0^T \int_{\mathbb{T}^d} |D_{x_i}(m\,D_{x_j} u)|\,dx\,dt \le C$ for all $i, j \in \operatorname{Fin} d$ when $F(m) = m^\alpha$ ($\alpha > 0$), combining Propositions 6.6, 6.7, and 6.10.
4. **Proposition 6.13 (pp. 66–67)** — `MFG.TimeDependentExistence.stationary_evansAronsson_grad_u_linfty_bound` in `lean/MFG/TimeDependentExistence/SecondOrderComplements.lean`.
   - Proves $\|Du\|_{L^\infty(\mathbb{T}^d)} \le C$ for smooth periodic solutions $(u, m, H)$ with $m > 0$ and $\int_{\mathbb{T}^d} m = 1$ of the stationary first-order logarithmic MFG system $\frac{1}{2}|Du|^2 + V = \ln m + H$, $-\operatorname{div}(m\,Du) = 0$.
   - Proved completely self-contained from the stationary equations: Evans identity (6.12), $L^p$ gradient estimate (6.13) for all $p \ge 0$, unified torus Sobolev embedding for all $d \ge 1$, Moser iteration along $q_n = \theta^n$ to obtain $\|m\|_{L^\infty} \le M_\infty$, stationary energy bound $H \le 3\|V\|_\infty + 1$, and pointwise bound on $|Du|$.

Exact proposed note names, readable statements, and Lean signatures are recorded in `docs/proposals/GPV-FIRST-ORDER-COMPLEMENTS.md`.

## Reuse of Existing Library Results

The following results were already present on `main` and reused directly rather than restated or taken as hypotheses:
- `MFG.TimeDependentExistence.timeDependent_first_order_energy_bound` (Proposition 6.6)
- `MFG.TimeDependentExistence.timeDependent_second_order_energy_bound` (Proposition 6.10)
- `PDEBase.FokkerPlanck.fokker_planck_entropy_dissipation` (Proposition 4.4)
- `PDEBase.FokkerPlanck.fokker_planck_grad_log_l2_bound` (Corollary 4.6)
- `PDEBase.FokkerPlanck.fokker_planck_mass_conservation` (Proposition 4.1)
- `AnalysisBase.Sobolev.torus_sobolev_embedding_subcritical`, `torus_sobolev_embedding_ge_dim`, and `torus_sobolev_embedding_dim_one`

## New Definitions

None. No new public definitions or structures were introduced; all helper lemmas are `private`.

## Nothing Left Unproved

All four results in the task are proved.

## Notes / Remarks

- In Proposition 6.7, an explicit lower bound `hF_lower : ∀ z > 0, -cF ≤ z * F z` is included so that the $\int_0^T \int_{\mathbb{T}^d} m |Du|^2$ integral can be extracted from Proposition 6.6 without unstated sign assumptions on $F$ (it holds for $F \ge 0$ with $c_F = 0$ and for $F(z) = \ln z$ with $c_F = 1$).
- `FirstOrderComplements.lean` and `SecondOrderComplements.lean` have minor `linter.style.longLine` warnings on some lines slightly exceeding 100 columns; all logic and types compile cleanly.

## Verification

- `lake build MFG.TimeDependentExistence.FirstOrderComplements MFG.TimeDependentExistence.SecondOrderComplements check_axioms`: **PASSED** (`Build completed successfully (9076 jobs).`)
- `lake exe check_axioms MFG.TimeDependentExistence.FirstOrderComplements MFG.TimeDependentExistence.SecondOrderComplements`: **PASSED** (`check_axioms: OK (765 declarations)`)
- `python3 tools/mfg.py check`: **PASSED** (exit code 0)
  - `check_replay: OK (11288 declarations in 471 modules), in 88 s`
  - `check_axioms: OK (10449 declarations)`
  - `coherence: 462 notes, 0 problems`
  - (Pre-existing unrelated LaTeX error on `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` due to Unicode `∞`.)
