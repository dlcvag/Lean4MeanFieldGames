# Report for Task `CONTROL-PLAN`

## 1. Summary of Work Completed

1. **Surveyed all six registered MFG papers (`literature/papers/` and `paper_registry/analysis/`):**
   - **Gomes–Ricciardi (2026)** (`final_version.tex`): Extracted exact line citations for the signed Legendre Lagrangian $L(x, p^*) = H^*(x, -p^*)$ (`legtransH`, lines 456–460), strict convexity and conjugate inversion (`hp:CC`, `lem:strictHstar`, lines 545–599), two-sided power-growth transfer (`rem21`, lines 631–636), momentum identity $m L(x, -H_p(x, \nabla u)) = m(H_p \cdot \nabla u - H)$ (lines 822–826), finite-action $L^\beta$ flux bound (`prop_regM`, lines 913–967), pathwise HJB subsolution action inequality along tent-like trajectories (`lem:holder`, lines 1676–1727), and measure-flow verification / Fenchel–Young defect (`cor:dual`, `teo:ex_mfg`, `reverse`, `lem81`, lines 1799–2273).
   - **Gomes–Üçer (2026)** (`main.tex`): Extracted exact line citations for Hamiltonian power growth and momentum Lagrangian coercivity (`onH.powergrowth`, `res:H.upper.simple`, `dphdotp-minus-h.lower.bound`, lines 610–635), Assumption 3A Lagrangian lower bound $L(t, x, v, m) \ge -H(t, x, 0, m) \ge -c$ (`onH.Lagrangianlowerbound`, lines 845–855), and the optimal control value-function interpretation of upper bounds (via stationary trajectory $\gamma(t) \equiv x$) and lower bounds (via $L \ge -c$) in `prop:uepsi-lower-bound-A` and the Remark at lines 1712–1823.
   - **Ferreira–Gomes–Üçer (2025)** (`FGU-monotone_revised.tex`): Extracted exact line citations for the momentum-coordinate Lagrangian $D_p H(x, p, m)\cdot p - H(x, p, m)$ (`lem:A1+anyother`, `laglowerbound`, lines 532–554; `lem:lower.simple`, lines 605–620) and the infimal-convolution / Legendre-transform regularization (`eq:defHdelta`, `lem:inf-conv-props`, lines 1619–1685).
   - **Gomes–Pimentel–Sánchez-Morgado (2015, 2016)** (`cpde_final.tex`, `super-April2015.tex`): Extracted exact line citations for $L(x, v) = \sup_p \{-p \cdot v - H(x, p)\}$ (`ele`) and $\hat{L}(x, p) = D_p H(x, p)\cdot p - H(x, p) = L(x, -D_p H(x, p))$ (`hatele`, `aele`, `cpde_final.tex` lines 392–413; `super-April2015.tex` lines 313–331), as well as the stochastic optimal control value function (`soc`, `eq:laxw`) and PDE Lax–Hopf verification estimates (`plb`/`lhe2` at `cpde_final.tex` lines 609–685 and `super-April2015.tex` lines 535–555; `lhw` at `cpde_final.tex` lines 2336–2374).
   - **Ferreira–Gomes–Tada (2021)** (`FGT_Jan2020.tex`): Extracted exact line citations for $L(x, v) = \sup_p \{-p\cdot v - H(x, p)\}$ and momentum coercivity (`Hcoer`, lines 291–312, 520).
2. **Extracted and mapped Evans (2010) Sections 3.3 and 10.3 (`evansPartialDifferentialEquations2010`):**
   - Extracted via Apple Vision OCR (`ocr_fast`) all of Section 3.3 (printed pp. 114–134, PDF pp. 130–150) and Section 10.3 (printed pp. 590–602, PDF pp. 601–613) from `literature/books/foundations/Evans2010.pdf`, mapping every numbered theorem, lemma, definition, and equation to the MFG papers' control needs and establishing clean scope boundaries with `CONVEX-PLAN`, `GR-VARIATIONAL-PLAN`, `GR-AFFINE-POWER`, `GU-HAMILTONIAN-BOUNDS`, `HJ-PLAN`, and `POTENTIAL-PLAN`.
3. **Audited existing declarations across Mathlib (`v4.35.0`), `lean/`, pending branches, and read-only siblings (`stationary MFG`, `WeakStrongUniqueness`, `LpSpaces`, `DeGiorgi`):**
   - Documented all confirmed declarations in Section 2 of `docs/CONTROL_PLAN.md`.
4. **Compiled 11 proposed Lean 4 theorem statements with `sorry` against pinned Mathlib (`v4.35.0`) and `AnalysisBase.Spec.Convex.Basic`:**
   - Wrote `~/.gemini/antigravity/brain/d5c45a45-0232-4d34-9e92-a1fb4c24641e/scratch/ControlPlanScratch.lean` outside the repository and compiled it with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false`, exiting with code `0` and only the 11 expected `sorry` warnings.
5. **Wrote `docs/CONTROL_PLAN.md`:**
   - Organized all 23 planned results into 5 deliverable groups (`Groups C1–C5`) of 3 to 6 results each under `PDEBase/Control` in `book/structure.toml`.

---

## 2. Proposed Statements Compiled with `sorry` Against Pinned Mathlib

All 11 declarations below were compiled in `~/.gemini/antigravity/brain/d5c45a45-0232-4d34-9e92-a1fb4c24641e/scratch/ControlPlanScratch.lean` against Mathlib `v4.35.0` (`56a005855ea17e0b0958f73ec801ae140b0a1679`) and `AnalysisBase/Spec/Convex/Basic.lean`:

1. `PDEBase.Control.lagrangian_fenchel_young` (Group C1)
2. `PDEBase.Control.lagrangian_fenchel_young_toReal` (Group C1)
3. `PDEBase.Control.lagrangian_lower_bound_of_at_zero` (Group C1)
4. `PDEBase.Control.lagrangian_zero_velocity_le` (Group C1)
5. `PDEBase.Control.lagrangian_power_bounds` (Group C1, directly linking to `GR-AFFINE-POWER`'s `AnalysisBase.Convex.conjugate_power_bounds`)
6. `PDEBase.Control.momentum_lagrangian_eq_conjugate` (Group C1)
7. `PDEBase.Control.pathwise_hjb_subsolution_action_le` (Group C2)
8. `PDEBase.Control.classical_verification_eq_along_feedback` (Group C2)
9. `PDEBase.Control.hopf_lax_chord_le_action` (Group C3)
10. `PDEBase.Control.hopf_lax_exists_minimizer` (Group C3)
11. `PDEBase.Control.hopf_lax_semigroup_dpp` (Group C3)

---

## 3. Surprises and Questions for the Owner

1. **"Stochastic Optimal Control" in GPS (2015, 2016) Requires Zero Stochastic Calculus:**
   - Although Gomes–Pimentel–Sánchez-Morgado (2015, 2016) motivate Proposition 4.1 (`plb`, "Lax–Hopf estimate") and Proposition 15.1 (`lhw`, Hopf–Cole log-density lower bound) via the stochastic optimal control value function $u^\varepsilon(x, t) = \inf_{\mathbf{v}} \mathbb{E}[\dots]$ driven by $d\mathbf{x} = \mathbf{v}\,ds + \sqrt{2}\,dW_s$, **their proofs in both papers (`cpde_final.tex` lines 655–669 and 2368–2373; `super-April2015.tex` lines 535–555) are purely deterministic PDE duality computations** against a smooth solution $\zeta$ of the forward Fokker–Planck equation $\zeta_s + \operatorname{div}(b\zeta) = \Delta \zeta$. This is a very welcome surprise because Mathlib `v4.35.0` does not yet have Itô's formula or SDE solvers, so `Group C5` can formalize `plb`, optimal feedback equality, and `lhw` with zero stochastic prerequisites.
2. **Sign Convention Bridge Between `AnalysisBase/Convex` and `PDEBase/Control`:**
   - Evans §3.3.2 and `AnalysisBase.Convex.conjugate` use the standard convex-analysis sign $H^*(p^*) = \sup_p \{\langle p^*, p \rangle - H(p)\}$, whereas all six MFG papers define the Lagrangian with a minus sign on the velocity pairing, $L(x, v) = H^*(x, -v) = \sup_p \{-\langle p, v \rangle - H(x, p)\}$. In `ControlPlanScratch.lean` and `docs/CONTROL_PLAN.md`, we represent $L(x, v)$ directly as `conjugate (fun q : E => (H x q : EReal)) (innerSL ℝ (-v))`, which requires **no new definition** and allows immediate reuse of `GR-AFFINE-POWER`'s `conjugate_power_bounds` via `‖-v‖ = ‖v‖`. If the owner prefers a transparent `abbrev` (e.g., `PDEBase.Control.lagrangian H x v`) in `lean/PDEBase/Spec/Control/Basic.lean` for book readability, it can be added without changing any proof structure.
3. **Placement of Gomes–Ricciardi Proposition 2.6 (`prop_regM`):**
   - `paper_registry/analysis/GomesRicciardi2026-graph.md` (line 107) lists `prop_regM` under `PDEBase/Control`, while `docs/GR_VARIATIONAL_PLAN.md` (Group G9) plans it as `finite_action_memLp` under `AnalysisBase/Convex` alongside the perspective function `perspective` (Group G5). We noted this cross-reference in Section 4 of `docs/CONTROL_PLAN.md` so the owner can choose whichever chapter placement is preferred when creating the challenge for G9.
