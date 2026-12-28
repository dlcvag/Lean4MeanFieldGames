# Report: `TAUCETI-ELLIPTIC-REGULARITY-INTERFACE`

Implemented the thin interface module `lean/PDEBase/Interface/EllipticRegularity.lean` (namespace `PDEBase.Elliptic`), the companion entry in `docs/SPEC_CHANGES.md`, and the statement/signature proposal in `docs/proposals/TAUCETI-ELLIPTIC-REGULARITY-INTERFACE.md` for Evans, *Partial Differential Equations*, 2nd ed., Section 6.3 (`literature/books/foundations/Evans2010.pdf`, printed pp. 327, 332, 334, 340).

## Results Table

| Proposed Note | Evans §6.3 Ref | Interface Declaration | Upstream Declaration | Verdict | Estimate vs. Membership |
|---|---|---|---|---|---|
| `Elliptic-WholeSpace-H2-Lipschitz-Estimate` | §6.3.1, Thm 1, p. 327 | `exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith` | `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith` | **narrower** (whole space $\mathbb{R}^n$, $b = c = 0$, $u \in H^1(\mathbb{R}^n)$; only Lipschitz $a$ needed) | **Quantitative $L^2(\mathbb{R}^n)$ estimate** on $\partial_w \partial_y u$ |
| `Elliptic-WholeSpace-H2-Lipschitz-Regularity` | §6.3.1, Thm 1, p. 327 | `exists_lowerOrder_eq_of_lipschitzWith` | `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_lipschitzWith` | **narrower** (whole space $\mathbb{R}^n$, $b = c = 0$, $u \in H^1(\mathbb{R}^n)$) | Membership $H^2(\mathbb{R}^n)$ (paired with estimate above) |
| `Elliptic-WholeSpace-H2-Const-Estimate` | §6.3.1, Thm 1, p. 327 | `exists_norm_le_hasWeakLineDerivOn_gradient` | `TauCeti.PDE.UniformlyEllipticOn.exists_norm_le_hasWeakLineDerivOn_gradient` | **narrower** (whole space $\mathbb{R}^n$, constant $A$, $b = c = 0$) | **Quantitative $L^2(\mathbb{R}^n)$ estimate** on $\partial_w \partial_y u$ |
| `Elliptic-WholeSpace-H2-Const-Regularity` | §6.3.1, Thm 1, p. 327 | `exists_lowerOrder_eq` | `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq` | **narrower** (whole space $\mathbb{R}^n$, constant $A$, $b = c = 0$) | Membership $H^2(\mathbb{R}^n)$ (paired with estimate above) |
| `Elliptic-Interior-H2-Regularity-Const` | §6.3.1, Thm 1, p. 327 | `exists_lowerOrder_eq_restrictL` | `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL` | **narrower** (constant principal $A$; no $H^2(V)$ norm estimate) | **Membership only** ($H^2_{\mathrm{loc}}(\Omega)$) |
| `Elliptic-Weak-Solution-Line-Derivative-Const` | §6.3.1, Thm 2, p. 332 | `energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn` | `TauCeti.PDE.energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn` | **narrower** (constant $A$, $b = c = 0$, inductive step) | Weak equation identity only |
| `Elliptic-Interior-Higher-Regularity-Const` | §6.3.1, Thm 2, p. 332 | `exists_value_eq_value_restrictL` | `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL` | **narrower** (constant $A$, $b = c = 0$; no $H^{k+2}(V)$ norm estimate) | **Membership only** ($H^{k+2}_{\mathrm{loc}}(\Omega)$) |
| `Elliptic-Interior-Smooth-Regularity-Const` | §6.3.1, Thm 3, p. 334 | `exists_contDiffOn_ae_eq` | `TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq` | **narrower** (constant $A$, $b = c = 0$; local $W^{k,2}$ forcing; Lebesgue measure) | Not applicable (smooth representative) |
| `Elliptic-Interior-Classical-Homogeneous-Const` | §6.3.1, Thm 3, p. 334 | `exists_contDiffOn_ae_eq_and_divMatrixGradient_eq_zero` | `TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq_and_divMatrixGradient_eq_zero` | **narrower** (homogeneous $f = 0$, constant $A$, $b = c = 0$) | Not applicable (classical smooth solution) |
| `Elliptic-Div-Matrix-Gradient-Hessian` | §6.3.1, p. 327 | `divMatrixGradient_eq_sum_fderiv_fderiv_apply` | `TauCeti.PDE.divMatrixGradient_eq_sum_fderiv_fderiv_apply` | **same** (helper coordinate-Hessian formula for `C²` functions) | Identity |
| *(none — absent)* | §6.3.2, Thm 4, p. 334 | — | *(none in TauCeti or Mathlib)* | **absent** | Absent |
| *(none — absent)* | §6.3.2, Thm 5, p. 340 | — | *(none in TauCeti or Mathlib)* | **absent** | Absent |

## Imported Modules

Specific upstream TauCeti modules imported in `lean/PDEBase/Interface/EllipticRegularity.lean` (all prebuilt in `.lake/packages/TauCeti/`):
- `TauCeti.Analysis.PDE.Regularity.Basic`
- `TauCeti.Analysis.PDE.Regularity.Interior`
- `TauCeti.Analysis.PDE.Regularity.HigherOrder`
- `TauCeti.Analysis.PDE.Regularity.Smooth`
- `TauCeti.Analysis.PDE.Regularity.Classical`

Project modules imported to avoid duplicating shared abbreviations:
- `AnalysisBase.Interface.Sobolev.WholeSpace` (reusing `W1p`, `W1p0`, `Wkp`)
- `PDEBase.Interface.DirichletProblem` (reusing `UniformlyEllipticOn`, `energyFormH1`, `IsWeakSolutionDirichlet`)

Mathlib is imported via `import Mathlib` per project conventions; no boundary or elliptic regularity theorem was found in Mathlib (`mfg.py search --in deps elliptic regularity`).

## New Definitions Requiring Owner Approval

Three new `abbrev`s in `namespace PDEBase.Elliptic`:
1. `PDEBase.Elliptic.matrixBilinearForm` ← `TauCeti.PDE.matrixBilinearForm`
2. `PDEBase.Elliptic.HasWeakLineDerivOn` ← `TauCeti.HasWeakLineDerivOn`
3. `PDEBase.Elliptic.divMatrixGradient` ← `TauCeti.PDE.divMatrixGradient`

No other definitions were added; existing shared `abbrev`s from `PDEBase.Interface.DirichletProblem` and `AnalysisBase.Interface.Sobolev.WholeSpace` were reused without re-declaration. No existing `Spec/`, `Interface/`, or challenge declaration was modified, and one dated entry was appended to `docs/SPEC_CHANGES.md`.

## What Is Narrower or Absent

1. **Evans §6.3.2 Theorem 4 (Boundary $H^2$-regularity, p. 334) and Theorem 5 (Higher boundary regularity, p. 340) — ABSENT.** Searches across `TauCeti/Analysis/PDE/` (`Regularity/*`, `DirichletProblem.lean`, `GreenFunction/HalfSpace.lean`), `TauCeti/Analysis/Sobolev/`, and Mathlib found no boundary regularity results for second-order elliptic problems (likewise §6.3.2 Theorem 6, p. 342, is absent).
2. **Interior $H^2(V)$ and $H^{k+2}(V)$ norm estimates on $V \subset\subset \Omega$ — ABSENT.** `exists_lowerOrder_eq_restrictL` (Thm 1) and `exists_value_eq_value_restrictL` (Thm 2) prove local Sobolev membership only, without the bounds by $\|f\|_{L^2(\Omega)} + \|u\|_{L^2(\Omega)}$ or $\|f\|_{H^k(\Omega)} + \|u\|_{L^2(\Omega)}$. The only quantitative second-derivative $L^2$ bounds in TauCeti's elliptic weak-solution files are the whole-space estimates in `Regularity/Basic.lean` (exported here).
3. **Variable principal coefficients on general open domains — ABSENT in Evans's setting.** `Regularity/Interior.lean`, `HigherOrder.lean`, and `Smooth.lean` assume a constant uniformly elliptic matrix `A`. (`Regularity/Basic.lean` handles Lipschitz coefficients on $\mathbb{R}^n$; `Regularity/Hessian/Localization.lean` proves a Gilbarg–Trudinger Theorem 9.11 $L^p$ cutoff estimate assuming $n \ge 3$ and $u \in W^{2,p}(\Omega)$ a priori rather than Evans's $H^1 \to H^2$ Theorem 1.)
4. **Lower-order terms $b, c$ in higher interior regularity and smoothness — ZERO ONLY.** `exists_value_eq_value_restrictL` (Thm 2) and `exists_contDiffOn_ae_eq` (Thm 3) require $b = 0$ and $c = 0$, whereas Evans allows $b^i, c \in C^{m+1}(\Omega)$ and $b^i, c \in C^\infty(\Omega)$. (`exists_lowerOrder_eq_restrictL` for Thm 1 does include $b, c \in L^\infty(\Omega)$.)

## What I'm Unsure Of / Non-Vacuity Notes

1. **Bochner-integral behavior on singular $f$ in `exists_contDiffOn_ae_eq`:** In `TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq`, `hu` assumes `energyFormH1 (fun _ => A) 0 0 u v = ∫ x in Omega, f x * value v x` for all `v : W1p0 volume Omega 2`. When $f \in L^2(\Omega)$ (or $f \in C^\infty(\overline{\Omega})$ on bounded $\Omega$), `f * v` is integrable for all `v ∈ H_0^1(Omega)`. However, if $f \in C^\infty(\Omega)$ fails to lie in $L^2(\Omega)$ near $\partial\Omega$, `f * v` may fail to be integrable for some `v ∈ H_0^1(Omega)`, on which Lean's Bochner integral defaults to `0`, making `hu` stricter than testing only against $C_c^\infty(\Omega)$. It is not vacuous (any `f * v` integrable pair is valid, and $f = 0$ is realized), so the theorem is restated faithfully and flagged in the proposal.
2. **Notation/unpacking burden for downstream challenges:** TauCeti encodes $H^m_{\mathrm{loc}}(\Omega)$ via universal quantification over `V : Opens (EuclideanSpace ℝ ι)` with compact `closure V ⊆ Omega`, plus projections `TauCeti.W1p.value`, `TauCeti.W1p.gradient`, `TauCeti.W1p.restrictL`, `TauCeti.Wkp.value`, and `TauCeti.Wkp.lowerOrder`. Whether any downstream note wants additional `abbrev`s for those projections is left for the owner's review.
3. **Full `mfg.py check` deferred to landing:** Running full `mfg.py check` invokes all paper packages (~16 min) and `refresh(..., pdf=True)`, which rewrites generated state/paper/book artifacts outside the four allowed paths in `packet.toml`. All targeted checks for this module (`preflight`, read-only `mfg` static checks, `lake build PDEBase.Interface.EllipticRegularity check_axioms`, `lake exe check_axioms PDEBase.Interface.EllipticRegularity`, proposal signature exact-match check, and vault collision check) were run directly on this branch.

## Verification Summary

- `python3 tools/mfg.py preflight` — exit 0, `Pre-flight: no problems found.`
- `python3 tools/mfg.py with-slot --light -- sh -c 'lake build PDEBase.Interface.EllipticRegularity check_axioms && lake exe check_axioms PDEBase.Interface.EllipticRegularity'` — `Build completed successfully (9186 jobs).`, `check_axioms: OK (65 declarations)` (only standard Lean axioms).
- Read-only `mfg` static checks (`source_problems`, `import_problems`, `structure_problems`, `trusted_layer_problems(r, "HEAD")`) — all `[]`.
- Proposal signature verification & vault collision check — 10/10 exact character-for-character matches, 0 lines over 100 columns, 0 vault note-name collisions.
