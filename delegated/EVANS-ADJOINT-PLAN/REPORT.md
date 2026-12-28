# EVANS-ADJOINT-PLAN Report

## What was done

1. **Verified branch and environment:** Confirmed `git branch --show-current` is `work/EVANS-ADJOINT-PLAN` in `~/WorkLocal/lean4mfg/delegated/EVANS-ADJOINT-PLAN`.
2. **Read Evans (2010) in full and cross-checked GPS (2015, 2016):**
   - Read all 36 pages of `literature/papers/Evans2010Adjoint/Evans2010Adjoint.pdf` (Arch. Rational Mech. Anal. 197 (2010), 1053–1088) and inventoried all 23 numbered results (22 theorems and 1 lemma) across Sections 1–7.
   - Cross-referenced every citation and use of the adjoint method in `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex` (especially Section 11, lines 1019–1236, and Section 3, lines 535–589) and `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex` (Sections 3, 5, 13, 15).
3. **Wrote [`paper_registry/inventory/Evans2010Adjoint.csv`](../../paper_registry/inventory/Evans2010Adjoint.csv):**
   - Recorded one row per numbered result (23 rows) with columns `label,section,kind,book_page,name,status,where,reusable,chapter,used_by,confidence`, classifying each result as `reusable = yes` (2 measure-disintegration results in `Transport`), `reusable = adapt` (7 parabolic/Hamilton–Jacobi/Fokker–Planck adjoint and weighted-estimate results), or `reusable = no` (14 whole-space vanishing-viscosity kinetic phase-space and contact-discontinuity results).
4. **Compiled proposed Lean 4 statements and wrote [`docs/EVANS_ADJOINT_PLAN.md`](../../docs/EVANS_ADJOINT_PLAN.md):**
   - Built `AnalysisBase.Domains.TorusModel` and `AnalysisBase.Sobolev.CylinderGreen` and compiled 7 proposed theorem statements with `sorry` in `~/.gemini/antigravity/brain/a8842fe3-8174-4592-a23c-b12e753b3e9d/scratch/EvansAdjointPlanScratch.lean` via `lake env lean` (exit code 0, zero errors).
   - Documented the dependency chain, adaptation requirements for $\mathbb{T}^d$ with $H(x, p)$ and forcing $f(t, x)$, verified Mathlib and project declaration names, organized 5 deliverable groups of 3–4 results each, and noted imprecisions in both Evans (2010) and `super-April2015.tex`.

## What I am unsure of

- **Placement of Group 1 (`adjoint_duality_identity` and `adjoint_mass_conservation`) between `PDEBase/Parabolic` and `PDEBase/FokkerPlanck`:** Both chapters in `book/structure.toml` are natural homes; `docs/EVANS_ADJOINT_PLAN.md` recommends `PDEBase/Parabolic` for the bilinear duality identity and `PDEBase/FokkerPlanck` for the adjoint density mass/fractional-power estimates, with `PDEBase/HamiltonJacobi` for the Hamilton–Jacobi representation and weighted derivative estimates.
- **Whether `spaceLaplacian` and `spaceDriftDiv` should remain transparent `abbrev`s or become `Spec/` definitions:** Using `abbrev` over `AnalysisBase.Domains.partialDeriv` avoids needing specification review for Group 1 while keeping statements readable.

## Anything surprising

- **How little of Evans (2010) is needed verbatim for GPS (2016), and how self-contained the periodic adaptation is:** Only Sections 1.2, 2, 3.5 (Step 1 of the proof of Theorem 3.9), 4.2, and 4.3 of Evans (2010) touch the PDE adjoint identities used in MFG; the bulk of Evans (2010) (Sections 3.1–3.4, 3.5 limit, 4.1, 5, 6, 7) concerns vanishing-viscosity phase-space Young measures and contact discontinuities. Moreover, the missing unweighted bound on $\iint H(x, Du) \, dx \, dt$ in `super-April2015.tex` (line 1121, where Proposition `pehm` is cited instead of `cpde_final.tex`'s `c4p1`) is an immediate corollary of the same periodic integration-by-parts infrastructure (corresponding to $\rho \equiv 1$).
