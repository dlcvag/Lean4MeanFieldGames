# Delegated Task Report: `SOBOLEV-PORT-PLAN`

## What Was Done

1. **Mapped Paper Requirements and Inter-Domain Relationships (`docs/SOBOLEV_PORT_PLAN.md` Section 1):**
   - Documented how all six MFG papers in the registry (`GomesRicciardi2026`, `FerreiraGomesUcer2025`, `GomesUcer2026`, `GomesPimentelSanchezMorgado2015`, `GomesPimentelSanchezMorgado2016`, `FerreiraGomesTada2021`) use Brezis Chapter 9 and Evans Chapter 5 Sobolev theory, citing exact `.tex` line numbers and theorem labels.
   - Specified how Euclidean-domain Sobolev spaces (`AnalysisBase.Sobolev.Euclidean.W1p d p Ω` and `W1p0 d p Ω`) align with the adopted torus spaces (`AnalysisBase.Sobolev.Torus.W1p d p`), periodic cylinder spaces (`AnalysisBase.Sobolev.Cylinder.SobolevGraph d T p`), the Gomes–Ricciardi box domain plan (`docs/GR_DOMAIN_PLAN.md`), and the Lipschitz/$C^1$ domain plan (`docs/LIPSCHITZ_DOMAIN_PLAN.md`). In particular:
     - `Euclidean.W1p d p Ω` uses the exact same closed-graph `Submodule ℝ (Ambient d p Ω)` design as `Torus.W1p d p`, so completeness ($1 \le p \le \infty$), reflexivity ($1 < p < \infty$), and separability ($1 \le p < \infty$) reuse `AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed`, `AnalysisBase.Lp.reflexive_lp`, and `separableSpace_dual_lp`.
     - `Euclidean.W1p0 d p Ω` is defined in the same ambient product `Ambient d p Ω` as the topological closure of the span of test-function graphs (`IsTestFunctionOn Ω φ`), making zero extension $W_0^{1,p}(\Omega) \to W^{1,p}(\mathbb{R}^d)$ an isometric linear embedding on test-function graphs that extends by continuity to the closure.
     - Multiplying a periodic lift by a smooth cutoff $\eta \in C_c^\infty(B(0, 2))$ with $\eta \equiv 1$ on $[0, 1]^d$ maps `Torus.W1p d p` into `Euclidean.W1p0 d p (B(0, 2))`, transferring Euclidean Gagliardo–Nirenberg–Sobolev, Morrey, and Rellich–Kondrachov embeddings to $\mathbb{T}^d$ in ~60 lines.

2. **Audited Mathlib, `lean/`, `DeGiorgi`, `EllipticPDE-0ccb4cf`, and `TauCeti-e8758b7` (`docs/SOBOLEV_PORT_PLAN.md` Section 2):**
   - Evaluated every row of Brezis Chapter 9 (`Sobolev`, rows 165–184 of `paper_registry/inventory/Brezis2011-classified.csv`), its relation to Brezis Chapter 8 (`1D`, rows 143–156), and Evans Chapter 5 (§§5.2–5.9), recording exact declaration names and explicit port-vs.-reproof decisions.
   - Identified high-value ports from `DeGiorgi` (`HasWeakPartialDeriv.mul_smooth`, the mollifier-commutation core in `SobolevSpace/Approximation.lean`, and `sobolev_of_approx` in `WholeSpaceSobolev.lean`) while avoiding `DeGiorgi/SobolevChainRule.lean` ($p=2$-only) and `DeGiorgi/BallExtension*.lean` (~5,500 lines, unit ball & $1 < p < \infty$ only) in favor of `lean/AnalysisBase/Sobolev/TorusLattice.lean` and `EllipticPdes/Embedding/ChainRule.lean` (which cover all $1 \le p \le \infty$ via local mollification on balls $B \Subset \Omega$).

3. **Compiled Candidate Definitions and First Two Deliverable Groups (`docs/SOBOLEV_PORT_PLAN.md` Section 3):**
   - Verified with `lake env lean` in `~/.gemini/antigravity/brain/a8842fe3-8174-4592-a23c-b12e753b3e9d/scratch/SobolevPortPlanScratch.lean` the proposed definitions (`partialDeriv`, `IsTestFunctionOn`, `HasWeakPartialDeriv`, `Ambient`, `testPairing`, `weakTest`, `weakGradientGraph`, `W1p`, `value`, `gradient`, `testGraph`, `W1p0`) and 11 theorem statements across Deliverable Groups 1 and 2.

4. **Organized Six Deliverable Groups and Recorded Source Subtleties (`docs/SOBOLEV_PORT_PLAN.md` Sections 4–5):**
   - Structured the chapter into six deliverable groups of 4–6 results (`SOBOLEV-EUCLIDEAN-FOUNDATION`, `SOBOLEV-W1P0-ZERO-EXTENSION-AND-POINCARE`, `SOBOLEV-MOLLIFICATION-AND-CHAIN-RULE`, `SOBOLEV-DIFFERENCE-QUOTIENTS-AND-CHANGE-OF-VARIABLES`, `SOBOLEV-MORREY-AND-CRITICAL-EMBEDDINGS`, and `SOBOLEV-RELLICH-KONDRACHOV-AND-HIGHER-ORDER`), all mapped to `AnalysisBase/Sobolev` in `book/structure.toml`.
   - Documented five neutral source observations for the owner ($C_c^\infty(\Omega)$ vs. $C_c^1(\Omega)$ test functions, explicit `LocallyIntegrableOn` fields to prevent vacuous integrals, $p=1$ vs. $1 < p \le \infty$ in Proposition 9.3, $G(0)=0$ on infinite-measure vs. finite-measure domains in Proposition 9.5, and extension-domain hypotheses in Theorem 9.16).

## What Is Uncertain

- **Approval of proposed definitions (`AnalysisBase.Sobolev.Euclidean`):** As noted in Section 3.1 of `docs/SOBOLEV_PORT_PLAN.md`, the definitions of `HasWeakPartialDeriv`, `W1p`, and `W1p0` on open Euclidean sets $\Omega \subseteq \mathbb{R}^d$ require owner approval before challenge generation.

## What Surprised Us

- Because `work/C1-SOBOLEV-INEQUALITIES` (`lean/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean`) and `work/SOBOLEV-LINES` (`lean/AnalysisBase/Sobolev/SobolevLines.lean`) are already complete, and `main` already has `AnalysisBase.Lp.Reflexive`, `AnalysisBase.Lp.Duality`, `AnalysisBase.Lp.Lyapunov`, and `AnalysisBase.Lp.KolmogorovRiesz`, the heaviest analytical engines of Brezis Chapter 9 (GNS, Poincaré, ACL slicing, and $L^p$ translation compactness) are already proved at the $C_c^1$ or $L^p$ level. Lifting them to `W1p0 d p Ω` and `W1p d p Ω` requires only the closed-graph definitions and standard density/closure arguments.
