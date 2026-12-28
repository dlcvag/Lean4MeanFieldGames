# Report: `UNBOUNDED-OPERATORS-PLAN`

## What I Did

1. **Verified branch and isolated clone:** Confirmed `git branch --show-current` printed `work/UNBOUNDED-OPERATORS-PLAN` in `~/WorkLocal/lean4mfg/delegated/UNBOUNDED-OPERATORS-PLAN`.
2. **Surveyed paper needs vs bounded `FA-CLOSED-RANGE`:**
   - Audited `paper_registry/inventory/Brezis2011-classified.csv` (rows 25, 28–35, 59, 138, 202–203, 212–213), `paper_registry/ROADMAP.md`, `paper_registry/analysis/`, `literature/papers/` (`GomesRicciardi2026`, `FerreiraGomesTada2021`, `FerreiraGomesUcer2025`, `GomesUcer2026`, `GomesPimentelSanchezMorgado2015`, `GomesPimentelSanchezMorgado2016`), `literature/books/foundations/Brezis2011.pdf` (pp. 40–48, 71–73, 192–194), and sibling task `FA-CLOSED-RANGE` (`docs/proposals/FA-CLOSED-RANGE.md` and `lean/AnalysisBase/FunctionalAnalysis/ClosedRange.lean`).
   - Documented with line citations where bounded `FA-CLOSED-RANGE` suffices (e.g., `GomesRicciardi2026` §4 where $\mathbf{D} : C^1 \to C^0 \times C^0$ acts on the full $C^1$ Banach norm; `FerreiraGomesTada2021` where $\hat{\mathcal{A}}$ carries its $H^{2k}$ norm; compact-perturbation Fredholm alternatives) versus which project results genuinely require the unbounded `LinearPMap` + `banachAdjoint` formulation:
     1. **Brezis Proposition 2.17** and **Theorem 3.24** (whose content is trivial for bounded operators),
     2. **Brezis Theorem 2.16** and **Corollary 2.18(i)**,
     3. **The PDE $L^p$ ($p \ne 2$) "method of a priori estimates"** via unbounded **Theorems 2.19–2.21** (Brezis Remark 19, p. 47 — where equipping $D(A)$ with the graph norm turns $\tilde{A}'$ into a map into the distributional dual $X_A^*$ instead of $L^{p'}$), and
     4. **Brezis Proposition 7.6** (maximal monotone symmetric $\implies$ self-adjoint on Hilbert spaces), which feeds into Theorem 7.7 and heat-equation Theorems 10.1–10.2 (`used_by: GomesPimentelSanchezMorgado2015; GomesPimentelSanchezMorgado2016`).
3. **Inventoried Mathlib `v4.35.0`, `lean/`, read-only siblings, and `TauCeti`:**
   - Searched `.lake/packages/mathlib`, `lean/`, read-only MFG siblings, and `TauCeti` (`v4.35.0` & `v4.36.0-rc2`). Confirmed Mathlib has `LinearPMap`, `LinearPMap.IsClosed`, `LinearPMap.IsClosable`, and Hilbert-only `LinearPMap.adjoint` (`Mathlib/Analysis/InnerProductSpace/LinearPMap.lean`), while Banach-space `banachAdjoint`, Theorem 2.16, Banach Proposition 2.17, Corollary 2.18, unbounded Theorems 2.19–2.21, Theorem 3.24, and Proposition 7.6 are absent from Mathlib, `lean/`, siblings, and `TauCeti`.
4. **Compiled exact Lean 4 statements against pinned Mathlib `v4.35.0`:**
   - Compiled an out-of-repository scratch file via `lake env lean` with `set_option linter.mathlibStandardSet true`, exiting with code `0` and zero style/linter warnings:
     - **Complete `sorry`-free constructive definition** of `banachAdjoint : (E →ₗ.[ℝ] F) → (StrongDual ℝ F →ₗ.[ℝ] StrongDual ℝ E)` (plus helpers `banachAdjointDomain`, `banachAdjointDomainMkCLM`, `banachAdjointExtend`, `banachAdjointAux`), explicitly flagged as the sole proposed `Spec` definition requiring owner approval.
     - **All 16 theorem statements across Groups 1–4** with `sorry`: `mem_banachAdjoint_domain_iff`, `banachAdjoint_apply_eq_and_unique`, `toPMap_banachAdjoint_eq_precomp`, `mem_banachAdjoint_graph_iff`, `banachAdjoint_isClosed` (Prop. 2.17), `closed_subspace_sup_inf_orthogonal` (Prop. 2.14 & Cor. 2.15), `isClosed_sup_iff_orthogonal` (Thm. 2.16), `banachAdjoint_ker_and_range_le_orthogonal`, `closed_ker_and_range_orthogonal` (Cor. 2.18), `unbounded_closed_range_theorem` (Thm. 2.19), `unbounded_isClosed_range_iff_infDist_le` (Remark 18), `unbounded_surjective_iff_banachAdjoint_bounded_below` (Thm. 2.20), `unbounded_banachAdjoint_surjective_iff_bounded_below` (Thm. 2.21), `banachAdjoint_domain_dense_of_reflexive` (Remark 15 / Thm. 3.24(1)), `banachAdjoint_bidual_graph_eq`, and `banachAdjoint_bidual_eq` (Thm. 3.24).
5. **Wrote `docs/UNBOUNDED_OPERATORS_PLAN.md`:** Organized into the 5 required sections, with 5 deliverable groups of 3–5 results each and 6 source imprecisions noted neutrally for the owner.

## What Surprised Me

- **Zero completeness needed for `banachAdjoint`, Proposition 2.17, and Corollary 2.18:** Because `ContinuousLinearMap.extend` requires completeness only of the codomain (`ℝ`) rather than `E` or `F`, `banachAdjoint` and all of Groups 1–2 (except Theorem 2.16) hold for arbitrary normed spaces without `[CompleteSpace E]` or `[CompleteSpace F]`.
- **`LinearPMap` has no `.range` declaration in Mathlib `v4.35.0`:** While `LinearPMap.ker` and `LinearPMap.graph` exist in `Mathlib/LinearAlgebra/LinearPMap.lean`, the range submodule in `F` must be written `A.toFun.range` (and global surjectivity as `Function.Surjective A`).
- **Typo in Brezis Theorem 2.21 (printed p. 47):** The printed statement reads *"let $A : D(A) \subset F$ be an unbounded linear operator..."*, omitting $E \to$.
- **`TauCeti` coverage gap:** Even though `TauCeti` (`v4.35.0` and `v4.36.0-rc2`) already develops `LinearPMap` resolvents, Hille–Yosida semigroup generation, and Hilbert Kato–Rellich self-adjointness, it still has no Banach-space adjoint for `LinearPMap`.

## What I'm Unsure Of (Owner Decisions)

1. **Approval and placement of `banachAdjoint` in `Spec/`:** Whether the owner approves `banachAdjoint` as written in `lean/AnalysisBase/FunctionalAnalysis/Spec/UnboundedAdjoint.lean` (over `ℝ`, matching the rest of `AnalysisBase/FunctionalAnalysis/`, or generalized to `[RCLike 𝕜]`).
2. **Normed vs Banach hypotheses on Proposition 2.17 and Corollary 2.18:** Whether challenges for Proposition 2.17 (`banachAdjoint_isClosed`) and Corollary 2.18 (`closed_ker_and_range_orthogonal`) should omit `[CompleteSpace E] [CompleteSpace F]` (strictly more general, zero extra proof work) or include them to mirror Brezis §2.6's standing Banach-space assumption.
3. **Formulation of $A^{**} = A$ in Theorem 3.24:** Whether the challenge for Theorem 3.24 should use the domain-and-value statement `banachAdjoint_bidual_eq` (`G4.3`), the graph identity `banachAdjoint_bidual_graph_eq` (`G4.2`), or both.
