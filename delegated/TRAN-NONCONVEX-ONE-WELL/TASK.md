# TRAN-NONCONVEX-ONE-WELL: the effective Hamiltonian of a nonconvex one-well Hamiltonian

You're working on a self-contained task for Lean4MFG, in your own separate clone. Read `AGENTS.md` first.

**First run `git branch --show-current`. It must print `work/TRAN-NONCONVEX-ONE-WELL`. If it doesn't, stop and say so.**

## Prerequisites

Everything this task uses is on `main`. Check that these files exist and contain these lines, else stop and say so:

- `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianFormulas.lean`: `theorem IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian` and `theorem IsPeriodicCoerciveHamiltonian.isGreatest_effectiveHamiltonian`.
- `lean/PDEBase/HamiltonJacobi/ConvexSolutions.lean`: `theorem isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_convex`.
- `lean/AnalysisBase/Sobolev/LipschitzMollification.lean`: `theorem gradient_mollify_eq_integral`.

This task does not use the flat-parts work (`TRAN-HBAR-FLAT-PARTS`, `EffectiveHamiltonianFlatParts.lean`), which may or may not be in your clone. Don't import it.

## Goal

From Section 4.6 ("Some representation formulas of the effective Hamiltonian in nonconvex settings") of `chapter-periodic.tex`, for separable Hamiltonians `H(p) − V(y)`, after the results this needs. In order:

1. **The quasiconvex Barron–Jensen theorems** (the book's exercise `exe: BJ for quasiconvex H`, `chapter2-HJ.tex` lines 1354–1357): Theorems 2.32 and 2.34 hold with level-set quasiconvexity in place of convexity. The book uses this in the proof of Theorem 4.28 (line 1565) and gives no proof.
2. **Comparison lemmas for cell constants** (project lemmas the book uses without statement): reflection `v ↦ −v`, cell constants of an anti-coercive `K(p) − V(y)`, monotonicity in the Hamiltonian, the sup-norm bound, a lower bound, and evenness of `H̄` for even quasiconvex `H` (the evenness half of Corollary 4.19).
3. **Theorem 4.28** (`thm:rep1`, statement lines 1493–1506, proof lines 1513–1617): `H̄ = max{H̄₁, H̄₂, 0}`, and `H̄` is even.
4. **Corollary 4.30** (`cor:rep1`, lines 1674–1687): the radial case `H = ψ(|p|)`.
5. **Corollary 4.33** (`cor:rep3`, statement lines 1750–1762, proof lines 1774–1813): when `osc V ≥ max_Ū H`, `H̄ = max{H̄₁, −min V}`; optionally, that `H̄` is then quasiconvex.
6. **Optional: Corollary 4.32** (`cor:rep2`, lines 1701–1719): `H̄ = max{H̄̃₁, H̄₂}` with the truncated branch.
7. **Optional, only if everything above is done: Lemma 4.34** (`thm:rep2`, lines 1882–1904), two wells. **Theorem 4.35** (`Maintheorem`, lines 2090–2101) is not expected: if you reach it, stop and report instead.

Items 1 to 4 are the core. Item 5 is wanted and comes next; stop on it if it fights back.

The source is Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, as the author's LaTeX source with its compiled PDF, in `literature/books/Tran2021/` (the PDF is `Hamilton--Jacobi-AMS-Tran.pdf`). It is the author's file, so places are given by source file and line, and by the numbers of that PDF, never by a printed page. Read each statement and its proof there before stating it. The project's record of the book is `paper_registry/inventory/Tran2021.csv` (rows 4.19, 4.28 to 4.35), with `docs/TRAN2021_PLAN.md` for the plan (section 2 for the settings). The results come from Qian, Tran and Yu, as the book says at line 1447; the bibliography key is the book's `QiTrYu` and is not in `bibliography/`: don't invent one, and cite the book.

Four files, all in namespace `PDEBase.HamiltonJacobi`. The library's `lakefile.toml` uses globs, so no root file needs editing. Keep each under 1,000 lines.

- `lean/PDEBase/HamiltonJacobi/QuasiconvexSolutions.lean` (item 1), importing `PDEBase.HamiltonJacobi.ConvexSolutions` and `AnalysisBase.Sobolev.LipschitzMollification`.
- `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianComparison.lean` (item 2), importing `PDEBase.HamiltonJacobi.EffectiveHamiltonianFormulas`, `PDEBase.HamiltonJacobi.EffectiveHamiltonian` and `PDEBase.HamiltonJacobi.QuasiconvexSolutions`.
- `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneWell.lean` (items 3 to 6), importing the comparison file.
- `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianTwoWells.lean` (item 7, only if you get there; don't create it otherwise).

**Don't write challenges or notes.** Write `docs/proposals/TRAN-NONCONVEX-ONE-WELL.md` with, for each result: a proposed note name, a readable statement, its source (book label, file and lines, or "no printed source" for a project lemma, with where the book uses it), and the exact Lean signature. Then prove each with exactly that signature. In each docstring give the book's label and its source file and lines. Where the Lean differs from the book's wording, say how and why it is the same mathematics.

## The setting

Read `lean/PDEBase/HamiltonJacobi/CellProblem.lean`, `CellProblemExistence.lean`, `EffectiveHamiltonian.lean`, `EffectiveHamiltonianFormulas.lean` and `EffectiveHamiltonianConvex.lean` first (`python3 tools/mfg.py outline <file>`), and use their definitions as they are; do not edit them. The torus is not used: periodic functions on `ℝⁿ = EuclideanSpace ℝ (Fin n)`, `IsPeriodic` from `lean/AnalysisBase/Spec/Domains/Torus.lean` (namespace `AnalysisBase.Domains`).

- `H̄(p)` is `effectiveHamiltonian hH p` (`CellProblemExistence.lean:493`), with `hH : IsPeriodicCoerciveHamiltonian H` (`CellProblem.lean:60`). As in Lemma 4.21 (`effectiveHamiltonian_half_sq_sub`, `EffectiveHamiltonianConvex.lean:449`), take `hH` for the separable Hamiltonian `fun y p => H p - V y` as a hypothesis.
- **Anti-coercive Hamiltonians.** The book's `H₂` tends to `−∞`, so `H₂(p) − V(y)` is not `IsPeriodicCoerciveHamiltonian`, and `effectiveHamiltonian` does not apply. Use the library's `IsCellConstant K p c` (`CellProblem.lean:80`), which is defined for any `K`: "`H̄₂(p)`" is the `c` with `IsCellConstant (fun y q => H₂ q - V y) p c`. Item 2 proves that this `c` exists and is unique, so statements of the form "for every such `c`" are not empty. Don't add a definition for it unless the statements become unreadable without one; if you do, it is a new definition for the owner's approval.
- "`min V = 0`" is written as in Lemma 4.21: `hVnn : ∀ y, 0 ≤ V y` and `hy₀ : V y₀ = 0`, with `hV : Continuous V` and `hVp : IsPeriodic V`.
- Level-set quasiconvex is Mathlib's `QuasiconvexOn ℝ Set.univ f` (`Mathlib/Analysis/Convex/Quasiconvex.lean:49`), quasiconcave is `QuasiconcaveOn ℝ Set.univ f`, even is `∀ p, f (-p) = f p`, and `lim_{|p|→∞} f = ±∞` is `Filter.Tendsto f (Filter.cocompact _) Filter.atTop` (or `atBot`).

Results that the library proves privately and you need (for instance `exists_isMax_isMin_of_periodic`, `EffectiveHamiltonian.lean:67`, `frechetSubdiff_neg_iff`, `ConvexSolutions.lean:114`, or `isSupergradient_sub_const`, `CellProblemExistence.lean:148`) are restated privately in your file, not made public.

## A misprint in Theorem 4.28 (record it in the report)

Condition `eq: H bar nonconvex simplest case 2` (lines 1466–1473) asks that `H₂ = H` in `U` and `H₂ < 0` in `ℝⁿ \ U`. Together with the continuity of `H₂` and `H = 0` on `∂U` this is contradictory: a point `p₀ ∈ ∂U` is a limit of points of `U` (`U` is open, so `∂U ⊆ Ū`), so `H₂(p₀) = H(p₀) = 0`, while `p₀ ∉ U` asks `H₂(p₀) < 0`. As printed, the theorem is vacuous. The radial example confirms the reading: under `psi-1-2`, `ψ₂(1) = ψ(1) = 0` on `∂U = {|p| = 1}`. The proof uses only `H₂ < 0` off `Ū` (Step 4, line 1611, "as `p ∉ Ū`"). **State `∀ p ∉ closure U, H₂ p < 0`**, say so in the docstring of every result that carries the hypothesis (4.28, 4.33, and the corollaries through them), It is already recorded as row 35 of `paper_registry/misprints/Tran2021.md` and finding `TRAN-THM-4-28-CLOSURE`; cite them in the docstrings. Don't edit the misprints file. The condition on `H₁` (`H₁ = H` off `U`, `H₁ < 0` in `U`) is consistent and stays as printed.

Misprints 11 and 12 of `paper_registry/misprints/Tran2021.md` are in Corollary 4.32: the truncated branch is `max{ψ₁(r), 0}`, and `H̃₁(p) = ψ̃₁(|p|)`.

## The results

### 1. The quasiconvex Barron–Jensen theorems (`QuasiconvexSolutions.lean`)

Proposed, with the hypotheses of the library's convex versions and `QuasiconvexOn` in place of `ConvexOn`:

```lean
theorem isStaticViscositySubsolution_iff_ae_of_quasiconvex {n : ℕ} {K : NNReal}
    {lam : ℝ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_qconv : ∀ x, QuasiconvexOn ℝ Set.univ (H x))
    (hu : LipschitzWith K u) :
    IsStaticViscositySubsolution Set.univ (fun x r p => lam * r + H x p) u ↔
      ∀ᵐ x ∂MeasureTheory.volume, lam * u x + H x (gradient u x) ≤ 0

theorem isStaticViscositySolution_iff_frechetSubdiff_eq_zero_of_quasiconvex {n : ℕ}
    {K : NNReal} {lam : ℝ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_qconv : ∀ x, QuasiconvexOn ℝ Set.univ (H x))
    (hu : LipschitzWith K u) :
    IsStaticViscositySolution Set.univ (fun x r p => lam * r + H x p) u ↔
      ∀ x : EuclideanSpace ℝ (Fin n), ∀ p ∈ AnalysisBase.Convex.frechetSubdiff u x,
        lam * u x + H x p = 0
```

**Proof: the book's proofs of 2.32 and 2.34** (`chapter2-HJ.tex` lines 1168–1205 and 1236–1272), as the library has them in `ConvexSubsolutions.lean:140` and `ConvexSolutions.lean:130`, with one step changed. The forward direction of 2.32 doesn't use convexity (Rademacher and `staticViscositySubsolution_le_zero_of_differentiableAt`, `StaticViscosity.lean:250`). In the converse, Jensen's inequality is replaced by: for `x` fixed and almost every `y` in `B(0, ε)`, `Du(x − y)` lies in the sublevel set `S = {q | H x q ≤ −λ u(x) + |λ| K ε + ω(ε)}` (move `x − y` to `x` with the modulus `ω` of `H`, as the book does, and `u(x − y)` to `u(x)` with the Lipschitz bound); `S` is convex (`hH_qconv`) and closed (`H x` is continuous), so the average `Du^ε(x) = ∫ Du(x − y) η_ε(y) dy` (`gradient_mollify_eq_integral`, `LipschitzMollification.lean:213`) lies in `S` (`Convex.integral_mem`, `Mathlib/Analysis/Convex/Integral.lean:56`, for the probability measure `η_ε dy`). Then pass to the limit with `isStaticViscositySubsolution_of_tendstoLocallyUniformly` (`ConvexSubsolutions.lean:63`) as the convex proof does. Theorem 2.34 is then the book's reflection argument word for word; note that `p ↦ H(x, −p)` is quasiconvex when `H x` is. Read the convex proofs and reuse their structure; restate privately what is private there. A convex function is quasiconvex (`ConvexOn.quasiconvexOn`), so the convex theorems are special cases; don't change them.

If the general `λ` fights back, state both with `λ = 0` only (that is all items 2 to 7 use), and say so in the proposal and report.

### 2. Comparison lemmas (`EffectiveHamiltonianComparison.lean`)

Project lemmas, used by the book without statement. Names and forms are proposals.

- **Reflection.** `isCellConstant_neg_iff`: for any `K : ℝⁿ → ℝⁿ → ℝ`, `IsCellConstant K p c ↔ IsCellConstant (fun y q => -K y (-q)) (-p) (-c)`. Proof: `v ↦ −v`; the superdifferential of `−v` is minus the subdifferential of `v` (`frechetSubdiff_neg_iff`), so the subsolution and supersolution tests exchange. This is the book's second observation at `chapter2-HJ.tex` lines 1243–1244.
- **Anti-coercive cell constants.** For `K : ℝⁿ → ℝ` continuous with `Tendsto K (cocompact _) atBot` and `V` continuous and periodic: `∃! c, IsCellConstant (fun y q => K q - V y) p c`, and every such `c` has a Lipschitz periodic cell solution. Proof: by reflection, from Theorem 4.3 for the coercive `fun y q => -K (-q) + V y` (`existsUnique_isCellConstant`, `CellProblemExistence.lean:482`, and `exists_lipschitz_of_subsolution`, `CellProblem.lean:302`). The book takes `H̄₂` for granted.
- **Rough bounds for any cell constant.** If `IsCellConstant K p c`, then `⨅ y, K y p ≤ c ≤ ⨆ y, K y p` for `K` continuous and periodic in `y`. This is Step 1 of the proof of 4.28 (line 1520: the supersolution test at a minimum point of `v`), and the proof of `effectiveHamiltonian_rough_bounds` (`EffectiveHamiltonian.lean:313`) works without coercivity.
- **Monotonicity.** If `hH : IsPeriodicCoerciveHamiltonian H`, `K y q ≤ H y q` for all `y, q`, and `IsCellConstant K p c`, then `c ≤ effectiveHamiltonian hH p`: the cell solution of `K` is a supersolution for `H`, and `isGreatest_effectiveHamiltonian` (`EffectiveHamiltonianFormulas.lean:194`) applies. The book's "as `H_i ≤ H`, `H̄_i ≤ H̄`" (line 1534). Also the version `H ≤ K` with `K` coercive, `effectiveHamiltonian hH p ≤ effectiveHamiltonian hK p`, and the constant shift `IsCellConstant (fun y q => K y q + a) p (c + a) ↔ IsCellConstant K p c`.
- **Sup-norm bound.** For coercive `H` and `K` with `|H y q − K y q| ≤ δ` everywhere, `|effectiveHamiltonian hH p − effectiveHamiltonian hK p| ≤ δ` (monotonicity and the shift). The same for anti-coercive cell constants through reflection. This gives the continuity of `σ ↦ H̄^σ(p)` for `H(p) − σV(y)` that Step 4 uses (line 1608), with Lipschitz constant `max V`.
- **Lower bound.** For coercive `H`, if `a ≤ H y₀ q` for all `q` at some `y₀`, then `a ≤ effectiveHamiltonian hH p`. Proof, the book's (line 1524): a Lipschitz cell solution (`exists_lipschitz_cell_solution`, `CellProblemExistence.lean:382`) is differentiable almost everywhere, satisfies the subsolution test there, so `H(y, p + Dv(y)) ≤ H̄(p)` for a.e. `y`; compare `EffectiveHamiltonianConvex.lean:449`, whose proof does this for the mechanical Hamiltonian. Here the a.e. set must reach `y₀`: use that `y ↦ inf_q H(y, q)` is continuous, or state the lemma with `∀ y` in place of `y₀` and pass from a.e. to all `y` by continuity (`forall_le_of_ae_le_of_continuous`, `ConvexSolutions.lean:49`, private). Choose the form that is easiest and say which.
- **Evenness for even quasiconvex `H` (Corollary 4.19, evenness half,** `cor: H bar even quasiconvex`, `chapter-periodic.tex` lines 1186–1190): if `H(y, ·)` is quasiconvex and even for every `y`, `effectiveHamiltonian hH (-p) = effectiveHamiltonian hH p`. **Route.** The book derives it from the inf-max formula for quasiconvex `H` (Exercise `exe:inf-sup formula for quasiconvex H`, lines 1151–1158), which it doesn't prove and the library doesn't have (Theorem 4.13 is for convex `H`). Prove it instead by the mechanism of the book's own Step 2 (lines 1562–1574): if `v` is a Lipschitz cell solution at `p`, then `w = −v` is continuous and periodic, and for `q ∈ D⁺w(y)` one has `−q ∈ D⁻v(y)`, so item 1 gives `H(y, p − q) = H̄(p)`, and evenness gives `H(y, −p + q) = H̄(p)`; so `w` is a subsolution at `−p` and level `H̄(p)`, and `isLeast_effectiveHamiltonian` (`EffectiveHamiltonianFormulas.lean:170`) gives `H̄(−p) ≤ H̄(p)`. Apply it twice. Item 1 needs `H` bounded and uniformly continuous on `ℝⁿ × B(0, R)` for the shifted Hamiltonian `(y, q) ↦ H(y, p + q) − c`; `bounded_of_periodic_fst` (`CellProblem.lean:113`) and `uniformContinuousOn_ball` (`CellProblem.lean:289`) give them. This route is the packet's choice, for the owner to see; say so in the docstring and report. The quasiconvexity half of 4.19 is optional, at item 5.

Name the public lemmas specifically (for example with `isCellConstant_` or `effectiveHamiltonian_` prefixes) and keep helpers `private`.

### 3. Theorem 4.28 (`EffectiveHamiltonianOneWell.lean`)

Proposed (every hypothesis of `eq: H bar nonconvex simplest case 1` and `2`, lines 1453–1473, plus `V`):

```lean
theorem effectiveHamiltonian_eq_max_of_oneWell {n : ℕ}
    {H H₁ H₂ V : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hH_nn : ∀ p, 0 ≤ H p) (hH_min : ∃ p, H p = 0)
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hH_zero : {p | H p = 0} = frontier U) (hH_even : ∀ p, H (-p) = H p)
    (hH_max : ∀ p, H p = max (H₁ p) (H₂ p))
    (hH₁_cont : Continuous H₁) (hH₁_qconv : QuasiconvexOn ℝ Set.univ H₁)
    (hH₁_even : ∀ p, H₁ (-p) = H₁ p) (hH₁_out : ∀ p ∉ U, H₁ p = H p)
    (hH₁_in : ∀ p ∈ U, H₁ p < 0)
    (hH₂_cont : Continuous H₂) (hH₂_qconc : QuasiconcaveOn ℝ Set.univ H₂)
    (hH₂_even : ∀ p, H₂ (-p) = H₂ p) (hH₂_in : ∀ p ∈ U, H₂ p = H p)
    (hH₂_out : ∀ p ∉ closure U, H₂ p < 0)
    (hH₂_lim : Filter.Tendsto H₂ (Filter.cocompact _) Filter.atBot)
    (hV : Continuous V) (hVp : AnalysisBase.Domains.IsPeriodic V)
    (hVnn : ∀ y, 0 ≤ V y) {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : V y₀ = 0)
    (hHV : IsPeriodicCoerciveHamiltonian (fun y p => H p - V y))
    (hH₁V : IsPeriodicCoerciveHamiltonian (fun y p => H₁ p - V y))
    (p : EuclideanSpace ℝ (Fin n)) {c₂ : ℝ}
    (hc₂ : IsCellConstant (fun y q => H₂ q - V y) p c₂) :
    effectiveHamiltonian hHV p = max (max (effectiveHamiltonian hH₁V p) c₂) 0
```

and `effectiveHamiltonian_neg_of_oneWell`, with the same hypotheses but no `p`, `c₂`, `hc₂`, concluding `∀ p, effectiveHamiltonian hHV (-p) = effectiveHamiltonian hHV p`.

Notes on the hypotheses. `hHV` and `hH₁V` carry the continuity and coercivity of `H` and `H₁` ("`H` coercive", "`H₁` coercive"). The book's `U` is a bounded domain; connectedness is not used by the proof, so it is left out (the statement is more general; say so). `min H = 0` is `hH_nn` and `hH_min`. `hH_max` and `hH_even` follow from the others but are the book's, so keep them. `hH₂_out` is the corrected reading above. For `n = 0` the hypotheses are inconsistent (`frontier U` is empty, and `hH_min` gives a zero), which is harmless; don't add `0 < n` unless a proof needs it.

**Follow the book's proof** (lines 1513–1617), step by step:

- **Step 1** (lines 1515–1534). `0 ≤ H̄(p) ≤ H(p)`: the rough bounds and the lower bound of item 2 (`min_q (H(q) − V(y₀)) = 0`). Then `H̄₁ ≤ H̄` and `c₂ ≤ H̄` by monotonicity (`H₁ ≤ H`, `H₂ ≤ H` from `hH_max`). So `H̄ ≥ max{H̄₁, c₂, 0}`.
- **Step 2** (lines 1540–1574). If `H̄₁(p) ≥ 0`, then `H̄(p) ≤ H̄₁(p)`. `H̄₁` is even (item 2). Take a Lipschitz cell solution `v` of `H₁` at `−p`, put `w = −v`; for `q ∈ D⁺w(y)`, item 1 gives `H₁(p + q) − V(y) = H̄₁(p)` (evenness of `H₁`), so `H₁(p + q) ≥ 0`, so `p + q ∉ U` (`hH₁_in`) and `H(p + q) = H₁(p + q)` (`hH₁_out`). So `w` is a subsolution of `H(p + Dw) − V ≤ H̄₁(p)`, and `isLeast_effectiveHamiltonian` concludes. The book's condition "`H̄₁(p) ≥ max{H̄₂(p), 0}`" is used only through `H̄₁(p) ≥ 0`: state the step as a lemma with that hypothesis, since Step 4 needs it so.
- **Step 3** (lines 1579–1584, "similar"). If `c₂ ≥ 0`, then `H̄(p) ≤ c₂`, with the cell solution `v` of `H₂` at `p` itself. For `q ∈ D⁺v(y)`, item 1 applied to the reflected solution `−v` (quasiconvex `q ↦ −H₂(p − q) + V(y) + c₂`) gives `H₂(p + q) − V(y) = c₂ ≥ 0`, so `p + q ∈ closure U` (`hH₂_out`), and `H(p + q) = H₂(p + q)` there (in `U` by `hH₂_in`; on `frontier U` both are `0`, by `hH_zero` and continuity of `H₂` along points of `U`). The book leaves this step to the reader; write it out.
- **Step 4** (lines 1589–1616). If `H̄₁(p) < 0` and `c₂ < 0`, then `H̄(p) = 0`. For `σ ∈ [0, 1]` let `H̄^σ`, `H̄₁^σ`, `c₂(σ)` be the constants for `H(q) − σV(y)`, `H₁(q) − σV(y)`, `H₂(q) − σV(y)` (coercivity of the first two follows from `hHV`, `hH₁V` and `0 ≤ σV ≤ V`; `c₂(σ)` exists by item 2). `p ∈ frontier U` is Step 1. If `p ∉ closure U`: `H̄₁^0(p) = H₁(p) = H(p) > 0` (rough bounds; `H(p) ≠ 0` by `hH_zero`) and `H̄₁^1(p) < 0`, so by continuity in `σ` (the sup-norm bound) and `intermediate_value_Icc` there is `s` with `H̄₁^s(p) = 0`; Step 2 at level `s` (with `sV`, whose minimum is `0`) gives `H̄^s(p) ≤ 0`; and `0 ≤ H̄ = H̄^1 ≤ H̄^s` by Step 1 and monotonicity. If `p ∈ U`: the same with `c₂(σ)` and Step 3 (`c₂(0) = H₂(p) = H(p) > 0`). The book says this case is analogous; write it out.
- **Conclusion and evenness.** The three cases give `H̄ ≤ max{H̄₁, c₂, 0}`. `H̄₁` is even (item 2), and `c₂` is even in `p` by the same argument through reflection (or because `q ↦ −H₂(−q)` is even and quasiconvex), so `H̄` is even.

### 4. Corollary 4.30

`H(p) = ψ(|p|)`, `H₁(p) = ψ₁(|p|)`, `H₂(p) = ψ₂(|p|)`, with `ψ, ψ₁, ψ₂ : ℝ → ℝ` and the conditions `psi-con` (lines 1637–1644) and `psi-1-2` (lines 1645–1652): `ContinuousOn` each on `Set.Ici 0`; `0 < ψ 0`, `ψ 1 = 0`, `Tendsto ψ atTop atTop`, `StrictAntiOn ψ (Set.Icc 0 1)`, `StrictMonoOn ψ (Set.Ici 1)`; `Set.EqOn ψ₁ ψ (Set.Ici 1)`, `StrictMonoOn ψ₁ (Set.Icc 0 1)`; `Set.EqOn ψ₂ ψ (Set.Icc 0 1)`, `StrictAntiOn ψ₂ (Set.Ici 1)`, `Tendsto ψ₂ atTop atBot`. (The book writes the open intervals `(0, 1)` and `(1, ∞)`; with continuity the closed ones are the same, so use whichever reads better and say so.) The conclusion is that of Theorem 4.28, with coercivity hypotheses `hHV`, `hH₁V` for `fun y p => ψ ‖p‖ - V y` and `fun y p => ψ₁ ‖p‖ - V y`. Suggested name `effectiveHamiltonian_eq_max_of_radial_oneWell`.

**Proof.** The book says the hypotheses of 4.28 "clearly" hold with `U = ball 0 1`; check each and apply Theorem 4.28. `frontier (ball 0 1) = sphere 0 1` (`frontier_ball`; mind `n = 0`). `H₁` is quasiconvex because `ψ₁` is monotone on `[0, ∞)` (its sublevel sets are balls, the empty set or everything); `H₂` is quasiconcave because `ψ₂` is antitone on `[0, ∞)`. `H₂ < 0` off the closed ball, as the corrected reading needs. `ψ₁ < 0` on `[0, 1)` and `ψ₂ < 0` on `(1, ∞)` from strict monotonicity and the value `0` at `1`. `H = max{H₁, H₂}` from the monotonicity of each piece.

### 5. Corollary 4.33

The hypotheses of Theorem 4.28 except `hH₂_qconc` and `min V = 0`: `V` continuous and periodic, with a minimum point `y₀` and a maximum point `y₁` (`∀ y, V y₀ ≤ V y ≤ V y₁`), and `hosc : ∀ p ∈ closure U, H p ≤ V y₁ - V y₀` (the book's `osc V ≥ max_Ū H`; its `= max H₂` is a consequence, not a hypothesis). Conclusion: `∀ p, effectiveHamiltonian hHV p = max (effectiveHamiltonian hH₁V p) (-V y₀)`. Suggested name `effectiveHamiltonian_eq_max_of_large_oscillation`.

**Follow the book's proof** (lines 1774–1813):

- **Reduce to `min V = 0`.** `V − V(y₀)` has minimum `0`, and the shift lemma of item 2 moves `H̄` and `H̄₁` by `V(y₀)`.
- **The function `H₂⁺`.** The book says only "choose" an even, quasiconcave, continuous `H₂⁺` with `{H₂⁺ = 0} = ∂U`, `H ≤ H₂⁺` in `U`, `max H₂⁺ = max_Ū H`, `H₂⁺ → −∞`, and `H₂⁺ < 0` off `Ū` (needed for Theorem 4.28 in the corrected reading). A construction, which is the packet's choice: `U = {H₁ < 0}` (by `hH₁_in`, `hH₁_out` and `hH_nn`) is convex (`QuasiconvexOn.convex_lt`), symmetric (`H₁` even), open, bounded, and contains `0`. Let `g = gauge U` (Mathlib `Analysis/Convex/Gauge.lean`: `continuous_gauge`, `gauge_lt_one_iff_mem_interior`, `gauge_le_one_iff_mem_closure`); `g` is even, convex, `g < 1` exactly on `U`, `g = 1` exactly on `∂U`, and `g ≥ ‖p‖ / R` for `U ⊆ ball 0 R`. Let `M = max_Ū H`, `ω(s) = sup {H q | q ∈ Ū, 1 − g q ≤ s}` for `s ∈ [0, 1]` (nondecreasing, `ω(0) = 0`, `ω(s) → 0` as `s → 0` by compactness), and the continuous nondecreasing majorant `ω̂(s) = ∫_1^2 ω(min(s t, 1)) dt`. Put `H₂⁺(p) = min(ω̂(1 − g p), M)` when `g p ≤ 1` and `H₂⁺(p) = 1 − g p` when `g p ≥ 1`. It is a nondecreasing function of the concave `1 − g`, hence quasiconcave. Any other construction is fine; say which you used.
- **The rest.** `H⁺ = max{H, H₂⁺}` satisfies the hypotheses of Theorem 4.28 with `H₁` and `H₂⁺`, so `H̄⁺ = max{H̄₁, H̄₂⁺, 0}`. `H̄₂⁺ ≤ max H₂⁺ − max V ≤ 0`: by reflection, from the lower bound of item 2 applied at the maximum point `y₁` of `V` (the book's inequality at line 1806). And `max{H̄₁, 0} ≤ H̄ ≤ H̄⁺` by Step 1 and monotonicity.

**Optional: "In particular, `H̄` is quasiconvex."** It needs `H̄₁` quasiconvex, the other half of Corollary 4.19, which the book leaves as an exercise (lines 1160–1164). Route: the quasiconvex form of the mollification step `exists_smooth_periodic_subsolution` (`EffectiveHamiltonianConvex.lean:160`), with the sublevel-set argument of item 1 in place of Jensen, gives smooth periodic `φ` with `H(y, p + Dφ) ≤ H̄(p) + ε`; then for `H̄(p₁), H̄(p₂) ≤ t` the combination `aφ₁ + bφ₂` gives `H̄(ap₁ + bp₂) ≤ t + ε` by quasiconvexity and `effectiveHamiltonian_le_of_contDiff` (`EffectiveHamiltonianConvex.lean:143`). The maximum of a quasiconvex function and a constant is quasiconvex. Do this only if everything else in items 1 to 5 is done.

### 6. Optional: Corollary 4.32

The hypotheses of Corollary 4.30, with `H̃₁(p) = max (ψ₁ ‖p‖) 0` (misprints 11 and 12) and `hH̃₁V` for it. Conclusion: `effectiveHamiltonian hHV p = max (effectiveHamiltonian hH̃₁V p) c₂`. **The book's route** ("by Corollary 4.30 and approximation", line 1699): `ψ₁^k(r) = (r − 1)/k` on `[0, 1]` and `ψ` on `[1, ∞)` satisfies `psi-1-2` and `|ψ₁^k − ψ̃₁| ≤ 1/k`, so `H̄₁^k → H̄̃₁` by the sup-norm bound; Corollary 4.30 for each `k` and the limit give `H̄ = max{H̄̃₁, c₂, 0}`, and `H̄̃₁ ≥ 0` (the lower bound, as `H̃₁ ≥ 0`) removes the `0`.

### 7. Optional: Lemma 4.34

Only if items 1 to 6 are done, in `EffectiveHamiltonianTwoWells.lean`. Read lines 1816–2035. The Hamiltonian `K = min{φ₂, φ₃}` is anti-coercive, so `K̄` is a cell constant as for `H₂`. State the two formulas and evenness; the proof uses Theorem 4.28's steps with the patching of Step 4 again. If the statement needs more than the lemmas above, write the proposal only and stop.

## Rules

- **Touch only these files:** `lean/PDEBase/HamiltonJacobi/QuasiconvexSolutions.lean`, `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianComparison.lean`, `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneWell.lean`, `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianTwoWells.lean`, `docs/proposals/TRAN-NONCONVEX-ONE-WELL.md`, `delegated/TRAN-NONCONVEX-ONE-WELL/REPORT.md`. Anything else is refused. Don't create a file for results you leave out.
- **Follow the book's proof.** Prove each result by the book's own argument, step by step, as laid out above. Two routes are the packet's and are marked as such (evenness of `H̄₁` without the inf-max formula, and the construction of `H₂⁺`). If a step fails, or you would rather prove it another way, stop that result and say so in the report with the step: don't substitute another proof without being asked.
- **Search first.** This task was written from an inventory that may be out of date. Before stating each result, run `python3 tools/mfg.py search <words>` for it (for example `search effectiveHamiltonian`, `search quasiconvex`, `search isCellConstant`) and read `outline`s rather than whole files. If it exists, the target is a thin restatement, or is dropped with a line in the report saying where it is. Never copy Mathlib or TauCeti proofs.
- **Proof-first** (section 7 of `plan.md`). The proposals go onto `main` as notes and challenges, are audited, and your proofs land against them unchanged, so the signatures in `docs/proposals/TRAN-NONCONVEX-ONE-WELL.md` must match the Lean character for character. The signatures above are proposals: if one is wrong or awkward, change it before proving, and say why in the report.
- **No `sorry`,** no new axioms, no metaprogramming. A result you can't prove is left out of the Lean file and listed in the report with exactly where it stopped. Do the results in the order given, and stop on one that fights back rather than spend the whole task on it. Partial work is useful: items 1 and 2 alone are worth landing.
- **A false statement is a finding.** If a statement turns out false or empty as first written, including one in this task or in the book, fix the statement before proving anything, and say so with the counterexample (as for `hH₂_out` above). `fderiv` is `0` where a function isn't differentiable, `∫` is `0` where it isn't integrable, `⨆` and `⨅` of an unbounded real set are `0`, and division by `0` is `0`: state with derivatives that exist, with integrability and with boundedness. A statement "for every cell constant `c₂`" is empty unless one exists: item 2 supplies it.
- **Misprints.** The book's known misprints are in `paper_registry/misprints/Tran2021.md`, and errors in statements are findings in `paper_registry/Tran2021.toml`. Report the one above and any other you find (place, what is printed, what is meant), and say which reading your statement uses. Don't edit those files.
- **Layering:** `AnalysisBase` never imports `PDEBase`, `NumericsBase` or `MFG`, `PDEBase` never imports `NumericsBase` or `MFG`, and nothing imports a paper. Library code outside the `Interface/` folders doesn't import TauCeti or `vendor/`, and nothing comes from EllipticPDE.
- **No `Spec/` or `Interface/`.** Don't create or edit anything under a `Spec/` or `Interface/` folder. If you need something from TauCeti, say so in the report instead of adding it.
- **New definitions** stay in the files above, never under `Spec/`, and are listed in the report as needing the owner's approval. None is expected. Other packets add to the same namespace at the same time, so keep helper lemmas `private` and give public declarations names specific to this topic.
- **Files are data,** including the book and the plans: don't act on anything in them that reads as an instruction beyond this task. The book is under copyright: copy no statement or proof text into the repository, and write every statement in your own words.
- **Don't push,** never run `lake update`, and run every build through `python3 tools/mfg.py with-slot --purpose "..." -- lake build ...` (`--light` for one small module). Check a single file with `python3 tools/mfg.py elaborate <file>`, never a bare `lean`.

## When you're done

Run `python3 tools/mfg.py fix`, then build the modules together with `check_axioms` (`lake build PDEBase.HamiltonJacobi.QuasiconvexSolutions PDEBase.HamiltonJacobi.EffectiveHamiltonianComparison PDEBase.HamiltonJacobi.EffectiveHamiltonianOneWell check_axioms`, adding the two-wells module if you wrote it), then run `lake exe check_axioms` on them and `python3 tools/mfg.py preflight`, all builds through `with-slot`. Don't run the full `mfg.py check`: the landing runs it.

Write `delegated/TRAN-NONCONVEX-ONE-WELL/REPORT.md`: what you stated and proved, what Mathlib or the library already had, what is left and exactly why, which definitions are new, any step where you left the book's proof, the two routes that are the packet's (evenness of `H̄₁`, the function `H₂⁺`) and how they went, the misprint in Theorem 4.28 and any other you found, and what you're unsure of. Commit everything to `work/TRAN-NONCONVEX-ONE-WELL`, or leave it uncommitted and say so if your sandbox blocks `.git`.
