# Changes to `Spec/`, `Interface/` and challenges

Every edit to an existing `Spec/` or `Interface/` file or challenge is logged here with its reason. Each entry may change what a theorem means, so a person reads this file regularly.

## 31 October 2026: `lean/AnalysisBase/Spec/Lp/Tails.lean`, docstring only

The docstring of `HasUniformLpTails` said that at `p = 0` every family satisfies the condition. That's false: Mathlib's `eLpNorm` is `∞` on a function that isn't almost everywhere strongly measurable, at every exponent. The Codex audit found this. The definition itself is unchanged, and the docstring and the note now describe it correctly.

## 1 November 2026: `Challenges/AnalysisBase/Lp/Lyapunov.lean`, statement widened

All three exponents may now be `∞`, and the exponent relation is stated in `ℝ≥0∞`. The earlier statement excluded `∞`, so it couldn't give $\Vert f \Vert_p \le \Vert f \Vert_1^{1/p} \Vert f \Vert_\infty^{1-1/p}$, which a scratch Lean file now derives from the new statement. No proof existed and the earlier statement hadn't passed audit, so one theorem replaces it rather than adding a second. It needs a new audit.

## 1 November 2026: `Challenges/AnalysisBase/Lp/Young.lean`, generalized

The main theorem moved from `ℝ^d` to an abelian group with an invariant σ-finite measure, because the proof uses only that invariance, and the torus needs the same bound. The Euclidean statement stays, as `young_convolution_euclidean`. A scratch Lean file checks that the general form gives it, and that `volume` on `UnitAddTorus (Fin d)` satisfies the hypotheses. No proof existed, and neither statement has passed audit.

## 2 November 2026: `lean/Papers/FerreiraGomesUcer2025/Spec/Hamiltonian.lean`, docstring only

The author decided that "measurable" means Borel in these statements, with the Lebesgue case proved later as a corollary (task FGU-LEBESGUE-COROLLARY). The module docstring now says so. No definition changed.

## 2 November 2026: `lean/AnalysisBase/Spec/Monotone/Basic.lean`, docstring only

The module docstring said that values of an operator outside `D` never matter. The Codex audit showed that this is false for hemicontinuity on a nonconvex `D`, with a counterexample on `D = {0, 1}`. The docstring now says so. No definition changed.

## 3 November 2026: `Challenges/AnalysisBase/Lp/Nemytskii.lean`, hypotheses removed

The Codex audit found the finite-dimension hypothesis on `E` unneeded and more restrictive than the source, Ekeland and Temam's Proposition IV.1.1. It's removed, with `NormedSpace ℝ E`, so `E` is any normed group. Antigravity's proof compiles unchanged without them. The theorems are strictly stronger.

## 3 November 2026: `lean/AnalysisBase/Spec/Convex/Basic.lean`, `infConvolution`

The Codex audit found that Lean's addition on `EReal` gives `(+∞) + (-∞) = -∞`, while Ekeland and Temam use `+∞`, so with `f ≡ -∞` and `g ≡ +∞` the definition disagreed with the source. It now uses the source's convention explicitly. The definition hadn't been approved, and nothing proved uses it.

## 3 November 2026: `Challenges/AnalysisBase/FunctionalAnalysis/WeakClosure.lean`, `le_liminf_of_weakly_tendsto_of_convexOn` generalized

The Codex audit found the target restricted to real-valued functions, while its source, Brezis's Corollary 3.9, covers functions into `(-∞, +∞]`, such as indicators of convex sets. It now takes `φ : E → EReal` with `-∞` excluded, convexity of the real values on the domain as in the convex chapter, and lower semicontinuity into `EReal`. The theorem is strictly stronger. Codex's proof of the real-valued form, on `work/WEAK-CLOSURE`, hadn't landed.

## 3 November 2026: torus, cylinder and BV definitions, decisions D1–D4

Decisions D1–D4 in `pending_decisions.md` adopt the hybrid torus, its weak-gradient
Sobolev graph, the cylinder weak-derivative graph, and the Evans–Gariepy BV definition.
Later challenges can import only `Spec/` and `Interface/`, so their semantic prerequisites
now live in `Spec/Domains/Torus.lean`, `Spec/Sobolev/Torus.lean`,
`Spec/Sobolev/Cylinder.lean` and `Spec/BoundedVariation/Basic.lean`.
The existing torus and cylinder names and meanings are preserved. The cylinder graph's
local functionals are definitionally equal to the existing named residuals; only the
boundedness facts necessary to elaborate that definition accompany it into `Spec/`.
`Interface/Domains.lean` re-exports the proved torus prerequisites, and
`Interface/Sobolev.lean` re-exports the existing graph characterizations and instances,
with acyclic imports. Supporting cell maps, test derivatives, graph ambient types and
coordinate projections belong to their primary definition notes.

BV uses the compiled candidate definitions from `docs/BV_PLAN.md` §2.1, checked against
Evans–Gariepy, revised 2015 edition, Definition 5.1 on printed p.194 (PDF p.210), and
Theorem 5.1 on pp.194–195. Tests are C¹ with compact support contained in the domain;
`MemBV` includes L¹ integrability and finite isotropic variation, and `HasBVGradient`
requires finite vector-measure variation and zero variation off the domain. Openness is
an explicit hypothesis of uses on open sets, as in the candidate definitions, rather than
a conjunct in either predicate. Zero and constant examples verify non-vacuity.

The notes are authored definitions awaiting the normal independent audit and owner
review; this entry records no approval. L1 traces, representatives and terminal subspaces,
L2 anisotropic BV, and L3 nonperiodic box applications remain deferred. No challenge or
stationary-solution definition is changed.

## 4 November 2026: FGU periodic weak derivative and solution definitions

Task `FGU-AUDIT-FIX` corrects the specification against the revised manuscript with SHA256 `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`. The comparisons below are the unchanged records in `reviews/` dated 3 November. These changes require a new audit; no passing audit or human approval is claimed.

- `lean/Papers/FerreiraGomesUcer2025/Spec/Periodic.lean`, `HasWeakDerivPer`: add `MemLp f 1` alongside the derivative's `MemLp g 1`. The source Sobolev domain has both; smooth periodic tests then give finite products on the cube. This closes the standalone junk-integral case described in `FGU-Weak-Partial-Derivative.comparison.md`. Its original PASS was conditional on an externally supplied integrable function. The other four definition bodies are unchanged; the module and notes now acknowledge the adopted torus model rather than an undecided trial.
- `lean/Papers/FerreiraGomesUcer2025/Spec/Solutions.lean`, `IsStrongSolutionTransport`: add density integrability. Together with the existing flux integrability this makes every smooth-test integral finite and blocks the nonintegrable-density example in `FGU-Strong-Transport-Condition.comparison.md`. Its original PASS was on the external source domain.
- `IsStrongSolution`: include `m,u ∈ L¹`, nonnegative density and the genuine periodic weak derivatives of `u`. These are the candidate conditions of `def:strong`, previously external to the two-equation predicate. This answers the spurious-gradient caveat in `FGU-Strong-Solution.comparison.md` and the delegated task. `IsStrongSolutionHJB` itself is unchanged: `FGU-Strong-HJB-Condition.comparison.md` correctly passed this factored equation predicate. The surrounding theorem hypotheses still identify the Hamiltonian and flux extensions through (H1)--(H3).
- `IsWeakSolutionTestPair`: replace the global pointwise positive lower bound by an almost-everywhere lower bound on the cube, matching `ess inf μ > 0`. This answers the null-set counterexample in `FGU-Weak-Test-Pair.comparison.md` and restores representative invariance without discarding a source test class.
- `IsWeakSolution`: include the same candidate integrability, nonnegativity and genuine weak-gradient conditions, and require the complete variational integrand to be integrable for every admissible test, conjoined with its inequality. This answers `FGU-Weak-Solution.comparison.md`: a nonintegrable test cannot pass through a fallback integral of zero. Integrability is not a test restriction or a new theorem hypothesis. The weak-growth theorem's existing data and concluding exponents imply it by compact-range bounds and Hölder. The note records the source's unresolved finite-versus-extended-integral convention for the general merely measurable-data definition.

## 4 November 2026: FGU main targets and weak-growth interpretation

- `Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean`: remove `[Fact (0 < d)]` from all three targets, answering `FGU-Theorem-Simple-Power-Growth.comparison.md`, `FGU-Theorem-Congestion-Growth.comparison.md` and `FGU-Theorem-Weak-Growth.comparison.md`. All natural dimensions are now included. On the zero-dimensional singleton, `m=1`, the empty gradient and `u=V-H(x,0,1)` give the strong solution, and the weak inequality reduces to monotonicity. Thus the endpoint is valid regardless of the paper's unspecified natural-number convention. No analytical hypothesis is added, and no conclusion is removed. Their definition closures now include the corrected solution/test predicates above. The stronger density and gradient exponents remain explicit. The target names and JSON manifest are unchanged.
- `lean/Papers/FerreiraGomesUcer2025/Spec/Hamiltonian.lean`, docstrings only: document why `HypothesisWeakGrowth` retains one continuous majorant uniform in `x`. The FAIL verdict in `FGU-Weak-Growth-Assumption.comparison.md`, repeated in the weak theorem comparison, is disputed: the active proof of `thm:main-weak.power.growth` (source line 1963) uses `eq:assH.DpH.upper.weak` to deduce essential boundedness of the gradient evaluated on every bounded positive-mass test. A separate bound for each `x` cannot justify that step. The formal body is unchanged; the note records this interpretation and the remaining author clarification, not an author ruling. All other Hamiltonian definitions retain the comparisons' PASS verdicts.

The corresponding notes describe the repaired predicates and retained representation choices. Both pilot modules remain unchanged because no proof adjustment is required. The earlier Borel-measurability ruling and the coordinate-norm convention are retained.

## 10 November 2026: the FerreiraGomesUcer2025 `Spec/` and challenge, moved unchanged

`lean/Papers/FerreiraGomesUcer2025/` and `Challenges/Papers/FerreiraGomesUcer2025/` moved into the paper's own package, `examples/FerreiraGomesUcer2025/`, under the same two folders ("Paper packages" in section 2 of `plan.md`). No file's content changed, and module names are the same, so no statement, definition or fingerprint changes.

## 11 November 2026: the FerreiraGomesUcer2025 challenge replaced by the Palomar submission's

Decided by the owner on 11 November 2026. The paper was submitted to the Palomar Registry from `https://github.com/dlcvag/StationaryMFG-Palomar`, with a simplified standalone challenge and all three theorems proved. That challenge is now this project's statement of the paper, verbatim.

- `examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean` is replaced by that repository's `Challenge.lean` at commit `d38766829295cde776d07331393a2d54bd20e3e5`, byte for byte (SHA-256 `fcd028658b3197948b837d4479597455589fc922823beb72eeef9b984e0f32f5`). It imports Mathlib only and states its own definitions, in the namespace `StationaryMFGChallenge`. Its configuration names the three new targets.
- `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Periodic.lean`, `Hamiltonian.lean` and `Solutions.lean` are removed. `Spec/Definitions.lean` replaces them: the same definitions as the challenge, copied without the module-system header and the theorems, for the proofs to use.
- What changes in meaning, against the entries of 4 November above:
  - the three targets assume positive dimension again, `[Fact (0 < d)]`;
  - `HasWeakDerivPer` asks integrability of the derivative only, and no longer of the function;
  - `IsStrongSolution` is the two equations alone, and its transport condition asks integrability of the flux only; the regularity, nonnegativity and weak gradient are in the new `SolutionRegularity` and `HasSobolevGradient`;
  - `IsWeakSolution` is the integral inequality alone, with no integrability clause;
  - a weak test density is bounded below by a positive constant at every point, not almost everywhere;
  - the constants of each growth assumption, with their ranges, are fields of its structure, and the regularity (H1) appears once, in `HypothesisMonotone`;
  - the limiting flux is `ContinuousFluxExtension`, and the pairing is Mathlib's `dotProduct`.
  The submission answers the integrability questions of 3 and 4 November by proving integrability separately, in its `Integrability.lean`, and its `formalization.yaml` lists these as divergences from the paper. Those proofs aren't built or checked in this project yet. The registry record's findings `FGU-WEAK-INTEGRABILITY`, `FGU-WEAK-DERIVATIVE-DOMAIN`, `FGU-DIMENSION` and `FGU-TEST-PAIR-REPRESENTATIVE` record them.
- `PilotPort.lean` and `PilotReprove.lean` are removed from the package, since they were written against the removed definitions. `docs/PORT_PILOT.md` keeps their measurements, and the files are in the history before this change.
- The 22 notes of the paper are rewritten for the new definitions, and two are added, `FGU-Sobolev-Gradient` and `FGU-Solution-Regularity`. Every earlier audit of these notes is out of date, and none has an approval. This entry records no approval.
- Tools and rules: a paper's challenge now imports no module of the project, not even its own `Spec/`; `scoped` notation is allowed in a paper's package; and section 2 of `plan.md` gains "The form of a paper's challenge", which later papers follow.

## 11 November 2026: the FerreiraGomesUcer2025 weak solution requires integrability again

The owner changed the submission's challenge to answer the junk-value question, and asked for the change here. `examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean` is now `Challenge.lean` of the submission at commit `580ce02763777271b9c7b9b83fbd15f2e8402ce3`, byte for byte (SHA-256 `9e38007d2e1a6e90fc84cb381b4b366ff98d5c9bf15bc73622b6b71435dd05d5`), and `Spec/Definitions.lean` is copied from it again. The commit was read from the owner's local copy of that repository; GitHub's head was still `d387668`.

- `IsWeakSolution` now requires, for every admissible test pair, that the variational integrand is integrable on the cube, together with the nonnegative integral. No other definition and no theorem changed.
- The notes `FGU-Weak-Solution`, `FGU-Theorem-Weak-Growth` and `FGU-Unit-Cube` say so, and the registry's finding `FGU-WEAK-INTEGRABILITY` now concerns the transport identity only. In section 2 of `plan.md`, the rule on integrals in "The form of a paper's challenge" becomes "No vacuous integrals".
- This entry records no approval. The notes changed need a new audit.

## 17 November 2026: a GomesRicciardi2026 weak solution has `u(T) ≤ u_T`, not `u(T) = u_T`

Decided by the owner on 17 November 2026: "Let's state Gomes–Ricciardi the way Gomes–Üçer is stated."

- In `examples/GomesRicciardi2026/Challenges/Papers/GomesRicciardi2026/MainTheorems.lean` and its copy `examples/GomesRicciardi2026/lean/Papers/GomesRicciardi2026/Spec/Definitions.lean`, the field `terminal_trace : ∀ᵐ x, uEnd x = uT x` of `IsWeakSolution` becomes `terminal_le : ∀ᵐ x, uEnd x ≤ uT x`, and the docstring of `hj_sub` says so. No other definition and neither theorem statement changed.
- Reason. The paper's Definition `defmfg` (779–818) asks `u(T) = u_T` in the sense of traces, and `cor:strong_grad` (2012) claims it for the minimizer of the relaxed problem. The printed argument (2028–2036) passes to the limit `∫ φ dvⁿ_t → ∫ φ dv_t` against a test that does not vanish at `t = T`. The measures `vⁿ_t` converge on the closed cylinder and the limit may charge `{t = T}`; since `vⁿ_t` is bounded below, that mass is nonnegative, so only `v(T) ≤ u_T` follows. This is the terminal condition of `GomesUcer2026` (`terminal_le` in its `IsMFGSolution`). The subsolution inequality `hj_sub`, tested against functions that do not vanish at `t = T`, already carries the datum `u_T`, and the energy identity `energy_eq` pairs `m(T)` with `u_T`, so neither changes.
- Consequence. `thm_mainalt_existence` is now proved with the challenge's signature (the hypothesis `TerminalTraceAttained` and its definition are removed), and `thm_mainalt_uniqueness` is proved for the weaker notion with no change to its proof beyond one line: the relaxed class `𝒦` already asked `v(T) ≤ u_T`. This departs from the paper's printed Definition and is a point to raise with the authors.
- This entry records no approval. `docs/proposals/GR-SUMMARY.md` carries a note; the draft `docs/drafts/GomesRicciardi2026/MainTheoremsSmooth.lean` is changed in the same way.

## 17 November 2026: the GomesRicciardi2026 terminal condition is `u(T) = u_T` again

Decided by the owner on 17 November 2026, after reading how the two papers this one builds on state the condition: "Let's try to prove the inequality using the barrier method."

- The change of the previous entry is undone: `IsWeakSolution` has `terminal_trace : ∀ᵐ x, uEnd x = uT x` again, in the challenge and in its `Spec/` copy, which are byte for byte what they were before that entry. The definition is the paper's Definition `defmfg` (779–818).
- Reason. P. Cardaliaguet, *Weak solutions for first order mean field games with local coupling* (2015), asks the equality in the relaxed class and proves it for the minimizer by a two-sided barrier (Proposition 3.4, inequality (25)). P. Cardaliaguet and P. J. Graber, *Mean field games systems of first order* (2015), ask only `φ(T) ≤ φ_T` because their coupling may be unbounded below, and remark (3.7) that the equality holds when it is bounded below. Here `f ≥ −C` (`hp`, item 3), so the barrier applies: if `(v, α)` is a minimizer of the relaxed problem with `α ≥ f(·,0) ≥ −C`, then `max(v, u_T − K(T − t))`, with `K ≥ sup H(x, ∇u_T) + C`, is again a minimizer, and its terminal trace is `u_T`. This is `exists_relaxed_minimizer_terminal_eq` (`TerminalBarrierMin.lean`).
- Consequence. `thm_mainalt_existence` and `thm_mainalt_uniqueness` are both proved with the challenge's signatures. The paper's Definition stands; what needs correcting in the paper is the argument at 2028–2036 (and the claim at 2012 that every minimizer attains `u_T`, of which only "some minimizer" is proved).
- This entry records no approval.

## 18 November 2026: new Laplace and potential interface modules in `lean/PDEBase/Interface/`

Task `LAPLACE-TAUCETI-INTERFACE` (2026-11-18) adds two new interface files in `PDEBase.Elliptic`
so downstream elliptic modules and challenges can reach the pinned Mathlib and TauCeti harmonic and
potential-theory results without importing `TauCeti` directly (section 14 of `plan.md`):

- `lean/PDEBase/Interface/Harmonic.lean`: thin restatements for Evans, *Partial Differential
  Equations*, 2nd ed., Section 2.2 — spherical and solid-ball mean-value formulas, the ball
  mean-value converse, boundary attainment and the strong maximum principle for harmonic functions,
  Dirichlet uniqueness for Poisson's equation on compact sets, planar Liouville's theorem (from
  Mathlib), and Harnack's inequality.
- `lean/PDEBase/Interface/Potential.lean`: `abbrev` re-exports of TauCeti's Euclidean (`n ≥ 3`) and
  planar (`ℂ`) Newtonian kernels and the half-space and unit-ball Poisson kernels and integrals,
  together with thin restatements of harmonicity off the pole, `C^k` regularity and `-Δ(Φ ⋆ f) = f`
  for compactly supported `C²` sources, and harmonicity and boundary limits of the half-space and
  unit-ball Poisson integrals.

No existing `Spec/`, `Interface/` or challenge declaration is modified. The six new `abbrev`
definitions in `Potential.lean` and all proposed statement notes await independent audit and owner
approval; this entry records no approval.

### 2026-11-20 — New TauCeti interface for whole-space and open-set Sobolev spaces

- **Task:** `TAUCETI-SOBOLEV-WHOLE-SPACE-INTERFACE`
- **File added:** `lean/AnalysisBase/Interface/SobolevWholeSpace.lean`
- **Reason:** Expose TauCeti's open-set and whole-space Sobolev spaces (`W1p`, `w1p0Submodule`,
  `W1p0`, `Wkp`), global Hölder space (`HolderSpace`), and Chapter 5 Sobolev theorems from Evans
  (*Partial Differential Equations*, 2nd ed., §5.3 Theorem 2 and §5.6 Theorems 1, 3, 5, and 6) in
  `AnalysisBase.Sobolev` through the thin interface layer of section 14 of `plan.md`, without
  importing TauCeti directly in library modules or challenges.

No existing `Spec/`, `Interface/` or challenge declaration is modified. The new `abbrev` definitions
(`W1p`, `w1p0Submodule`, `W1p0`, `Wkp`, `HolderSpace`, `w1p0_sobolevEmbeddingL`, `morreyEmbedding`,
`wkp_toZeroAtInfty`) and all proposed statement notes await independent audit and owner approval;
this entry records no approval.

### 2026-11-22 — New TauCeti interface for boundary-oriented Sobolev results

- **Task:** `TAUCETI-SOBOLEV-BOUNDARY-INTERFACE`
- **File added:** `lean/AnalysisBase/Interface/SobolevBoundary.lean`
- **Reason:** Expose, in `AnalysisBase.Sobolev` and through the thin interface layer of section 14 of
  `plan.md`, what the pinned TauCeti proves about `W^{1,p}(Ω)` on open sets that bears on Sobolev
  theory on Lipschitz domains: truncation `(u - k)⁺` and composition, restriction, zero extension
  and smooth cut-offs, `L¹` and `L²` traces on half-spaces and on regions above Lipschitz graphs
  with their kernels, Poincaré inequalities with mean and De Giorgi's isoperimetric inequality on
  convex sets, interior Hölder estimates, changes of variables, the distributional Laplacian of
  `W^{2,p}` functions and Rellich–Kondrachov on `W_0^{1,p}`. The file reuses `W1p`,
  `w1p0Submodule`, `W1p0` and `Wkp` from `SobolevWholeSpace.lean`.

No existing `Spec/`, `Interface/` or challenge declaration is modified. The 18 new `abbrev`
definitions (`normalHalfSpace`, `normalEpigraph`, `w1p_contDiffComp`, `w1p_posPartAboveOfMemLp`,
`w1p_posPartAbove`, `w1p_restrictL`, `w1p0_extendByZeroL`, `w1p_contDiffSMul`, `w1p_localizeL`,
`w1p_hyperplaneTrace`, `w1p_extendByReflectionL`, `w1p_halfSpaceTrace`, `w1p_halfSpaceTraceOne`,
`w1p_normalEpigraphEquivL`, `w1p_normalEpigraphTrace`, `w1p_normalEpigraphExtensionL`,
`w1p_compMeasurePreservingL`, `w1p_compL`) and all proposed statement notes await independent audit
and owner approval; this entry records no approval.

## 23 November 2026: definitions stated by 25 contract packets, moved unchanged into `Spec/`

- **Reason:** owner approved moving the definitions stated by the contract packets into Spec,
  23 November 2026. Each definition below is cited by a definition note, or appears in a theorem
  statement, of the contract packets merged on `refactor/spec-move-contracts`, and the coherence
  gate requires such a definition to be in a `Spec/` or `Interface/` module.
- **What moved:** each declaration keeps its full name, namespace, body and docstring; only its
  module changed. The original module imports the new `Spec/` module, and every lemma and proof
  stays where it was. No challenge statement changed, and no hypothesis or definition changed.
- **New modules and their declarations:**
  - `lean/AnalysisBase/Spec/Convex/Lagrangian.lean`: `AnalysisBase.Convex.lagrangian` (from
    `Convex/Lagrangian.lean`), `AnalysisBase.Convex.lagrangianPerturbation` (from
    `Convex/PerturbationLagrangian.lean`).
  - `lean/AnalysisBase/Spec/Domains/CubeTorus.lean`: `AnalysisBase.Domains.cubeToTorus`.
  - `lean/AnalysisBase/Spec/FunctionalAnalysis/UnboundedAdjoint.lean`:
    `AnalysisBase.FunctionalAnalysis.banachAdjoint`, with the seven private lemmas its domain
    and linearity proofs need (two of them, `strongDual_eq_of_dense` and
    `banachAdjointExtend_apply`, are also kept as private copies in the original module, whose
    later proofs use them).
  - `lean/AnalysisBase/Spec/FunctionalAnalysis/ComplexConjugate.lean`:
    `AnalysisBase.FunctionalAnalysis.complexConjugate`.
  - `lean/AnalysisBase/Spec/FunctionalAnalysis/NumericalRange.lean`:
    `AnalysisBase.FunctionalAnalysis.numericalRange`.
  - `lean/AnalysisBase/Spec/FunctionalAnalysis/HilbertSchmidtKernel.lean`:
    `AnalysisBase.FunctionalAnalysis.hilbertSchmidtOperator` and the linear map it is built from,
    `hilbertSchmidtLinearMap`, with the lemmas that definition needs in order to elaborate
    (`l2_norm_sq_eq_integral_norm_sq`, `memLp_two_conj`, `section_integrable_and_inner`,
    `kernel_slice_memLp_ae`, `kernel_output_memLp_and_bound`, `hilbertSchmidtLinearMap_bound`).
    These seven were private and are now public under the same names, since later proofs in the
    original module use them; their statements and proofs are unchanged.
  - `lean/AnalysisBase/Spec/Lp/Approximate.lean`: `AnalysisBase.Lp.HasApproxLimit`,
    `ApproxContinuousAt`, `HasApproxFDerivAt`, `ApproxDifferentiableAt`.
  - `lean/AnalysisBase/Spec/BoundedVariation/MeasureTheoreticBoundary.lean`:
    `AnalysisBase.BoundedVariation.measureTheoreticInterior`, `measureTheoreticExterior`,
    `measureTheoreticBoundary`.
  - `lean/AnalysisBase/Spec/Monotone/Linear.lean`: `AnalysisBase.Monotone.IsMonotoneLinear`,
    `IsMaximalMonotoneLinear`, `monotoneResolvent`, `yosidaApprox`.
  - `lean/AnalysisBase/Spec/Sobolev/Interval.lean`: `AnalysisBase.Sobolev.Interval.C1Test` (with
    its `CoeFun` instance and three private lemmas on it, also kept as private copies in the
    original module), `testPairing`, `Ambient`, `weakDerivGraph`, `W1p` (from
    `Sobolev/IntervalBanach.lean`), and `AnalysisBase.Sobolev.IntervalJet` (from
    `Sobolev/IntervalDual.lean`).
  - `lean/AnalysisBase/Spec/TimeSpaces/Semigroup.lean`: `AnalysisBase.TimeSpaces.IsC0Semigroup`,
    `IsContractionSemigroup`, `semigroupGenerator` (from `TimeSpaces/ContractionSemigroup.lean`),
    `unboundedResolventSet` (from `TimeSpaces/SemigroupGenerator.lean`).
  - `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`:
    `PDEBase.HamiltonJacobi.IsViscositySubsolution`, `IsViscositySupersolution`,
    `IsViscositySolution`.
  - `lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean`: `PDEBase.HamiltonJacobi.hopfLaxInf`,
    `hopfLax`, `Superlinear`.
  - `lean/PDEBase/Spec/Hyperbolic/ConservationLaw.lean`: `PDEBase.Hyperbolic.IsIntegralSolution`,
    `SatisfiesEntropyCondition`, `riemannInit`, `riemannShock`, `fluxDerivInv`,
    `riemannRarefaction`.
  - `lean/PDEBase/Spec/Hyperbolic/Wave.lean`: `PDEBase.Hyperbolic.waveDuhamel`, `waveHalfLine`,
    `waveDx`, `waveDt`.
  - `lean/PDEBase/Spec/Parabolic/Heat.lean`: `PDEBase.Parabolic.heatKernel`, `heatCauchy`,
    `heatDuhamel`.
  - `lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean`:
    `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution`.
  - `lean/NumericsBase/Spec/FiniteElements/Mesh.lean`: `NumericsBase.FiniteElements.euclideanNorm`,
    `simplexHull`, `shift`, `Mesh`, `Mesh.cell`, `Mesh.diam`, `Mesh.size`, `Mesh.IsShapeRegular`
    (the whole of `FiniteElements/Mesh.lean`, which now only re-exports it).
  - `lean/MFG/Spec/FiniteState/Basic.lean`: `MFG.FiniteState.ProbSimplex`, `stateDiff`,
    `IsMarkovRateMatrix`, `IsMarkovKernel`, `IsKolmogorovSolution`, `IsFiniteStateMFGSolution`,
    `IsStationaryErgodicMFGSolution`, `IsStationaryDiscountedMFGSolution`,
    `IsDiscreteTimeMFGSolution`, `IsLasryLionsMonotoneOn`, `IsStrictlyLasryLionsMonotoneOn` (the
    whole of `FiniteState/Basic.lean`, which now only re-exports it).
  - `lean/MFG/Spec/Uniqueness/Basic.lean`: `MFG.Uniqueness.IsLasryLionsMonotone`,
    `spatialLaplacian` (from `Uniqueness/LasryLionsMonotone.lean`), `spatialGrad` (from
    `Uniqueness/StationaryDensity.lean`).
  - `lean/MFG/Spec/Potential/Basic.lean`: `MFG.Potential.perspective`, `halfLineExtend`,
    `hamiltonianLagrangian` (from `Potential/Defect.lean`), `c1SpaceGrad`, `smoothTorusGrad`,
    `smoothTorusLaplacian` (from `Potential/ClassicalOptimality.lean`).
- **Notes:** new definition notes for the moved declarations that had none
  (`Lagrangian-Of-Perturbed-Problem`, `Numerical-Range`, `Has-Approx-Limit`, `Hopf-Lax-Function`,
  `Superlinear-Growth`, `Wave-Space-Time-Partial-Derivatives`, `Heat-Kernel`,
  `Heat-Classical-Solution-Interval`, `Potential-Perspective-Functional`, `Half-Line-Extension`,
  `Hamiltonian-Lagrangian`, `Cylinder-Test-Spatial-Gradient`,
  `Smooth-Torus-Test-Gradient-And-Laplacian`), and constructors, fields and helpers added to the
  `lean` lists of the packets' notes that cover their structures.

No existing `Spec/`, `Interface/` or challenge declaration is modified. The moved definitions and
all the notes, including the new ones, await independent audit and owner approval; this entry
records no approval of the notes.
## 20 November 2026: new Dirichlet-problem interface module in `lean/PDEBase/Interface/`

Task `TAUCETI-DIRICHLET-PROBLEM-INTERFACE` (2026-11-20) adds `lean/PDEBase/Interface/DirichletProblem.lean`
in `PDEBase.Elliptic` so downstream elliptic modules and challenges can reach the pinned TauCeti
weak Dirichlet-problem existence, energy-estimate, and Fredholm-alternative results without
importing `TauCeti` directly (section 14 of `plan.md`):

- `abbrev` re-exports of TauCeti's `UniformlyEllipticOn`, `energyIntegrand`, `energyFormH1`,
  `energyFormH1L0`, `IsWeakSolutionDirichlet`, and `dirichletMassOperator`.
- Thin restatements for Evans, *Partial Differential Equations*, 2nd ed., Section 6.2 — upper and
  Gårding energy estimates (Theorem 2, p. 318), Lax–Milgram existence for coercive and mass-floor
  divergence-form operators (Theorem 3, p. 319), the Fredholm alternative dichotomy and finite
  dimensionality of the kernel for mass-shifted operators on bounded domains (Theorem 4, p. 321,
  partial), and the coercive a priori `H¹` bound (Theorem 6, p. 324, coercive case).

No existing `Spec/`, `Interface/` or challenge declaration is modified. The six new `abbrev`
definitions and all proposed statement notes await independent audit and owner approval; this entry
## 20 November 2026: new strong maximum principle and Hopf lemma interface in `lean/PDEBase/Interface/`

Task `TAUCETI-STRONG-MAXIMUM-INTERFACE` (2026-11-20) adds `lean/PDEBase/Interface/StrongMaximum.lean`
in `PDEBase.Elliptic` so downstream elliptic modules and challenges can reach TauCeti's Hopf
boundary-point lemma and strong maximum/minimum principles without importing `TauCeti` directly
(section 14 of `plan.md`):

- Thin restatements for Evans, *Partial Differential Equations*, 2nd ed., Section 6.4.2 — Hopf's
  lemma on a ball for `-Δ - b · ∇ + c` and for subharmonic functions (Lemma, p. 347, Laplacian
  principal part), the strong maximum principle for `C²` subharmonic functions (Theorem 3, p. 349,
  Laplacian case), the strong maximum and minimum principles for `-Δ - b · ∇ + c` with locally
  bounded drift and `c ≥ 0` (Theorem 4, p. 350, Laplacian case), and the weak divergence-form
  strong maximum and minimum principles for measurable uniformly elliptic `a` with `b = 0, c = 0`.

No existing `Spec/`, `Interface/` or challenge declaration is modified, and no new definitions are
introduced. All proposed statement notes await independent audit and owner approval; this entry
records no approval.

## 24 November 2026: Lipschitz boundary definitions move to `Spec/`, and boundary inequalities in the Sobolev sense

Task `LIPSCHITZ-SOBOLEV-EXTENSION` needs challenges about bounded Lipschitz domains, and challenges
may import only `Spec/` and `Interface/`. So the definitions `Ambient`, `ChartSpace`,
`graphRegion`, `LipschitzChart`, `LipschitzChart.Fits`, `HasLipschitzBoundary` and
`HasC1Boundary` move unchanged from `lean/AnalysisBase/Domains/LipschitzBoundary.lean` to the new
`lean/AnalysisBase/Spec/Domains/LipschitzBoundary.lean`, which the former now imports; the theorems
stay where they were. The predicate still awaits the owner's approval (task
`LIPSCHITZ-BOUNDARY-CHARTS`), and its note is `vault/AnalysisBase/Domains/Lipschitz-Boundary.md`.

Task `SOBOLEV-BOUNDARY-INEQUALITY` adds `lean/AnalysisBase/Spec/Sobolev/BoundaryInequality.lean` with
two new definitions, `BoundaryLE` (`u ≤ k` on `∂Ω` in the sense of `W^{1,p}(Ω)`, Gilbarg and
Trudinger §8.1) and `BoundaryLEOn` (the same on a portion `∂Ω ∩ B`, by nonnegative smooth cut-offs
with compact support in `B`), over TauCeti's `W1p` and `w1p0Submodule` through
`AnalysisBase.Interface.SobolevWholeSpace`. No existing `Spec/`, `Interface/` or challenge
declaration changes meaning. New challenges: `Challenges/AnalysisBase/Sobolev/BoundaryInequality`,
`LipschitzExtension`, `LipschitzPoincare` and `ZeroBoundaryParts` (all in
`Challenges/AnalysisBase/Sobolev/`). The definitions and statements await
independent audit; this entry records no approval.

## 25 November 2026: the TauCeti Sobolev interface files move into chapter Sobolev

- `lean/AnalysisBase/Interface/SobolevWholeSpace.lean` moves to
  `lean/AnalysisBase/Interface/Sobolev/WholeSpace.lean`, and
  `lean/AnalysisBase/Interface/SobolevBoundary.lean` to
  `lean/AnalysisBase/Interface/Sobolev/Boundary.lean`. The modules become
  `AnalysisBase.Interface.Sobolev.WholeSpace` and `AnalysisBase.Interface.Sobolev.Boundary`.
- Reason: the coherence check reads a note's chapter from its module's path, and the two old files
  sat outside book chapter Sobolev. The declarations in them that this branch's statements use
  (`AnalysisBase.Sobolev.W1p`, `w1p0Submodule`, `Wkp`, `w1p_restrictL`) need definition notes in
  that chapter, `Sobolev-Spaces-Open-Sets` and `Sobolev-Restriction-Open-Sets`.
- Only the paths and the import lines change, with one module name in a docstring. Every
  declaration name, namespace and statement is unchanged. The four challenges added on 24 November
  2026 (`BoundaryInequality`, `LipschitzExtension`, `LipschitzPoincare`, `ZeroBoundaryParts`) and the
  library files that import these modules have their import lines updated. Nothing else imported
  them.

## 25 November 2026: owner ruling on the setting of the TauCeti Sobolev spaces

Recorded at the owner's instruction, in the owner's words:

> The owner allows Sobolev spaces and statements reached through the TauCeti interface (`AnalysisBase.Sobolev.W1p`, `w1p0Submodule`, `Wkp`, `w1p_restrictL`, and the results on Lipschitz domains stated with them) to be set on any finite-dimensional real inner-product space `E` with any additive Haar measure `μ`, in place of the explicit Euclidean setting that `plan.md`, section 14, asks for. This is an exception to section 14 for these declarations only. Such an `E` is ℝⁿ with some inner product, and `μ` is a constant multiple of Lebesgue measure, so nothing mathematical changes. Auditors may classify `E`, its instances and `μ` as `ruled`, citing this entry.

The notes that use this setting say so in their Fidelity sections and cite this entry:
`Sobolev-Spaces-Open-Sets`, `Sobolev-Restriction-Open-Sets`, `Boundary-Inequality-Sobolev-Sense`,
`Boundary-Inequality-Calculus`, `W1p0-Domination`, `W1p0-Cutoff-Restriction` and
`Zero-Boundary-Integration-By-Parts`.

## 25 November 2026: three boundary-inequality challenges lose the hypothesis `p ≠ ⊤`

In `Challenges/AnalysisBase/Sobolev/BoundaryInequality.lean`, `boundaryLEOn_univ_iff`,
`exists_mem_w1p0Submodule_inf_of_tsupport_subset` and `BoundaryLEOn.restrict` no longer assume
`p ≠ ⊤`. Reason: the Codex audit of 25 November 2026 showed the hypothesis is not needed
(multiplication by a smooth compactly supported function and restriction preserve the closure of
the test functions for every `1 ≤ p ≤ ∞`), and section 7 of `plan.md` asks for the endpoint where
the result holds. The proofs never used it. This strengthens the three statements; no hypothesis is
added and no definition changes.

## 25 November 2026: the portion `B` in `BoundaryLEOn` becomes open

- `AnalysisBase.Sobolev.BoundaryLEOn` in `lean/AnalysisBase/Spec/Sobolev/BoundaryInequality.lean`
  now takes `B : Opens E` instead of `B : Set E`, so `BoundaryLEOn u k B` means `u ≤ k` on the
  relatively open portion `∂Ω ∩ B` of the boundary. The challenge
  `Challenges/AnalysisBase/Sobolev/BoundaryInequality.lean` follows: `B ∩ V` becomes `B ⊓ V`,
  `Set.univ` becomes `⊤`, and the inclusions `B' ⊆ B` and `B ⊆ Omega` become `B' ≤ B` and
  `B ≤ Omega`. No other hypothesis or conclusion changes, and the proofs are the same.
- Reason: the Codex audit of 25 November 2026 showed that with an arbitrary `B` the predicate says
  nothing when `B` has empty interior. A smooth `ζ` with `tsupport ζ ⊆ B` has its support inside the
  interior of `B`, so it is `0`. On Ω = (0,1) with p = 2, u = 1, k = 0 and B = {0}, the old
  predicate held although u has boundary value 1 at 0, while with B = (−1/4, 1/4) it failed. Every
  relatively open part of `∂Ω` is `∂Ω ∩ B` for an open `B`, which is the form local boundary
  estimates use (Gilbarg and Trudinger, §8.10).
- The global `BoundaryLE` is unchanged. Its note says it is Gilbarg and Trudinger's condition for
  bounded Ω or k ≥ 0, and a condition at infinity otherwise.
- Approved by the owner on 25 November 2026.

## 25 November 2026: Morrey's inequality, and the endpoints of the Lipschitz-domain Poincaré and Ehrling inequalities

By the owner's decision of 25 November 2026 to prove the endpoints now, after the Codex audit of
that day objected to the excluded endpoints.

- New challenge `Challenges/AnalysisBase/Sobolev/LipschitzMorrey.lean`:
  `exists_holder_ae_eq_value_of_hasLipschitzBoundary` (Morrey's inequality on a bounded Lipschitz
  domain, `n + 1 < p ≤ ∞`) and `exists_eLpNorm_top_le_of_hasLipschitzBoundary`
  (`W^{1,p}(Ω) ⊆ L^∞(Ω)`, for `n + 1 < p ≤ ∞` and for every `p` in dimension one).
- `Challenges/AnalysisBase/Sobolev/LipschitzPoincare.lean`, strengthened only:
  `exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary`,
  `exists_eLpNorm_le_of_measure_zero_set_of_hasLipschitzBoundary` and
  `exists_enorm_le_of_hasLipschitzBoundary` lose `hp : p ≠ ⊤`, and
  `exists_eLpNorm_le_eps_mul_add_of_hasLipschitzBoundary` loses `hp : p ≠ ⊤` and `hq : q ≠ ⊤`
  (its condition `1 / p < 1 / q + 1 / (n + 1)` already forces `p > n + 1` when `q = ∞`). Two new
  theorems state the endpoint `q = ∞` of the first two, for `p > n + 1` and for every `p` in
  dimension one: `exists_eLpNorm_top_sub_setAverage_le_of_hasLipschitzBoundary` and
  `exists_eLpNorm_top_le_of_measure_zero_set_of_hasLipschitzBoundary`. The two finite-`q` theorems
  keep `hq : q ≠ ⊤`, because with `q = ∞` their condition `1 / p ≤ 1 / q + 1 / (n + 1)` would admit
  `p = n + 1 ≥ 2`, where the inequality is false.
- New challenge `Challenges/AnalysisBase/Sobolev/LipschitzMorreyCompact.lean`:
  `exists_norm_le_eps_mul_add_of_isCompactOperator` (Ehrling's lemma for a compact operator and
  an injective bounded operator) and `exists_isCompactOperator_valueTop_of_hasLipschitzBoundary`
  (`W^{1,p}(Ω) → L^∞(Ω)` is compact for `n + 1 < p ≤ ∞` on a bounded Lipschitz domain), the two
  ingredients of Ehrling's inequality at `q = ∞`.
- No hypothesis is added, no conclusion is weakened, and no definition changes.
- New interface file `lean/AnalysisBase/Interface/Sobolev/Morrey.lean` restates one TauCeti
  result needed for `p = ∞`, `w1p_exists_dist_preciseRepresentative_le` (the local Morrey
  inequality, `n < p ≤ ∞`, upstream `TauCeti.W1p.exists_dist_preciseRepresentative_le` at the pinned
  revision). Nothing
  existing in `Interface/` changes. Morrey's embedding for `n < p < ∞` was already restated in
  `Interface/Sobolev/WholeSpace.lean` (`morreyEmbedding`).

## 26 November 2026: docstrings of the boundary-inequality definitions

The module and definition docstrings of `lean/AnalysisBase/Spec/Sobolev/BoundaryInequality.lean`
now say that `BoundaryLE` and `BoundaryLEOn` read as boundary inequalities only for `p < ∞`, and
that for `p = ∞` they also constrain `u` inside `Ω` (the Codex audit's tent example). Only
docstrings change; no definition, statement or challenge changes.

## 28 November 2026: `Challenges/AnalysisBase/Sobolev/BoxTrace.lean` and `BoxPoincare.lean`, `p = ∞` targets added

Antigravity's audits of `Box-C1-Slice-Holder`, `Box-C1-Face-Trace-Inequality` and `Box-C1-Poincare-Face` objected that each excludes `p = ∞` without a reason, which sections 7 and 14 of `plan.md` ("Endpoints") don't allow. The three estimates hold at `p = ∞`, so each challenge gains a separate endpoint target: `box_c1_slice_holder_top` and `box_c1_face_trace_le_top` in `BoxTrace`, and `box_c1_poincare_face_top` in `BoxPoincare`, with matching `theorem_names` in the two configurations. Their statements are the finite-exponent ones at `p = ⊤`, with `|s - t| ^ (1 - 1/p)`, `ℓ⁻¹ ^ (1/p)` and `ℓ ^ (1 - 1/p)` written as `|s - t|`, `1` and `ℓ`. The existing targets are unchanged, so no existing statement changes meaning. Each new target has its own note and needs its own audits; this entry records no approval.

## 29 November 2026: `Challenges/AnalysisBase/Sobolev/IntervalExtension.lean`, density conclusion strengthened to `C^∞`

The target `interval_sobolev_density` (Brezis, Theorem 8.7, p. 211) concluded `ContDiff ℝ 1 (φ n)`, a weaker conclusion than the source's $C_c^\infty(\mathbb{R})$. A Claude audit of `Interval-Sobolev-Density` objected to it, since no ruling allows a weakened conclusion. The conclusion is now `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ n)`, smoothness of every finite order, written out because the file's `∞` is the `ℝ≥0∞` one. The proof already built `C^∞` convolutions with `ContDiffBump`, so only the stated smoothness changes. Hypotheses are unchanged. This records no approval: the note needs new audits.
## 29 November 2026: `Challenges/AnalysisBase/Sobolev/BoxPoincare.lean`, two more `p = ∞` targets added

Antigravity's audits of `Interval-C1-Poincare` and `Box-C1-Poincare-Wirtinger`, and Claude's of the latter, objected that each excludes `p = ∞` without a reason, as the three box estimates of the 28 November entry did. Both estimates hold at `p = ∞` with the same constants, so the challenge gains two endpoint targets, `interval_c1_poincare_top` and `box_c1_poincare_wirtinger_top`, with matching `theorem_names` in `BoxPoincare.json`. Their statements are the finite-exponent ones at `p = ⊤`. The existing targets are unchanged. Each new target has its own note and needs its own audits; this entry records no approval.

## 29 November 2026: a paper package removed, and a docstring in `lean/NumericsBase/Spec/FiniteElements/Mesh.lean`

A paper package's challenge and its `Spec/` copy are removed with the rest of the package, because the paper is unpublished and `docs/DRAFT_PAPERS.md` says it doesn't belong here. No other challenge imports them. In `Mesh.lean` only the module docstring changes: it no longer names that paper as the source of the definitions, and calls them the standard periodic simplicial mesh definitions. No statement or definition changes, and this entry records no approval.

## 29 November 2026: Chapter 1 of Tran's book, definitions moved into three new `Spec/` modules

Chapter 1 of Tran's *Hamilton–Jacobi Equations* was formalized proof-first, and the owner made it a stretch goal for `v0.1` on 29 November 2026 (`docs/RELEASE_CHECKLIST.md`). Its results need challenges and notes, and a challenge may import only Mathlib, `Spec/` and `Interface/`. So the definitions those statements use are moved, unchanged and under the same names, into new `Spec/` modules. The modules they came from import them; lemmas and proofs stay where they were. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Convex/FrechetDifferentials.lean`: `AnalysisBase.Convex.IsSupergradient` (from `Convex/SemiconcaveSupergradients.lean`), `IsSubgradient`, `frechetSuperdiff`, `frechetSubdiff` (from `Convex/FrechetDifferentials.lean`). One docstring changes: `IsSubgradient` no longer cites a line of the file `IsSupergradient` came from.
- `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean`: `PDEBase.HamiltonJacobi.IsStaticViscositySubsolution`, `IsStaticViscositySupersolution`, `IsStaticViscositySolution` (from `HamiltonJacobi/StaticViscosity.lean`), `IsCoerciveStaticHamiltonian` (from `HamiltonJacobi/StaticLipschitz.lean`).
- `lean/PDEBase/Spec/HamiltonJacobi/Perron.lean`: `PDEBase.HamiltonJacobi.perronSubsolutions`, `perronSupremum` (from `HamiltonJacobi/PerronCauchy.lean`).

Seventeen new challenge files, under `Challenges/AnalysisBase/Convex/` and `Challenges/PDEBase/HamiltonJacobi/`, state the Chapter 1 results. Each statement is copied by a script from the proved declaration, so none can differ from its proof. The definitions and statements await their notes' audits; this entry records no approval.

## 30 November 2026: `Challenges/AnalysisBase/Lp/AeLimits.lean`, `Challenges/AnalysisBase/Sobolev/TorusLattice.lean` and `TorusPoincare.lean`, `p ≠ ∞` removed

Section 14 of `plan.md` ("Endpoints", decided by the owner on 5 November 2026) asks for results at `p = ∞` whenever they hold there. The finite-exponent hypothesis is removed from six targets, which only makes them stronger:
- `AnalysisBase.Lp.memLp_and_weakly_tendsto_of_ae_tendsto` and `memLp_and_weakly_tendsto_of_tendsto_L1`, now for `1 < p ≤ ∞`; at `p = ∞` the pairing is with `L¹`, so the convergence is weak-*;
- `AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_comp_smooth`, `hasWeakDeriv_posPart` and `gradient_eq_zero_on_zero`, now for `1 ≤ p ≤ ∞`, by applying the case `p = 1` through the inclusion `W^{1,p}(𝕋^d) ⊂ W^{1,1}(𝕋^d)` on the finite-measure torus;
- `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare`, now for `1 ≤ p ≤ ∞`.

The proofs are the work of the task P-INFINITY-TOP, done on 5 November 2026 and proposed in `docs/proposals/P-INFINITY-TOP.md`. Its six notes, Weak-Limit-Of-AE-Limit, Weak-Limit-Of-L1-Limit, Torus-Smooth-Chain-Rule, Torus-Positive-Part, Torus-Weak-Gradient-Zero-On-Zero-Set and Torus-Poincare-Wirtinger, now state the range `p ≤ ∞` and need new audits.
## 30 November 2026: `lean/PDEBase/Spec/HamiltonJacobi/PerronStatic.lean`, new, for Theorem 1.30 of Tran's book

`TRAN-PERRON-STATIC` proved Theorem 1.30, Perron's method for the static equation, proof-first, with two new definitions. Its statements need a challenge, which may import only Mathlib, `Spec/` and `Interface/`, so the two definitions are moved, unchanged and under the same names, into a new `Spec/` module: `PDEBase.HamiltonJacobi.perronStaticSubsolutions` and `perronStaticSupremum` (from `HamiltonJacobi/PerronStatic.lean`, which now imports them). No existing `Spec/`, `Interface/` or challenge file is edited. The definitions await their notes' audits; this entry records no approval.

## 30 November 2026: the GomesRicciardi2026 challenge and its `Spec/` copy, docstrings only

Stage 4 of `docs/GR_GU_LANDING_PLAN.md` brings the package `examples/GomesRicciardi2026/` to `main` for the first time, from the branch `land/gr-gu`.

- In `examples/GomesRicciardi2026/Challenges/Papers/GomesRicciardi2026/MainTheorems.lean` and its copy `examples/GomesRicciardi2026/lean/Papers/GomesRicciardi2026/Spec/Definitions.lean`, the module docstrings no longer call the statements a provisional draft awaiting the owner's answers: the owner accepted every design choice on 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, questions 1–8 and 20, all as recommended). References to the design note now name the file, `DESIGN.md`. No definition, field or theorem statement changed, and the two files still state identical definitions.
- None of the owner's answers asked for a change to a statement. Question 21 asked for a corrected instance of the hypotheses instead of the paper's example: it is proved in the package (`Papers.GomesRicciardi2026.NonVacuity`) and is not a target of the challenge.
- This entry records no approval. The notes in `vault/Papers/GomesRicciardi2026/` are new and need audits.
## 30 November 2026: `GomesUcer2026`, `ProblemSetting.measurable_H` replaced by Lebesgue-measurable sections

`examples/GomesUcer2026/Challenges/Papers/GomesUcer2026/MainTheorems.lean` and its identical copy `examples/GomesUcer2026/lean/Papers/GomesUcer2026/Spec/Definitions.lean`. Problem 1 of the paper asks that the Hamiltonian be measurable, read as Lebesgue measurable on the cylinder, while `ProblemSetting.measurable_H` asked for joint Borel measurability of `(t,x,p,m) ↦ H(t,x,p,m)` on all of space-time times `ℝ^d × [0,∞)`, so the four main theorems covered fewer Hamiltonians than the paper's (finding `GU-BOREL-H`). The owner accepted that restriction on 24 November 2026 and asked on 30 November 2026 to remove it, choosing the form of the new hypothesis (`docs/GU_LEBESGUE_PLAN.md`, "Decision for the owner").

The field is replaced by

```lean
  aemeasurable_H : ∀ (p : Point d) (m : ℝ), 0 ≤ m →
    AEMeasurable (fun z : SpaceTime d => H z p m) (cylMeasure T d)
```

and the structure's docstring says that `H` is a Carathéodory function. No other field, definition or statement changes. The new hypothesis is weaker than the old one, so each of the four theorems now says more. It is implied by joint Lebesgue measurability on the cylinder times `ℝ^d × [0,∞)` together with the existing continuity in `(p,m)` (`Papers.GomesUcer2026.aemeasurable_H_of_aemeasurable_prod`). The proofs used joint measurability only inside almost-everywhere statements, and now take it from a jointly Borel version of `H` given by the new library theorem `AnalysisBase.Lp.exists_measurable_ae_eq_of_caratheodory`. The notes GU-Problem-Setting and the four theorem notes change with it and need fresh audits; this entry records no approval.

## 3 December 2026: `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`, extrema relative to `I × ℝ^d`

Codex's audits of `Viscosity-Subsolution`, `Viscosity-Supersolution` and `Viscosity-Solution` (`reviews/Viscosity-Solution.comparison.md` and its two siblings) classed the time set as `excess`: the definitions took an arbitrary `I : Set ℝ` but tested with ambient extrema (`IsLocalMax`, `IsLocalMin`), so for a time set that isn't open they depended on how `u` is extended outside `I × ℝ^d`. Codex's counterexample: with `I = [0, 1]`, `d = 1` and `H ≡ 0`, the functions `0` and `min(t, 0)` agree on `I × ℝ`, but only the first was a viscosity solution.

By the owner's ruling of 3 December 2026, `IsViscositySubsolution` and `IsViscositySupersolution` now test with extrema relative to `I × ℝ^d`: `IsLocalMaxOn (fun p => u p - φ p) (I ×ˢ univ) (t₀, x₀)` and `IsLocalMinOn … (I ×ˢ univ) (t₀, x₀)`. `IsViscositySolution` is still their conjunction. The definitions now depend only on `u` on `I × ℝ^d`. For open `I`, the only case in Evans, relative and ambient extrema coincide, so the meaning is unchanged there; `PDEBase.HamiltonJacobi.ViscosityOpen` proves the bridge (`isLocalMaxOn_prod_univ_iff`, `isViscositySubsolution_iff_isLocalMax` and the minimum versions). For a time set that isn't open the definitions now also impose one-sided tests at the end points of `I` that lie in `I`; this goes beyond Evans, and the three notes say so.

No challenge restates the definitions, so no challenge file changes. Every challenge target that uses them takes an open time set, except `isViscositySolution_add_const` (`CauchyLipschitz`), which holds for every `I` and whose statement and proof are unchanged in form. One library statement with a note but no challenge changes meaning: `isViscositySubsolution_of_classical`, `isViscositySupersolution_of_classical` and `isViscositySolution_of_classical` (`Classical-Solution-Is-Viscosity-Solution`) now assume `IsOpen I`, because for a time set that isn't open they are false (with `I = {0}`, `u ≡ 0`, `H ≡ 0`, the test `φ(t, x) = t` violates the subsolution inequality). Their three callers all use `(0, ∞)` or `(0, T)`. Notes whose Lean statements reach these definitions need new audits; this entry records no approval.
## 1 December 2026: `lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean`, the heat equation's classical solution class changed from joint `C²` to Evans's `C²₁`

Codex's audit of `Heat-Classical-Solution-Interval` objected that the field `c2 : ContDiffOn ℝ 2 (Function.uncurry value) (Icc 0 T ×ˢ Icc a b)` of `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution` asks for more than Evans's class `C²₁(Ū_T)` (§2.3.4, Theorem 10, printed p. 63), with a counterexample: `u(t, x) = |t − 1/2|^{3/2}` with `f = u_t` is in Evans's class but has no second time derivative. On 1 December 2026 the owner decided to change the definition rather than disclose the restriction. The field `c2` is replaced by `cont : ContinuousOn (Function.uncurry value) (Icc 0 T ×ˢ Icc a b)`. The other fields are unchanged, so the class now asks that `u`, `u_x`, `u_xx` and `u_t` be continuous on the closed rectangle, with the same derivative links, which is `C²₁(Ū_T)` for `U = (a, b)`. The class only gets larger. No challenge states this class, so no challenge file changes. The proofs in `PDEBase/Parabolic/EnergyUniqueness.lean` used `c2` only for continuity of `u`, and need no new hypothesis. Evans's backwards uniqueness (Theorem 11, printed p. 64) assumes `C²(Ū_T)`, so `Heat-Backwards-Uniqueness-Interval` now holds on a larger class than the source's. The notes `Heat-Classical-Solution-Interval`, `Heat-Energy-Uniqueness-Interval`, `Heat-Backwards-Uniqueness-Interval`, `Heat-Energy-Uniqueness-Torus` and `Heat-Backwards-Uniqueness-Torus` change and need fresh audits; this entry records no approval.
## 3 December 2026: `Challenges/AnalysisBase/Sobolev/TorusChainRule.lean` and `TorusProducts.lean`, `p ≠ ∞` removed

Antigravity's findings `comms/torus-lipschitz-chain-rule-p-infty/001-antigravity.md`, `comms/torus-sobolev-bounded-product-p-infty/001-antigravity.md`, `comms/torus-sobolev-max-p-infty/001-antigravity.md` and `comms/torus-sobolev-smooth-multiplier-p-infty/001-antigravity.md` objected that four targets exclude `p = ∞` although they hold there, which section 14 of `plan.md` ("Endpoints") counts as an excess hypothesis. The hypothesis `hp : p ≠ ⊤` is removed from them, which only makes them stronger:
- `AnalysisBase.Sobolev.torus_lipschitz_chain_rule` and `torus_sobolev_bounded_product`, now for `1 ≤ p ≤ ∞`, by applying the case `p = 1` through the inclusion `W^{1,p}(𝕋^d) ⊂ W^{1,1}(𝕋^d)` on the finite-measure torus, as for the six targets of the 30 November entry;
- `AnalysisBase.Sobolev.torus_sobolev_max`, now for `1 ≤ p ≤ ∞`, through the lattice operations of `TorusLattice`, which already hold there;
- `AnalysisBase.Sobolev.torus_sobolev_smooth_multiplier`, now for `1 ≤ p ≤ ∞`; its proof never used the hypothesis.

The four notes, Torus-Lipschitz-Chain-Rule, Torus-Sobolev-Bounded-Product, Torus-Sobolev-Max and Torus-Sobolev-Smooth-Multiplier, now state the range `p ≤ ∞` and need new audits. This entry records no approval.
## 2 December 2026: `Challenges/AnalysisBase/Lp/EssentialEnvelope.lean`, an unused hypothesis removed

Codex objected that `exists_countable_subfamily_essential_supremum_real` assumed `_hB : Integrable B μ`, which neither Bogachev's Theorem 4.7.1 nor Gomes–Üçer's `lub-lemma` needs, and which the proof never used. By the owner's decision R6 of 2 December 2026 (`pending_decisions.md`), the hypothesis is removed: an almost-everywhere upper bound `B : α → ℝ` suffices. The statement is strictly stronger, and the proof is unchanged. It needs new audits; this entry records no approval.

## 2 December 2026: `Challenges/PDEBase/FokkerPlanck/TransportConstant.lean`, restated on `ℝⁿ`

Codex objected that the four constant-coefficient transport theorems were stated on an arbitrary real normed space `E`, where Evans §2.1 works on $\mathbb{R}^n$ and section 14 of `plan.md` asks for Euclidean settings in PDE. By the owner's decision R5 of 2 December 2026, all four targets are now stated on `EuclideanSpace ℝ (Fin n)`, and the regularity hypotheses are written with `Function.uncurry`, which is definitionally the same function as before. The library keeps the normed-space proofs as private theorems and specializes them. The decision named three notes; the fourth, `transport_nonhomogeneous_unique`, is in the same challenge file and is restated the same way. Each statement is a special case of the old one. All four need new audits; this entry records no approval.

## 2 December 2026: `lean/AnalysisBase/Spec/Sobolev/Interval.lean`, the interval Sobolev carrier made an open set

Codex objected to seven interval Sobolev notes because `C1Test`, `weakDerivGraph`, `W1p`, `IntervalJet` and the theorems built on them took an arbitrary `I : Set ℝ`, where Brezis, Section 8.2, works on an open interval. On a set that isn't open the weak-derivative graph needn't be a graph of functions, so the arbitrary-set objects aren't the source's spaces. By the owner's decision R4 of 2 December 2026 (`pending_decisions.md`), the carrier is now `I : TopologicalSpace.Opens ℝ` in the four definitions of this `Spec/` file and in everything in `IntervalBanach.lean` and `IntervalDual.lean`, with `volume.restrict (I : Set ℝ)` for the measure. The definitions are otherwise unchanged. The theorems that assumed `hI : IsOpen I` (`HasWeakDeriv.unique`, `value_injective` and the four dual representations) no longer take it, since `I.isOpen` supplies it. The bounded-interval theorems name the carrier as `⟨Set.Ioo a b, isOpen_Ioo⟩`. No challenge imports these files. The nine notes that state them need new audits; this entry records no approval.


## 4 December 2026: `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean`, differentials relative to `Ω`

Codex's audits of `Static-Viscosity-Subsolution`, `Static-Viscosity-Supersolution` and `Static-Viscosity-Solution` (`reviews/Static-Viscosity-Subsolution.codex.comparison.md` and its two siblings) objected that the definitions took an arbitrary `Ω` but tested with the ambient Fréchet differentials `AnalysisBase.Convex.frechetSuperdiff` and `frechetSubdiff`, which look at `u` on a full neighbourhood in `ℝⁿ`. For a set that isn't open the predicates therefore depended on `u` outside `Ω`: with `Ω = {0}`, two functions that agree at `0` could differ in whether they are subsolutions. They also noted that continuity of `u`, which Tran's Definition 1.9 assumes, is not in the predicates.

By the owner's ruling R13 of 4 December 2026 (`pending_decisions.md`):

- Part 1. `IsStaticViscositySubsolution` and `IsStaticViscositySupersolution` now test with the Fréchet differentials relative to `Ω`, two new definitions in the same `Spec/` file: `p ∈ frechetSuperdiffWithin Ω u x` if for every `ε > 0`, `u y ≤ u x + ⟪p, y - x⟫ + ε * ‖y - x‖` for all `y` near `x` in `Ω` (`∀ᶠ y in 𝓝[Ω] x`), and `frechetSubdiffWithin` with the reverse inequality and `- ε * ‖y - x‖`. `IsStaticViscositySolution` is still their conjunction. The ambient definitions in `AnalysisBase.Spec.Convex.FrechetDifferentials` are unchanged. The predicates now depend only on `u` on `Ω`. For open `Ω`, the only case in Tran, the relative and ambient differentials coincide, so the meaning is unchanged there: `PDEBase.HamiltonJacobi.StaticViscosity` proves `frechetSuperdiffWithin_eq_of_mem_nhds`, `frechetSubdiffWithin_eq_of_mem_nhds`, and the bridges `isStaticViscositySubsolution_iff_of_isOpen`, `isStaticViscositySupersolution_iff_of_isOpen` and `isStaticViscositySolution_iff_of_isOpen`. An ambient differential is always a relative one, so for any `Ω` a subsolution satisfies the ambient test (`IsStaticViscositySubsolution.le_zero`, `IsStaticViscositySupersolution.nonneg`). For a set that isn't open the predicates now impose one-sided tests at the points of `Ω` on its boundary (at an isolated point of `Ω`, every `p` is tested); this goes beyond Tran, and the three notes say so.
- Part 2. Continuity stays out of the predicates. Continuity of `u` and of `F`, and openness of `Ω`, remain hypotheses of the theorems that need them.

No challenge file changes: no challenge restates the definitions, and every challenge target keeps its statement and holds under the new meaning. The targets that take an arbitrary `Ω` (`staticViscositySubsolution_le_zero_of_differentiableAt` and its siblings, `isStaticViscositySubsolution_max`, `isStaticViscositySubsolution_neg_iff` and its siblings) are proved for relative differentials; all other targets take an open set (`ℝⁿ`, a ball, `ℝⁿ \ {y}`, `{x | x 0 ∈ (-1, 1)}`) or an `IsOpen` hypothesis, where nothing changes. Library proofs are adapted through the bridges, and the private `isStaticViscositySupersolution_iff_neg` in `StaticViscosityTest` now takes `IsOpen Ω`, which its one caller has. Notes whose Lean statements reach these definitions need new audits; this entry records no approval.
## 4 December 2026: `lean/PDEBase/Spec/Parabolic/EnergyUniqueness.lean`, docstrings of `ClassicalSolution` qualified

Documentation only. Codex's objection of 4 December 2026 to `Heat-Classical-Solution-Interval` noted that the docstrings of `PDEBase.Parabolic.EnergyUniqueness.ClassicalSolution` and its fields `value`, `dx`, `dxx` and `dt` claimed Evans's class and "actual partial derivatives" with no qualification, which is false for degenerate parameters (`a ≥ b`, `T ≤ 0`). By the owner's choice of option (a) on 4 December 2026, the docstrings now say that for `a < b` and `0 < T` the structure is Evans's `C²₁` class with the equation for `0 < t < T`, and otherwise only the literal bundle of conditions, with `dx`, `dxx` and `dt` witnesses on the slices where the `has_*` fields apply. No field, type, definition or proof changes; the meaning is unchanged. The note's degenerate-case paragraph is rewritten to match. `Heat-Classical-Solution-Interval` needs a fresh audit; this entry records no approval.
## 26 November 2026: `lean/AnalysisBase/Spec/Sobolev/LipschitzTrace.lean`, new, for traces on bounded Lipschitz domains

The trace theorems on bounded Lipschitz domains (Evans, §5.5, Theorems 1 and 2, and the calculus of the trace) need a challenge, `Challenges/AnalysisBase/Sobolev/LipschitzTrace.lean`, which may import only Mathlib, `Spec/` and `Interface/`. Its statements use three new definitions, placed in a new `Spec/` module: `AnalysisBase.Sobolev.surfaceHausdorff n`, the `n`-dimensional Hausdorff measure on `ℝ^(n+1)` normalized as in Evans and Gariepy; `boundaryMeasure Ω`, its restriction to `frontier Ω`; and `IsBoundaryTrace Ω p T`, which says a continuous linear `T : W^{1,p}(Ω) → Lᵖ(∂Ω)` agrees on `∂Ω` with every `u` that equals, almost everywhere in `Ω`, a function continuous on `closure Ω`. No existing `Spec/`, `Interface/` or challenge file is edited. The definitions and statements await their notes' audits; this entry records no approval.

## 1 December 2026: `Challenges/AnalysisBase/Sobolev/LipschitzTrace.lean`, `p = ∞` targets added and one hypothesis dropped

Codex's audits of `Lipschitz-Domain-Trace`, `Lipschitz-Domain-Trace-Composition` and `Lipschitz-Domain-Trace-Maximum` objected that each excludes `p = ∞` without a reason, which section 14 of `plan.md` ("Endpoints") doesn't allow, and the owner asked on 1 December 2026 for the endpoint to be proved. The results hold at `p = ∞` with a different proof (the Lipschitz representative given by Morrey's inequality instead of density), so the challenge gains five endpoint targets, `exists_isBoundaryTrace_top`, `IsBoundaryTrace.unique_top`, `IsBoundaryTrace.comp_ae_eq_top`, `IsBoundaryTrace.posPart_sub_ae_eq_top` and `IsBoundaryTrace.ae_le_of_ae_le_top`, with matching `theorem_names` in `LipschitzTrace.json`. Their statements are the finite-exponent ones at `p = ⊤`. The membership statement `exists_value_eq_posPart_sub` loses its hypothesis `p ≠ ⊤`: one proof covers every `1 ≤ p ≤ ∞`, so the statement only becomes stronger. `IsBoundaryTrace.mem_w1p0Submodule_iff` and `IsBoundaryTrace.boundaryLEOn_iff` keep `p ≠ ⊤`, since both fail at `p = ∞` (their notes give the counterexamples). No `Spec/` or `Interface/` file changes. Each new target is in a new note and needs its own audits; this entry records no approval.

## 5 December 2026: `Challenges/PDEBase/HamiltonJacobi/ViscosityBasics.lean`, consistency targets added

Batch C gives `Viscosity-Solution-Consistency` a public contract. The existing challenge `ViscosityBasics` gains three targets, `viscositySubsolution_pde_le_zero_of_differentiableAt`, `viscositySupersolution_pde_ge_zero_of_differentiableAt` and `viscositySolution_pde_eq_zero_of_differentiableAt`, each copied from its production theorem, with matching `theorem_names` in `ViscosityBasics.json`, since the note's fourth theorem `pde_eq_zero_of_contDiffOn_infty_viscosity` was already there. To state them, the file now imports `PDEBase.Spec.HamiltonJacobi.Viscosity`, and its module docstring no longer says that the viscosity predicates are missing from `Spec/`. No existing target's statement changes, and no `Spec/` or `Interface/` file is edited. The new targets need their note's audits; this entry records no approval.
## 4 December 2026: `lean/AnalysisBase/Spec/TimeSpaces/Semigroup.lean`, `unboundedResolvent` moved in

The notes Semigroup-Generator-Resolvent-Laplace and Unbounded-Resolvent-Identity state theorems about `AnalysisBase.TimeSpaces.unboundedResolvent`, which was defined in `lean/AnalysisBase/TimeSpaces/SemigroupGenerator.lean`, outside `Spec/`, so a challenge (which may import only Mathlib, `Spec/` and `Interface/`) could not state them. The definition is moved into the `Spec/` module, definitions moved into Spec unchanged, so that the notes' statements have challenges; meaning unchanged: same name, same namespace, same signature and body, and `SemigroupGenerator.lean` already imports that module. The new challenge `Challenges/AnalysisBase/TimeSpaces/SemigroupResolvent.lean` states `unboundedResolvent_sub_and_comm` and `semigroupGenerator_unboundedResolvent`, copying the production signatures. No hypothesis changes. The definition awaits the notes' audits of the challenge; this entry records no approval.

## 4 December 2026: `lean/AnalysisBase/Spec/Sobolev/Interval.lean`, interval Sobolev and `H1` definitions moved in

The notes Interval-H1-Hilbert-Space, Interval-Sobolev-Dual, Interval-Sobolev-Zero-Dual and Interval-Sobolev-Zero-Dual-Bounded state theorems about definitions that lived in `lean/AnalysisBase/Sobolev/IntervalBanach.lean` and `IntervalDual.lean`, outside `Spec/`, so a challenge (which may import only Mathlib, `Spec/` and `Interface/`) could not state them. Definitions moved into Spec unchanged, so that the notes' statements have challenges; meaning unchanged. Moved, with the same names, namespaces, signatures and bodies: `AnalysisBase.Sobolev.Interval.value` and `weakDeriv` (the projections of `W1p`, needed to state `H1.value_equivW1p` and `H1.weakDeriv_equivW1p`), `H1Ambient`, `h1Graph`, `H1`, `H1.value`, `H1.weakDeriv`, `H1.equivW1p` (with its private equivalence `h1AmbientEquiv`), and `AnalysisBase.Sobolev.intervalSobolevGraph` and `intervalSobolevZero` (with the two private lemmas `memLp_restrict_of_continuous_hasCompactSupport` and `integrable_mul_of_continuous_hasCompactSupport` that the `Submodule` proofs of the graph use). The two production modules import the `Spec/` file already; `IntervalBanach.lean` keeps a private copy of `h1AmbientEquiv` and `IntervalDual.lean` keeps its own private `memLp_restrict_of_continuous_hasCompactSupport`, for their proofs. The new challenges `Challenges/AnalysisBase/Sobolev/IntervalH1.lean` (seven targets) and `IntervalDual.lean` (five targets) copy the production signatures; no hypothesis changes. This entry records no approval.
## 5 December 2026: `Challenges/AnalysisBase/Sobolev/TorusSobolevEmbedding.lean`, supercritical `r = ∞` endpoint

The comparison `reviews/Torus-Sobolev-Embedding-Critical-Supercritical.comparison.md` objected to excluding `r = ∞` for `p > d`, where Morrey's inequality gives the bound. Ruling R15 of 4 December 2026 (`pending_decisions.md`) includes this endpoint in `v0.1`. In `AnalysisBase.Sobolev.torus_sobolev_embedding_ge_dim`, the hypothesis `hr_top : r ≠ ⊤` becomes `hr_top : r ≠ ⊤ ∨ (d : ℝ≥0∞) < p`. This strengthens the statement by covering `r = ∞` exactly when `p > d`. At `p = d ≥ 2` the embedding into `L^∞` fails, as shown by the periodized log-log counterexample in the note.

The callers in `lean/AnalysisBase/Sobolev/BoxSobolevEmbedding.lean` and `lean/MFG/TimeDependentExistence/SecondOrderComplements.lean` now pass their finite-exponent hypotheses with `Or.inl`. The Torus-Sobolev-Embedding-Critical-Supercritical note needs a new audit. This entry records no approval.
## 5 December 2026 — `Challenges/AnalysisBase/Sobolev/TorusDifferenceQuotients.lean` includes `p = ∞` in two targets

Ruling R12 of 4 December 2026 (`pending_decisions.md`, proof plan W6) removes `(hp_top : p ≠ ⊤)` from `AnalysisBase.Sobolev.torus_differenceQuotient_criterion` and `AnalysisBase.Sobolev.torus_sobolev_iff_translation_lipschitz`. Both statements become stronger by covering `1 < p ≤ ∞`. This addresses the [difference-quotient criterion finding](../comms/torus-difference-quotient-criterion-p-infty/) and the [translation equivalence finding](../comms/torus-sobolev-iff-translation-lipschitz-p-infty/).

Brezis's Proposition 9.3 covers this exponent range. The periodic criterion at `p = ∞` uses weak-* sequential compactness, and the equivalence combines the criterion with the endpoint translation estimate. The two revised notes need new audits. This entry records no approval.
## 5 December 2026: `Challenges/AnalysisBase/Sobolev/MorreyC1.lean`, ball Poincaré at `p = ∞`

The hypothesis `(hp_top : p ≠ ⊤)` is removed from `AnalysisBase.Sobolev.ball_poincare_c1`,
keeping `(hp : 1 ≤ p)` and every other binder and the conclusion unchanged. This only
strengthens the statement, to `1 ≤ p ≤ ∞`. The other two challenge targets and their
configuration are unchanged; `morrey_inequality_c1` still assumes a finite exponent.

This addresses objection W12 in `reviews/Ball-Poincare-C1.claude.comparison.md`
(22 November 2026), read alongside `reviews/Ball-Poincare-C1.comparison.md`:
Evans, *Partial Differential Equations*, second edition, §5.8.1, Theorem 2,
printed p. 291, includes the endpoint. The change follows the owner's ruling R12
in `pending_decisions.md` to combine both cases in the existing target, and the
endpoint-completion direction of R15 cited by packet `P-ENDPOINT-BALL-POINCARE`.
The local PDF page was checked visually. The new endpoint proof uses the mean value
inequality on the convex ball and averaging, with constant `2`; it is a project proof
for `C¹` functions, not Evans's scaling proof. The finite-exponent proof is unchanged.

The module and theorem docstrings and the Statement, Proof idea and Fidelity of
`Ball-Poincare-C1` now cover the endpoint. Its generated block and approval records
are untouched. The changed note needs fresh audits; this entry records no approval.
## 5 December 2026: `Challenges/AnalysisBase/Sobolev/BoxRellich.lean`, `p ≠ ∞` removed

Antigravity's findings `comms/box-rellich-totally-bounded-p-infty/001-antigravity.md` and
`comms/box-rellich-subsequence-p-infty/001-antigravity.md` identified `p ≠ ∞` as an excess
hypothesis. By ruling R12 of 4 December 2026 (`pending_decisions.md`), the hypothesis
`hp : p ≠ ⊤` is removed from `AnalysisBase.Sobolev.box_c1_rellich_totallyBounded` and
`AnalysisBase.Sobolev.box_c1_rellich_subsequence`. This only strengthens both statements,
which now cover `1 ≤ p ≤ ∞`. At the endpoint, the derivative bound gives a uniform
Lipschitz estimate on the convex box, and Arzelà–Ascoli gives relative compactness in
`L^∞`. The two notes, Box-Rellich-Totally-Bounded and Box-Rellich-Subsequence, state
the new range and need fresh audits. This entry records no approval.
## 5 December 2026: `Challenges/AnalysisBase/Lp/RegularityInequalities.lean`, density bounds at exponent one

Objection W11 (`docs/audits/2026-12-04-objection-triage.md`) and the OpenAI comparisons
`reviews/Log-Density-Lp-Split-Bound.comparison.md` (28 November) and
`reviews/Weighted-Ratio-Density-Lp-Bound.comparison.md` (29 November) identify an excess
log-integrability premise and omitted true endpoints. Under the owner's rulings R12 (change
the existing targets, logging the reason) and R15 (prove the endpoints for v0.1):

- `exists_integral_abs_log_rpow_le` now assumes `1 ≤ p` instead of `1 < p` and drops
  `IntegrableOn (fun x => (Real.log (1 / m x)) ^ p) {x | m x ≤ 1} μ`. This is a restatement,
  not just removal of a binder: the integrability conclusion and real-valued integrals
  disappear, and the conclusion is the inequality of lower integrals in `ℝ≥0∞`, with
  `ENNReal.ofReal` on the nonnegative integrands and the constant. It covers every integrable,
  a.e. positive density of mass one, including divergent logarithmic moments, and `p = 1`.
  When the right side is finite, a.e. measurability and nonnegativity give integrability and
  the real-valued bound. Thus it recovers the old conclusion on the old hypotheses and has
  stronger coverage. GPV Lemma 9.2 (printed p. 84) has no log-integrability premise; its
  printed range is `p > 1`, and `p = 1` is our extension. Keeping the old real-integral
  conclusion without its integrability premise would allow junk zero integrals.
- `integral_mul_rpow_le_rpow_mul_rpow` and `integral_mul_rpow_le_add_integral` replace
  `1 < p` and `1 < r` by `1 ≤ p` and `1 ≤ r`; their conclusions and other hypotheses are
  unchanged, so these statements only become stronger. Their endpoints have `q = 1`.
  GPV Lemma 4.24, (4.38)–(4.42), assumes `q > 1`, `r > 1`; the endpoints `p = 1` and `r = 1`
  are ours, proved by direct endpoint arguments and weighted Hölder.

No other target or definition changes. The two notes' handwritten statements, proof ideas,
fidelity descriptions and authorship are updated; their generated blocks are left to the
record tools. Both notes need new audits. The existing objections remain in place, and this
entry records no approval.
## 5 December 2026: `Challenges/AnalysisBase/Lp/KolmogorovRieszCorollaries.lean`, `p ≠ ∞` removed from the tightness criterion

The [Codex comparison of 23 November 2026](../reviews/Kolmogorov-Riesz-Tight.codex.comparison.md) objected that `AnalysisBase.Lp.kolmogorov_riesz_tight` excludes a valid endpoint (W9 in the objection triage). The owner’s rulings of 4 December 2026 in `pending_decisions.md` set the approach for endpoint work. R12 calls for dropping the exclusion in the existing target once the endpoint is proved, and R15 calls for proving endpoints within the v0.1 release scope. Following that approach, this challenge drops `hp_top : p ≠ ⊤` from the tightness criterion, strengthening the statement to `1 ≤ p ≤ ∞`.

Brezis, Corollary 4.27, covers finite exponents (printed pp. 113–114). At infinity, the uniform translation hypothesis gives a uniform mollification estimate in the essential supremum norm. Arzelà–Ascoli on a closed ball and tightness outside it give a finite net. The revised Kolmogorov-Riesz-Tight note needs a new audit. This entry records no approval.
## 5 December 2026: `Challenges/MFG/Uniqueness/LasryLionsMonotone.lean`, `TimeDependent.lean` and `TimeDependentComparison.lean`, targets added

Batch D gives every theorem note in `vault/MFG/Uniqueness/` a public contract. Three existing challenge files gain targets: `LasryLionsMonotone` three, `TimeDependent` three and `TimeDependentComparison` two, each copied from its production theorem, with matching `theorem_names` in the `.json` configurations. To state them, the files' imports and `open` lines now include `MFG.Spec.Uniqueness.Basic`, `MFG.Spec.FiniteState.Basic` and the `Filter`, `Topology` and `ContDiff` namespaces. Their module docstrings no longer say that `IsLasryLionsMonotone`, `spatialLaplacian` and `spatialGrad` are missing from `Spec/`, since they are there. No existing target's statement changes, and no `Spec/` or `Interface/` file is edited. The new targets need their notes' audits; this entry records no approval.
## 5 December 2026: `lean/AnalysisBase/Spec/Domains/OutwardNormal.lean` and `lean/AnalysisBase/Interface/GeometricMeasure/AreaFormula.lean`, new, for Gauss–Green on bounded Lipschitz domains

The area formula on Lipschitz graphs, the outward unit normal, the Gauss–Green theorem (Evans, Appendix C.2; Evans and Gariepy, §§3.3, 4.3, 5.8) and integration by parts with traces need three new challenges, `Challenges/AnalysisBase/Domains/LipschitzArea.lean`, `Challenges/AnalysisBase/Domains/LipschitzGaussGreen.lean` and `Challenges/AnalysisBase/Sobolev/LipschitzGreen.lean`. The last two use three new definitions in a new `Spec/` module: `AnalysisBase.Domains.graphNormal`, `LipschitzChart.outwardNormal` and `IsOutwardNormal`. A new `Interface/` module restates TauCeti's area formula for use by proofs; no challenge imports it. No existing `Spec/`, `Interface/` or challenge file is edited. The definitions and statements await their notes' audits; this entry records no approval.
## 5 December 2026: `Challenges/AnalysisBase/Sobolev/SobolevLines.lean`, `p ≠ ∞` removed

Antigravity's findings `comms/sobolev-one-variable-absolutely-continuous-p-infty/001-antigravity.md` and `comms/sobolev-restricted-to-lines-p-infty/001-antigravity.md` objected that the two targets exclude `p = ∞` although they hold there, which section 14 of `plan.md` ("Endpoints") counts as an excess hypothesis. The hypothesis `hp_top : p ≠ ⊤` is removed from each, which only makes them stronger, and `SobolevLines.json` is unchanged:
- `AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous`, now for `1 ≤ p ≤ ∞`: the proof only used local integrability, which follows from `1 ≤ p`, and never used the hypothesis;
- `AnalysisBase.Sobolev.sobolev_restricted_to_lines`, now for `1 ≤ p ≤ ∞`, for the same reason.

The one caller, `lean/AnalysisBase/Sobolev/CapacitySpace.lean`, was updated. The notes Sobolev-One-Variable-Absolutely-Continuous and Sobolev-Restricted-To-Lines now state the range `p ≤ ∞` and need new audits. This entry records no approval.
## 3 December 2026: `lean/AnalysisBase/Interface/CylinderTrace.lean`, new, and `Challenges/AnalysisBase/Sobolev/CylinderDual.lean`, new

`existsUnique_cylinder_coefficient_functional` and `norm_cylinder_coefficient_functional_le`, in `lean/AnalysisBase/Sobolev/CylinderDual.lean`, were proved proof-first (`GU-CYLINDER-DUAL`) and had no challenge, because both statements use `AnalysisBase.Sobolev.CylinderTraceTheorem.initialTrace`, which no `Spec/` or `Interface/` module exposed. The owner decided on 3 December 2026 to expose the cylinder initial trace so that the challenge can be written. The new interface module imports `AnalysisBase.Sobolev.CylinderTraceTheorem` and declares nothing. It is separate from `AnalysisBase.Interface.Sobolev`, because its imports contain the solutions of the `CylinderGreen` and `CylinderRepresentative` challenges, which must not reach a challenge importing `Interface.Sobolev`. Only the module docstring of `Interface/Sobolev.lean` changes, to point to it.

No definition is moved or changed. The definitions that fix what `initialTrace` means (`initialTrace`, `sliceTrace`, `sliceTraceLinearMap`, `sobolevTimeRep`, `SpatialLp`, `canonicalTimeRep`, `canonicalRep`, `terminalTraceFun`, `timeMean`, `scalarTerminalPrimitive`) are described by the new definition note `Cylinder-Initial-Trace`. The new challenge `CylinderDual` copies the two signatures unchanged. The definitions and statements await their notes' audits; this entry records no approval.

## 4 December 2026: `lean/AnalysisBase/Spec/Sobolev/CylinderTrace.lean`, new, `Interface/CylinderTrace.lean` removed, and `Challenges/AnalysisBase/Sobolev/CylinderDual.lean` restated

This supersedes the entry of 3 December 2026 above, which never landed. Its interface module imported `AnalysisBase.Sobolev.CylinderTraceTheorem`, whose imports contain the solutions of the `CylinderGreen` and `CylinderRepresentative` challenges, so the `CylinderDual` challenge reached other challenges' solutions, and the coherence check refused the definition note `Cylinder-Initial-Trace`, whose declarations weren't in a `Spec/` or `Interface/` module. By the owner's ruling R14 of 4 December 2026 (`pending_decisions.md`), option A:

- `SpatialLp` (from `Sobolev/CylinderTrace.lean`) and `scalarTerminalPrimitive`, `timeMean`, `terminalTraceFun` and `canonicalRep` (from `Sobolev/CylinderRepresentative.lean`) move unchanged, under their names and namespaces, into the new `Spec/Sobolev/CylinderTrace.lean`, which the production modules import. They involve no proof.
- The same `Spec/` module defines `AnalysisBase.Sobolev.CylinderTraceTheorem.initialSlice u`, the spatial `Lp` class of `x ↦ canonicalRep T (u.1 none) (u.1 (some none)) (0, x)`, guarded by `if h : MemLp … then h.toLp _ else 0` so that it needs no proof. The guard is never taken: the production theorem `memLp_canonicalRep_initial_slice` proves it holds for every `u` in the graph when `0 ≤ T`, and `initialTrace_apply_eq_initialSlice` proves `initialTrace hT p u = initialSlice u` for `0 < T`. `initialTrace`, linear and bounded, stays production API.
- `Interface/CylinderTrace.lean` is removed, and `Interface/Sobolev.lean` is as on `main`.
- The two targets of `CylinderDual`, `existsUnique_cylinder_coefficient_functional` and `norm_cylinder_coefficient_functional_le`, now write the boundary term `∫ x, c x * initialSlice ν x` in place of `∫ x, c x * initialTrace hT q ν x`. Both assume `0 < T`, where the two are equal, so their meaning is unchanged. The challenge imports only Mathlib and `Spec/`.

The notes `Cylinder-Initial-Trace`, `Cylinder-Coefficient-Functional` and `Cylinder-Coefficient-Functional-Norm-Bound` are updated to match and need new audits; this entry records no approval.

## 5 December 2026: bounded deformation and the outer unit normal

Branch `claude/bd-theory-f7ff56`, tasks `BD-*` and `LIPSCHITZ-OUTER-NORMAL`, start the formalization of functions of bounded deformation (Temam, *Mathematical Problems in Plasticity*, Chapter II). New, with no existing declaration changed:

- `lean/AnalysisBase/Spec/BoundedVariation/Deformation.lean`: `SymUnitTensorField`, `deformationVariation`, `MemBD`, `bdNorm`, `SmoothTest`, `HasBDDerivative`, `IsRigidMotion`, with notes `Bounded-Deformation`, `BD-Derivative`, `Rigid-Displacement`.
- `lean/AnalysisBase/Spec/Domains/OuterNormal.lean`: `euclidDiv`, `IsOuterUnitNormal`, with note `Outer-Unit-Normal`. The normal is characterised by the divergence theorem with respect to the existing surface measure `AnalysisBase.Sobolev.boundaryMeasure`, so statements don't depend on charts.
- New challenges `Challenges/AnalysisBase/BoundedVariation/DeformationBasic`, `DeformationStructure`, `DeformationLipschitz` and `Challenges/AnalysisBase/Domains/OuterNormal`. Those on Lipschitz domains import `AnalysisBase.Spec.Domains.LipschitzBoundary`.

The branch first drafted, on 29 November 2026, its own boundary measure (Mathlib's unnormalised `μH[d-1]` on the frontier, which would have made the divergence theorem false by a constant factor) and an `Interface/LipschitzBoundary.lean` re-export; both were dropped when `main` was merged, in favour of the definitions above. Every new definition and statement awaits the panel's audits; this entry records no approval.
## 5 December 2026: `lean/MFG/Spec/FiniteState/Basic.lean` and `lean/MFG/Spec/Uniqueness/Basic.lean`, docstrings only

Codex's audits of the batch D definitions found that several docstrings cite sections, equations and pages that don't exist in the published Gomes–Mohr–Souza papers (J. Math. Pures Appl. 2010 and Appl. Math. Optim. 2013), cite Ferreira–Gomes–Üçer and Gomes–Üçer at the wrong assumption and page, and describe the predicates as having "transition rates" or "β > 0" when the definitions impose neither. Every citation was checked against the published PDFs (Ferreira–Gomes–Üçer against the revised manuscript, the only copy available) and corrected, and the descriptions now say what the definitions don't require. The discounted system is now said to have no printed source. No definition, signature or body changes, so no statement's meaning or fingerprint changes. The proof-side file `lean/MFG/Uniqueness/FiniteState.lean` had the same citation errors and is corrected in the same commit.


## 5 December 2026: `Challenges/AnalysisBase/Lp/NemytskiiMixed.lean`, `s = ∞` included

The Codex comparisons `reviews/Nemytskii-Mixed-Lp.codex.comparison.md`,
`reviews/Nemytskii-Mixed-Nonneg-Lp.codex.comparison.md`,
`reviews/Nemytskii-Mixed-Nonneg-Vec-Lp.codex.comparison.md` and
`reviews/Nemytskii-Mixed-Vec-Lp.codex.comparison.md` objected that the four membership targets
excluded `s = ∞` although they hold there. Section 14 of `plan.md` ("Endpoints") requires this
case, and ruling R15 of 4 December 2026 in `pending_decisions.md` asks for its proof for `v0.1`.

The exponent `s` of `memLp_nemytskii_mixed`, `memLp_nemytskii_mixed_nonneg`,
`memLp_nemytskii_mixed_vec` and `memLp_nemytskii_mixed_nonneg_vec` now runs over `ℝ≥0∞` with
`1 ≤ s`. Their input exponents are `ENNReal.ofReal a * s` and `ENNReal.ofReal b * s`, and the
exponent of `g` and the conclusion is `s`. This includes `s = ∞` and only strengthens the
statements: for finite real `s`, `ENNReal.ofReal_mul` recovers the old exponents because `a, b > 0`.
No other hypothesis changes. The four `tendsto_nemytskii_mixed*` target statements and proofs are
untouched; their docstrings now explicitly say that `s` is finite.

The same power-membership and domination argument proves every `1 ≤ s ≤ ∞`, using
`MemLp.norm_rpow_div` and `MemLp.mono'`. The endpoint is a project extension; Ekeland and Témam's
Proposition IV.1.1 (printed p. 77) concerns finite-exponent continuity, assumes no growth bound,
and says nothing about this endpoint. The four membership notes now state the full exponent
range and need new audits. This entry records no approval.

## 6 December 2026: `Challenges/MFG/Uniqueness/FiniteState.lean`, `StationaryDensity.lean` and `StationaryValue.lean`, docstrings only

Source locators in docstrings corrected, with the matching lines of `lean/MFG/Uniqueness/StationaryDensity.lean` and `StationaryValue.lean`. Gomes, Mohr and Souza (2013) time-dependent uniqueness is §2.10, Theorem 2, p. 114, not "§5, pp. 118–119". Gomes, Mohr and Souza (2010) MFG uniqueness is §6.2, Theorem 6, p. 325, not §2.2, Theorem 2, which concerns Nash minimizers. The discounted stationary result and the non-separated density and gradient results have no printed source: Ferreira–Gomes–Üçer (2025) does not treat uniqueness, and its §2.4 is on monotone operator theory. Evans does not print the periodic maximum test. No statement, definition or fingerprint changes; the notes, rewritten the same day, say the same.

## 7 December 2026: `Challenges/PDEBase/HamiltonJacobi/PerronStaticUnique.lean`, `perronStatic_unique_lipschitz` without boundedness

The uniqueness clause of `perronStatic_unique_lipschitz` no longer asks the competitor `w` to be
bounded: it holds for every `L`-Lipschitz static viscosity solution, which is the class of Tran,
Theorem 1.31 (`chapter1-HJ.tex`, lines 1591–1595). The hypothesis `Bornology.IsBounded
(Set.range w)` is removed and nothing else changes, so the statement only becomes stronger (the old
statement follows from the new one). The proof now derives boundedness from the equation at the
points of differentiability (Rademacher) and the boundedness of `H` on `ℝⁿ × B(0, L + 1)`. The note
`Perron-Static-Uniqueness` changes accordingly and needs new audits. This entry records no approval.
## 6 December 2026: `Challenges/AnalysisBase/Sobolev/SobolevInequalitiesC1.lean`, `p = ∞` included in `poincare_bounded_support_c1`

The finding `comms/poincare-bounded-support-c1-p-infty/001-antigravity.md` objected that
`poincare_bounded_support_c1` excluded `p = ∞` although it holds there. Section 14 of `plan.md`
("Endpoints") requires this case, and ruling R12 of `pending_decisions.md` asks for it.

Only `poincare_bounded_support_c1` changes: the hypothesis `hp_top : p ≠ ⊤` is dropped, so the
exponent runs over `1 ≤ p ≤ ∞`. This only strengthens the statement, and `hn : 0 < n` stays. The
other three targets of the file are untouched. The finite-exponent proof is unchanged, and a
`⊤` branch is added: the mean value theorem along the first coordinate axis, from a point of the
support to a point outside the slab, with the same constant `2 diam(U) + 1`. The endpoint is a
project extension, since Brezis, Corollary 9.19 (printed p. 290) states `p < ∞` for
`W₀^{1,p}`. The note `Poincare-Bounded-Support-C1` now states `p ≤ ∞` and needs a new audit.
This entry records no approval.
## 6 December 2026: `Challenges/AnalysisBase/Sobolev/CylinderPoincare.lean`, `p = ∞` included

The findings `comms/cylinder-spatial-poincare-wirtinger-p-infty/001-antigravity.md` and
`comms/cylinder-poincare-wirtinger-p-infty/001-antigravity.md` objected that the two targets
excluded `p = ∞`, although it holds there and Brezis (2011), Comments on Chapter 9, 3(A), states
it for connected `C¹` domains. Section 14 of `plan.md` ("Endpoints") requires the case.

- `cylinder_spatial_poincare_wirtinger` loses `hp_top : p ≠ ⊤`. The exponent runs over `1 ≤ p ≤ ∞`
  with the same constant `d` and the same conclusion, so the statement only becomes stronger.
- `cylinder_poincare_wirtinger` loses `hp_top : p ≠ ⊤`, with the constant `d + 1` unchanged,
  also only stronger.

The finite-exponent proofs are unchanged. The endpoint is proved through the new helper
`torus_poincare_top` in `lean/AnalysisBase/Sobolev/TorusPoincareTop.lean`, which uses the Lipschitz
representative of `W^{1,∞}` torus functions, and through `cylinder_spatial_poincare_top`. The
notes `Cylinder-Spatial-Poincare-Wirtinger` and `Cylinder-Poincare-Wirtinger` now state
`1 ≤ p ≤ ∞` and need new audits. This entry records no approval.
## 7 December 2026: `Challenges/AnalysisBase/Sobolev/IntervalCharacterizations.lean`, `p = ∞` included on the line

The 28 November OpenAI comparison objected that the translation characterization excluded a valid endpoint, tracked as W10 in `docs/audits/2026-12-04-objection-triage.md` at commit `5d0483e4`. The change follows the owner's rulings of 4 December. R12 calls for dropping the endpoint exclusion in the existing target with a logged reason. R15 calls for proving valid endpoints for v0.1. [Audit comparison](../reviews/Line-Sobolev-Translation-Characterization.comparison.md) · [Owner rulings](../pending_decisions.md)

`AnalysisBase.Sobolev.line_sobolev_translation_characterization` drops `hp_top : p ≠ ⊤`. This strengthens the statement to `1 < p ≤ ∞`, carrying all three conclusions, including the sharp norm bounds, to `p = ∞`.

Brezis's Proposition 8.5 (printed p. 208) covers the finite exponents. The endpoint equivalence comes from Proposition 8.4 (printed pp. 207–208). The project gives it in the translation formulation with sharp constants and uses weak-* compactness for the converse. The Line-Sobolev-Translation-Characterization note needs new audits. This entry records no approval.

## 7 December 2026: `Challenges/AnalysisBase/Sobolev/BoxTrace.lean`, `p = ∞` included in `box_c1_slice_holder` and `box_c1_face_trace_le`

The 25 November Antigravity comparisons for `Box-C1-Slice-Holder` and `Box-C1-Face-Trace-Inequality` objected that the two targets excluded `p = ∞` without a reason, although the estimates hold there and section 14 of `plan.md` ("Endpoints") requires the case. The change follows ruling R12 of `pending_decisions.md` (4 December 2026). [Audit comparison](../reviews/Box-C1-Slice-Holder.antigravity.comparison.md) · [Audit comparison](../reviews/Box-C1-Face-Trace-Inequality.antigravity.comparison.md)

- `box_c1_slice_holder` loses `hp_top : p ≠ ⊤`. The exponent runs over `1 ≤ p ≤ ∞` with the same conclusion, whose factor `|s - t| ^ (1 - 1 / p)` is `|s - t|` at `p = ∞`, so the statement only becomes stronger.
- `box_c1_face_trace_le` loses `hp_top : p ≠ ⊤`, with the same conclusion and constants (`1` and `b_i - a_i` at `p = ∞`), also only stronger.

The two `_top` targets stay as they are, and each is now the `p = ⊤` case of the target above. The finite-exponent proofs are unchanged, kept as `box_c1_slice_holder_of_ne_top` and `box_c1_face_trace_le_of_ne_top`. The notes `Box-C1-Slice-Holder` and `Box-C1-Face-Trace-Inequality` now state `1 ≤ p ≤ ∞` and need new audits. This entry records no approval.

## 7 December 2026: `Challenges/AnalysisBase/Sobolev/BoxPoincare.lean`, `p = ∞` included in `box_c1_poincare_face`

The 25 November Antigravity comparison for `Box-C1-Poincare-Face` objected that the target excluded `p = ∞` without a reason, although the inequality holds there with the same constant and section 14 of `plan.md` ("Endpoints") requires the case. The change follows ruling R12 of `pending_decisions.md` (4 December 2026). [Audit comparison](../reviews/Box-C1-Poincare-Face.antigravity.comparison.md)

`box_c1_poincare_face` loses `hp_top : p ≠ ⊤`. The exponent runs over `1 ≤ p ≤ ∞` with the same conclusion and the constant `b_i - a_i`, so the statement only becomes stronger. `box_c1_poincare_face_top` stays as it is and is now the `p = ⊤` case. The finite-exponent proof is unchanged, kept as `box_c1_poincare_face_of_ne_top`. The note `Box-C1-Poincare-Face` now states `1 ≤ p ≤ ∞` and needs a new audit. This entry records no approval.
## 7 December 2026: `Challenges/AnalysisBase/Sobolev/CylinderRellich.lean`, `p ≠ ∞` removed

Antigravity's finding `comms/cylinder-rellich-subsequence-p-infty/` objected that
`AnalysisBase.Sobolev.cylinder_rellich_subsequence` excludes the valid infinite-exponent
endpoint. Under ruling R12 and work item W8 of
`docs/proposals/P_INFTY_PROOF_PLANS.md`, the hypothesis `hp : p ≠ ⊤` is removed from
that existing target. Every other hypothesis and the conclusion stay unchanged, so the
statement only becomes stronger, covering `1 ≤ p ≤ ∞`. The strong-weak limit target
retains `hp_top`, since its reflexivity argument requires a finite exponent.

The endpoint uses W8 route (a): essential-supremum time smoothing and spatial translation
bounds, averaging of those errors, and a finite net for the smoothed family on the compact
closed cylinder. This adapts the smoothing structure of Brezis, Theorem 4.26, whose printed
statement has finite exponents. Brezis, Theorem 9.16, printed p. 285, and Evans, §5.7,
printed p. 289, include infinity via Morrey and Ascoli; the Lean proof follows the smoothing
route rather than that Morrey argument.

The Cylinder-Rellich-Subsequence note now includes the endpoint and describes that distinction.
It needs new audits. The challenge configuration and the strong-weak limit note are unchanged.
This entry records no approval.

## 10 December 2026: Section 5 and Proposition 4.4 of AshrafyanGomes2026

Asked by the owner on 10 December 2026 ("let's do section 5 next"). The challenge
`Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` gains targets and definitions; no
existing definition or target changes. New definitions, appended after the existing ones in the
challenge and in `Spec/Definitions.lean` in the same order: `Plane`, `toPlane`,
`HasLipschitzBoundary` (the library's definition in the plane), `DenseAssumptions` (Assumptions
A2–A3 with the data given by the lifting `ψ_b`, as `CONVENTIONS.md` already reads them),
`kernelProj` (`P₀` on any domain), `TendstoW11`, `measurePairing`, `RepresentsTD2`, `TD2WeakStar`,
`relaxEnergy`, `extEnergyB`, `admissibleVariations` and `IsDualField`. New targets: Proposition 4.4
(`coercivity`), `energyB_eq_energyA` (line 1160), `representsTD2_iff` (the Riesz reading recorded in
`CONVENTIONS.md`), Lemma 5.1, Proposition 5.2, Corollary 5.3, Theorems 5.4–5.6 (two targets for
5.6) and Proposition 5.7 (three targets). Lemma 5.1, Theorems 5.5–5.6 and Proposition 5.7 are
stated on any open set, since their proofs use no other hypothesis: they are stronger than the
paper's. Proposition 5.8 is not yet stated: its boundary condition needs the outer normal and
arclength on a Lipschitz boundary. The new notes need audits. This entry records no approval.

## 10 December 2026: Proposition 5.8 of AshrafyanGomes2026

Asked by the owner on 10 December 2026 (Section 5, continued). The challenge
`Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` gains three definitions after `IsDualField`,
`chartNormal`, `arclength` and `IsOutwardNormal` (the library's outward normal, arclength as
`μH[1]` on the Euclidean plane, in the plane), mirrored in `Spec/Definitions.lean`, and the target
`smooth_optimality` (Proposition 5.8). No existing definition or target changes. The new notes
`AG-Outward-Normal`, `AG-Arclength` and `AG-Smooth-Optimality` need audits. This entry records no
approval.
## 11 December 2026: docstring of `TD2WeakStar` in AshrafyanGomes2026

- `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` and its copy
  in `Spec/Definitions.lean`: the docstring of `CrowdCollision.TD2WeakStar` said "weakly-*", but the
  predicate tests only against continuous fields with compact support in `Ω`, which is vague
  convergence. A Codex audit gave a sequence that converges vaguely and not weakly-*. The docstring
  now says vague convergence, and that it equals the source's weak-* convergence under a uniform
  bound on `|TD²ψₙ|(Ω)`, which every theorem using it has. Only the docstring changed: the
  definition and every statement are unchanged.

## 11 December 2026: finite level in Corollary 5.3 of AshrafyanGomes2026

Asked by the owner on 11 December 2026 ("Yes, fix them", of Codex's objections). Codex's audit of
AG-Relaxed-Sublevels found that `relaxed_sublevels` took `M : ENNReal` with no bound, so `M = ⊤`
was allowed, and then the normalized sublevel is all of `{ψ ∈ ℬ : P₀ψ = 0}`, which is not
compact: the statement was false. The paper's level is a real `M ≥ 0`. The target gains
`(hM : M < ⊤)`, the form `relaxed_closedness` and `relaxed_compactness` already use for their
bounds, and its docstring says "finite". It is unproved, so no proof changes. No definition
changes. The AG-Relaxed-Sublevels note needs new audits. This entry records no approval.
## 10 December 2026: definitions of Tran's Chapter 2, moved unchanged into `Spec/`

- **Reason:** the Chapter 2 records of Tran, *Hamilton–Jacobi Equations: Theory and
  Applications* (`Tran2021`), as asked on 10 December 2026: 32 notes and 17 challenges for the
  results proved on `main` without a note. Their statements use these definitions, and a challenge
  may import only Mathlib, `Spec/` and `Interface/`; the coherence gate also requires a definition
  that a note cites or a statement uses to be in `Spec/`. This follows the precedent of the move of
  23 November 2026 above.
- **What moved:** each declaration keeps its full name, namespace, body and docstring; only its
  module changed. The original module imports the new `Spec/` module, and every lemma and proof
  stays where it was. No existing `Spec/`, `Interface/` or challenge declaration is modified.
- **New modules and their declarations:**
  - `lean/PDEBase/Spec/Control/ControlHamiltonian.lean`: `PDEBase.Control.controlHamiltonian`
    (from `Control/ControlHamiltonian.lean`).
  - `lean/PDEBase/Spec/Control/DiscountedValue.lean`: `PDEBase.Control.IsControlledTrajectory`,
    `discountedCost`, `discountedValue` (from `Control/DiscountedValue.lean`).
  - `lean/PDEBase/Spec/Control/Path.lean`: `PDEBase.Control.Euc`, `PDEBase.Control.path` (from
    `Control/ActionValueBasics.lean`, which also uses them).
  - `lean/PDEBase/Spec/Control/CauchyValue.lean`: `PDEBase.Control.CauchyAdmissible`,
    `cauchyAction`, `cauchyValue` (from `Control/CauchyValue.lean`).
  - `lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean`:
    `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian` (from
    `HamiltonJacobi/LagrangianOfHamiltonian.lean`).
  - `lean/PDEBase/Spec/HamiltonJacobi/MetricSubsolutions.lean`:
    `PDEBase.HamiltonJacobi.globalLipschitzSubsolutions`, `admissibleSubsolutionLevels`,
    `criticalSubsolutionLevel`, `metricSubsolution`, `maximalSubsolution` (from
    `HamiltonJacobi/MetricSubsolutions.lean`).
- **One statement spelled out:** in `lean/PDEBase/HamiltonJacobi/MaximalSubsolutionExamples.lean`
  the signatures of the public theorems wrote the file's private abbreviation `E n` for
  `EuclideanSpace ℝ (Fin n)`. A challenge can't name a private constant of its solution, so the
  signatures now write `EuclideanSpace ℝ (Fin n)`; the proofs, which still use `E n`, and the
  meaning are unchanged.
- **New challenges:** 17 files with their configurations, in `Challenges/PDEBase/Control/` and
  `Challenges/PDEBase/HamiltonJacobi/`, each copying the signatures of its solution. They are new,
  so no existing challenge changed. The definitions and all the new notes await audits by the
  model families other than their authors' (Antigravity for most statements, Claude for the notes
  and challenges); this entry records no approval.

## 10 December 2026: the docstring of `PDEBase.Control.path`

- **What changed:** the docstring of `path` in `lean/PDEBase/Spec/Control/Path.lean` said that its
  derivative is `ω` almost everywhere, with no condition. It now says this holds where `ω` is
  integrable, and that the integral may otherwise take Lean's value `0`. The definition is
  unchanged.
- **Why:** a Codex audit of `Cauchy-Value-Function` gave a counterexample to the unconditional
  claim (`ω r = 1/r` for `r > 0`, whose path from `0` is identically `0`). The Cauchy value only
  uses paths of integrable velocities, so no statement about it changes.
## 10 December 2026: `lean/AnalysisBase/Spec/GeometricMeasure/Boxes.lean`, new

Branch `refactor/r27-brunn-minkowski` (refactor queue Q17) makes the Brunn–Minkowski inequality for finite unions of boxes a public result, `AnalysisBase.GeometricMeasure.brunn_minkowski_boxUnion`, with note `Brunn-Minkowski-Box-Unions`. Its statement uses `CoordBox`, `CoordBox.set`, `CoordBox.int`, `CoordBox.vol`, `boxUnion` and `totalVol`, which have the definition note `Coordinate-Box`, and the landing gate requires a definition note's declarations to live in `Spec/` or `Interface/`. They move unchanged, under their names and namespace, from `GeometricMeasure/BrunnMinkowski.lean` into this new `Spec/` module, which the production module imports. They involve no proof. No existing `Spec/`, `Interface/` or challenge file changes. Both notes need new audits; this entry records no approval.
## 10 December 2026: new targets in four Chapter 2 challenges of Tran

Branch `claude/gracious-pasteur-373145` brings several results of Chapter 2 of Tran's book up to the book's statements, and adds them as new targets to the challenges of the same branch of notes (`claude/tran-ch2-notes-b1bc62`, not yet landed). No existing target, definition or `Spec/` file changes; each challenge gains theorems and its configuration lists them.

- `Challenges/PDEBase/Control/DiscountedValue.lean`: `discountedValue_dpp_of_compact`, Theorem 2.6 under the book's assumptions on `V` and `b`, with no hypothesis that trajectories exist.
- `Challenges/PDEBase/Control/DiscountedValueRegularity.lean`: `abs_discountedValue_le_of_compact`, `discountedValue_lipschitz_of_gt_of_compact`, `discountedValue_holder_of_eq_of_compact`, `discountedValue_holder_of_lt_of_compact` and `discountedValue_uniformContinuous_of_compact`, Theorem 2.9 in the same form.
- `Challenges/PDEBase/HamiltonJacobi/MetricSubsolutions.lean`: `metricSubsolution_exists_lipschitzWith`, `metricSubsolution_isStaticViscositySupersolution`, `metricSubsolution_isStaticViscositySolution` and `maximalSubsolution_isStaticViscositySolution`, Theorems 2.39 and 2.45(i) with the supersolution part and with no constant `C_μ` given.
- `Challenges/PDEBase/HamiltonJacobi/HopfLaxViscosity.lean`: `isViscositySolution_eq_hopfLax_of_lipschitz`, Theorem 2.26 in the book's direction (the solution is given by the formula, as a minimum) for bounded Lipschitz data.
- `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionExamples.lean`: `maximalSubsolution_norm_sub_isStaticViscositySolution` and `maximalSubsolution_norm_sub_isStaticViscositySolution_iff`, both directions of Proposition 2.43.

The reason is that the earlier targets are restricted forms of the book's statements, as their notes record. The notes concerned need new audits; this entry records no approval.

## 10 December 2026: definitions of Tran's Chapter 3, moved unchanged into `Spec/`

- **Reason:** the Chapter 3 records of Tran, *Hamilton–Jacobi Equations: Theory and
  Applications* (`Tran2021`), as asked on 10 December 2026: 25 notes and 7 challenges for the
  results proved on `main` without a note. Their statements use these definitions, and a challenge
  may import only Mathlib, `Spec/` and `Interface/`; the coherence gate also requires a definition
  that a note cites or a statement uses to be in `Spec/`. This follows the moves of 23 November and
  of 10 December 2026 (Chapter 2) above.
- **What moved:** each declaration keeps its full name, namespace, body and docstring; only its
  module changed. The original module imports the new `Spec/` module, and every lemma and proof
  stays where it was. No existing `Spec/`, `Interface/` or challenge declaration is modified.
- **New modules and their declarations:**
  - `lean/PDEBase/Spec/HamiltonJacobi/IsaacsHamiltonians.lean`:
    `PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian`, `upperIsaacsHamiltonian` (from
    `HamiltonJacobi/IsaacsHamiltonians.lean`), and `IsaacsMinimaxCondition` (from
    `HamiltonJacobi/TerminalViscosity.lean`, which needed only the two Hamiltonians).
  - `lean/PDEBase/Spec/HamiltonJacobi/TerminalViscosity.lean`:
    `PDEBase.HamiltonJacobi.IsTerminalViscositySubsolution`, `IsTerminalViscositySupersolution`,
    `IsTerminalViscositySolution` (from `HamiltonJacobi/TerminalViscosity.lean`).
  - `lean/PDEBase/Spec/Control/DifferentialGame.lean`: `PDEBase.Control.IsGameData`,
    `IsGameTrajectory`, `gameTrajectory`, `gamePayoff`, `IsNonAnticipating`, `lowerGameValue`,
    `upperGameValue` (from `Control/DifferentialGame.lean`).
  - `lean/NumericsBase/Spec/Schemes/MonotoneSchemes.lean`:
    `NumericsBase.Schemes.IsLocallyFiniteSet`, `IsLocalScheme`, `IsMonotoneScheme`,
    `IsConsistentScheme` (from `Schemes/MonotoneSchemes.lean`; the density conditions
    `IsDenseScheme` and `IsDenseSchemeByProj`, which no statement uses, stay there).
  - `lean/NumericsBase/Spec/Schemes/SchemeExamples.lean`: `NumericsBase.Schemes.grid1D`,
    `grid2D`, `upwindUpdate`, `upwindOperator`, `laxFriedrichs1DUpdate`,
    `laxFriedrichs1DOperator`, `laxFriedrichs2DUpdate`, `laxFriedrichs2DOperator` (from
    `Schemes/SchemeExamples.lean`).
- **Statements spelled out:** in `lean/PDEBase/HamiltonJacobi/GameRepresentation.lean` the
  signatures of `terminalViscositySolution_eq_lowerGameValue`,
  `exists_measurable_ball_control_iff` and `viscositySolution_eq_lowerGameValue` wrote the file's
  private abbreviation `E n` for `EuclideanSpace ℝ (Fin n)`. A challenge can't name a private
  constant of its solution, so the signatures now write `EuclideanSpace ℝ (Fin n)`; the proofs,
  which still use `E n`, and the meaning are unchanged.
- **New challenges:** 7 files with their configurations, in `Challenges/PDEBase/HamiltonJacobi/`,
  `Challenges/PDEBase/Control/` and `Challenges/NumericsBase/Schemes/`, each copying the
  signatures of its solution. They are new, so no existing challenge changed. The definitions and
  all the new notes await audits by the model families other than their authors' (Antigravity for
  most definitions and several statements, Claude for the rest and for the notes); this entry
  records no approval.
## 10 December 2026: `Challenges/AnalysisBase/BoundedVariation/DeformationLipschitz.lean`, Poincaré–Korn and trace statements strengthened to Temam and Strang

Codex's audits of 9 December objected to `BD-Poincare-Korn` and `BD-Trace-Theorem`: each target was weaker than the result it cites, with no ruling allowing it. The owner ruled on 10 December (R22 and R23 of `pending_decisions.md`) that both follow the paper. Neither target has a proof yet, so no proof changes. [Poincaré–Korn comparison](../reviews/BD-Poincare-Korn.codex.comparison.md), [trace comparison](../reviews/BD-Trace-Theorem.codex.comparison.md)

- `bd_poincare_korn` bounds `eLpNorm (u - r) ((n + 1 : ℝ≥0∞) / n)` in place of `eLpNorm (u - r) 1`. This is Proposition 2.4's $L^{N/(N-1)}$ with $N = n + 1$; at $n = 0$ the exponent is $1/0 = \infty$ in `ℝ≥0∞`, where the inequality still holds. On a bounded domain the new statement implies the old one.
- `bd_trace_theorem` gains surjectivity, every `g` integrable for the boundary measure being `γ u` almost everywhere for some `u` with `MemBD Ω u`, as Theorem 1.1 says ("onto", p. 10, proved on p. 12). Its agreement clause assumes `ContinuousOn u (closure Ω)` in place of `ContDiff ℝ 1 u`, which is (1.5) for $BD(\Omega) \cap C(\overline\Omega)^N$ and covers more fields. Both changes only strengthen the statement.

The hypothesis `IsConnected Ω` of `bd_poincare_korn`, and of `eq_rigid_of_deformationVariation_eq_zero` in `DeformationStructure.lean`, is unchanged; it was added on 5 December without a logged reason. Ruling R21 records it: the paper omits it, and both results fail on two disjoint balls. The notes `BD-Poincare-Korn`, `BD-Trace-Theorem` and `BD-Kernel-Rigid-Displacements` say so and need new audits. This entry records no approval.
## 11 December 2026: `lean/NumericsBase/Spec/Schemes/MonotoneSchemes.lean`, consistency requires an open domain

Codex's audit of `Approximation-Scheme-Conditions` (run of 11 December, [comparison](../reviews/Approximation-Scheme-Conditions.codex.comparison.md)) objected that `IsConsistentScheme` accepted any set `U` while its conclusion uses the ambient `gradient φ x`, which `ContDiffOn ℝ 1 φ U` doesn't determine when `U` isn't open: for `U = {0}`, `φ = 0` and `φ = id` agree on `U` and have different gradients. Tran assumes `U` open (`chapter3-HJ.tex`, line 814).

- `IsConsistentScheme U F X M` is now `IsOpen U ∧` the former condition, so it is false on a set that isn't open. On open sets it is unchanged.
- `monotoneScheme_limit_isStaticViscositySolution` already assumes `IsOpen U`; its statement and its challenge text are unchanged, and its proof uses the second conjunct. The challenge `Challenges/NumericsBase/Schemes/MonotoneSchemes.lean` reads the definition from `Spec/`, so its hypothesis `hcons` now also says `U` is open; with `hU : IsOpen U` already assumed, the theorem is equivalent to the one before, and the challenge's text is unchanged.

This entry records no approval: the notes `Approximation-Scheme-Conditions` and `Monotone-Scheme-Convergence` need new audits.
## 11 December 2026: `lean/AnalysisBase/Interface/ScaleIteration.lean`, new, for Campanato iteration

Task `PHO-SCALE-ITERATION` reuses TauCeti's Campanato decay iteration lemma
(`TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add`, from
`TauCeti/Analysis/SpecificLimits/DecayIteration.lean`) instead of duplicating its proof in
`AnalysisBase`. The new interface module restates it in `AnalysisBase.Holder` as
`campanato_iteration_general` (the `γ < α` form) and `campanato_iteration` (`γ = β`,
matching `giaquinta2013introduction`, Lemma 5.13), so library modules can use them without
importing TauCeti directly. No existing `Spec/`, `Interface/`, or challenge file is edited.
These declarations await their notes' audits; this entry records no approval.

## 11 December 2026: `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean`, new, for the viscous results of Chapter 1 of Tran's book

Branch `docs/tran-ch1-viscous-notes` writes the notes and challenges of Theorem 1.25 (`tran_theorem_1_25`), Theorem 1.13 with nothing assumed on the viscous solutions (`vanishing_viscosity_cauchy`, `tran_theorem_1_13_unconditional`), Corollary 1.28 and Theorem 1.42 (`tran_corollary_1_28`, `tran_theorem_1_42` and their `_plain` forms), whose proofs are on `main`. Their statements use `Eucl`, `hamF`, `IsBoundedHamiltonian`, `rieszSymm`, `hjPhi`, `IsCoercivePhi`, `InitialDatum`, `dx1`, `dx2`, `IsHeatRegular`, `IsClosedHJSolution`, `IsGlobalHJSolution` and `IsViscousHJSolutionL`, which a challenge can reach only from `Spec/`, and the landing gate requires a definition note's declarations to live in `Spec/` or `Interface/`. They move unchanged, under their names and namespace `PDEBase.Parabolic`, from `ViscousHJLocalForcing`, `ViscousHJLocalSpace`, `HeatBoundedDuhamel`, `ViscousHJRegularityHJ`, `ViscousHJCauchyGlobal`, `ViscousHJLocalLambda`, `ViscousHJBernsteinInequality` and `ViscousHJBernstein` into this new module, which those modules import. Four that had their `n : ℕ` from a section `variable` (`hjPhi`, `IsCoercivePhi`, `IsClosedHJSolution`, `IsGlobalHJSolution`) now bind `{n : ℕ}` themselves, which gives the same constants; one docstring sentence about "this file" is reworded. No proof changes, and no existing `Spec/`, `Interface/` or challenge file is edited. `HamBounds` stays in the library, since no statement uses it. The definition notes are `Bounded-Hamiltonian`, `Riesz-Covector-To-Vector`, `Bernstein-Coercivity`, `Viscous-HJ-Initial-Datum`, `Heat-Regular-Function`, `Viscous-HJ-Closed-Solution`, `Viscous-HJ-Global-Solution` and `Viscous-HJ-Bounded-Classical-Solution`. They need audits; this entry records no approval.
## 10 December 2026: new Dirichlet spectrum interface in `lean/PDEBase/Interface/`

Task `TAUCETI-DIRICHLET-SPECTRUM-INTERFACE` adds `lean/PDEBase/Interface/DirichletSpectrum.lean`
in `PDEBase.Elliptic` so downstream elliptic modules and challenges can reach the pinned TauCeti
spectral theory of divergence-form symmetric elliptic operators without importing `TauCeti`
directly (section 14 of `plan.md`):

- `abbrev` re-exports of TauCeti's `dirichletSolutionOperator`, `IsDirichletEigenvalue`, and
  `firstDirichletEigenvalue` (reusing `energyIntegrand`, `energyFormH1`, `energyFormH1L0`, and
  `IsWeakSolutionDirichlet` from `PDEBase.Interface.DirichletProblem`).
- Thin restatements for Evans, *Partial Differential Equations*, 2nd ed., Section 6.2 and Section
  6.5 — integral and homogeneous shifted-equation characterizations of Dirichlet eigenvalues
  (Definition, p. 323), solvability away from eigenvalues (Theorem 5, p. 323, sufficiency half),
  compactness, symmetry, and nonnegativity of the solution operator, reciprocal eigenvalue
  correspondence, positivity of Dirichlet eigenvalues, finite dimensionality of eigenspaces, the
  orthonormal eigenbasis and spectral expansion in `L²(Ω)` (Theorem 1, pp. 355–356), and
  attainment, positivity, minimality, Poincaré inequality, Rayleigh minimum principle, and optimal
  Poincaré constant for the principal eigenvalue (Theorem 2, pp. 356–357, without simplicity or
  eigenfunction positivity, which are absent upstream).

No existing `Spec/`, `Interface/`, or challenge declaration is modified. The three new `abbrev`
## 10 December 2026: new elliptic regularity interface module in `lean/PDEBase/Interface/`

Task `TAUCETI-ELLIPTIC-REGULARITY-INTERFACE` (2026-12-10) adds
`lean/PDEBase/Interface/EllipticRegularity.lean` in `PDEBase.Elliptic` so downstream elliptic
modules and challenges can reach the pinned TauCeti whole-space `H²`, interior `H²`, higher
interior `H^{k+2}`, and interior `C^∞` regularity results without importing `TauCeti` directly
(section 14 of `plan.md`):

- Reuses `UniformlyEllipticOn`, `energyFormH1`, and `IsWeakSolutionDirichlet` from
  `PDEBase.Interface.DirichletProblem`, together with `AnalysisBase.Sobolev.W1p`, `W1p0`, and `Wkp`
  from `AnalysisBase.Interface.Sobolev.WholeSpace`.
- Adds three `abbrev` re-exports in `PDEBase.Elliptic`: `matrixBilinearForm`,
  `HasWeakLineDerivOn`, and `divMatrixGradient`.
- Thin restatements for Evans, *Partial Differential Equations*, 2nd ed., Section 6.3.1 — whole-space
  `H²` regularity and quantitative second-derivative `L²` estimates for Lipschitz and constant
  uniformly elliptic coefficients (Theorem 1, p. 327, whole-space case), interior `H²_loc` membership
  for constant principal coefficients with bounded `b, c ∈ L^∞` (Theorem 1, p. 327, membership
  only), differentiation of constant-coefficient weak equations and interior `H^{k+2}_loc` membership
  for `b = 0, c = 0`, `F ∈ W^{k,2}` (Theorem 2, p. 332, membership only), interior `C^∞` smoothness
  and classical homogeneous representatives (Theorem 3, p. 334), and the classical Hessian formula
  for `divMatrixGradient`.

No existing `Spec/`, `Interface/` or challenge declaration is modified. The three new `abbrev`
definitions and all proposed statement notes await independent audit and owner approval; this entry
records no approval.

## 11 December 2026: the Lax–Oleinik semigroup of Tran's Chapter 7 moved into `Spec/`

- **Reason:** notes and challenges for Definitions 7.1 and 7.3 and Lemmas 7.2 and 7.4 of Tran,
  *Hamilton–Jacobi Equations: Theory and Applications* (`Tran2021`), as decided on 11 December
  2026 (section 17 of `docs/TRAN2021_PLAN.md`).
- **What moved:** `PDEBase.Control.laxOleinikSemigroup` (Definition 7.3), unchanged in name,
  namespace, binders, body and docstring, from `Control/LaxOleinikSemigroup.lean` into the new
  `lean/PDEBase/Spec/Control/LaxOleinikSemigroup.lean`, which the library module imports.
- **Depends on two other branches.** The new module imports `PDEBase.Spec.Control.CauchyValue`,
  the move of `cauchyValue` made for Chapter 2 (`tran/ch2-reconcile`), and the challenges import
  `PDEBase.Spec.Control.PeriodicTonelli`, the move of `IsPeriodicTonelli`, `lagAction` and
  `IsActionMinimizer` made for Appendix D (`docs/tran-appendix-notes`). Neither was on `main` when
  this was written; Chapter 2 has since landed and was merged in from `main`, and the appendix
  branch was merged in on 11 December 2026. `IsActionMinimizer` is defined once, in
  `PDEBase.Spec.Control.PeriodicTonelli`; this branch adds no definition of it, and its note
  `Action-Minimizer`, which both branches wrote, is kept as one note.
- **New challenges:** `Challenges/PDEBase/Control/LaxOleinikSemigroup` and
  `Challenges/PDEBase/Control/MinimizerSpeedBound`, with their configurations, each copying the
  signatures of its solution. No existing challenge changes. Written as text, without a build. The
  moved definition has a note, which is not approved; this entry records no approval.
## 11 December 2026: definitions of Tran's Appendices C to F moved into `Spec/`, unchanged

So that the proved results of Appendices C, D, E and F of Tran, *Hamilton–Jacobi Equations*, can be challenges (decisions of 11 December, section 17 of `docs/TRAN2021_PLAN.md`), the definitions their statements use were moved, each with the same name, namespace, binders and body, from library modules into `Spec/`. The library modules now import them. No definition changed, and no existing `Spec/` declaration changed meaning:

- `lean/AnalysisBase/Spec/Convex/Basic.lean` gains `AnalysisBase.Convex.ERealConvex`, from `AnalysisBase.Convex.ExtendedRealConvexity`, which now imports this file. The class `Cvx(ℝⁿ)` of Appendix C is defined with it.
- New `lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean`: `CvxClass`, `IsOrderReversingInvolution`, `convexEnvelopeInf`, `deltaFn`, `affineFn`, `euclideanLegendre` and `matMulVec`, from `AnalysisBase.Convex.LegendreCharacterizationLemmas.Basic` (Appendix C). The parameter maps `deltaToAffineMap` and `affineToDeltaMap` of Lemma C.8 stay in the library: they are defined by choice from the proof of Lemma C.6, so they can't be specification.
- New `lean/AnalysisBase/Spec/Convex/QuadraticSupConvolution.lean`: `quadraticSupConvolution` and `quadraticInfConvolution`, from `AnalysisBase.Convex.QuadraticSupConvolution` (Definition F.1).
- New `lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean`: the thirteen public definitions of `PDEBase.HamiltonJacobi.BoundaryViscosity` (Definition E.1, its state-constraint, Dirichlet and Neumann cases, and their forms on `ℝ`).
- New `lean/PDEBase/Spec/Control/Action.lean`: `Admissible`, from `PDEBase.Control.ActionValueBasics`, and `DxL` and `DvL`, from `PDEBase.Control.FirstVariation`. It imports `lean/PDEBase/Spec/Control/Path.lean` for `Euc` and `path` (see below).
- New `lean/PDEBase/Spec/Control/PeriodicTonelli.lean`: `IsPeriodicTonelli`, `lagAction` and `EquiAbsolutelyContinuousOnInterval`, from `PDEBase.Control.PeriodicActionCompactness`; `fixedEndpointValue`, from `PDEBase.Control.PeriodicActionMinimizers`; and `IsActionMinimizer` (Definition 7.1), `velOfMom` and `hamOfTonelli`, from `PDEBase.Control.MinimizerRegularity` (Appendix D).

The moves were made as text, without a build; the branch is built before it lands. Each moved definition has a note, and none is approved yet.

## 11 December 2026: `Euc` and `path` defined once, in `Spec/Control/Path.lean`

- **Reason:** Chapter 2's records, landed on `main` on 11 December, had already moved `PDEBase.Control.Euc` and `PDEBase.Control.path` from `Control/ActionValueBasics.lean` into `lean/PDEBase/Spec/Control/Path.lean`, and this branch had moved the same two definitions into `lean/PDEBase/Spec/Control/Action.lean`. Two declarations of one name can't be imported together, so on merging `main` the copies in `Action.lean` were deleted, and `Action.lean` now imports `Path.lean`.
- **Meaning unchanged:** both copies had the same name, namespace (`PDEBase.Control`), binders and body (`abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)` and `path x t ω s = x + ∫ σ in t..s, ω σ`); only the docstrings differed, and `Path.lean`'s is kept. Every statement that names them resolves to the same constant.
- **Merge of `Control/ActionValueBasics.lean`:** `main` kept `Admissible` there and this branch moved it to `Action.lean`; the merged file keeps it only in `Action.lean`, which it imports.

No other declaration is defined on both sides. This entry records no approval.
## 11 December 2026: definitions of Tran's Chapters 5 and 6 moved into `Spec/`

- **Reason:** notes and challenges for the proved items of Chapters 5 and 6 of Tran,
  *Hamilton–Jacobi Equations: Theory and Applications* (`Tran2021`), as decided on 11 December
  2026 (section 17 of `docs/TRAN2021_PLAN.md`). Their statements use these definitions, a challenge
  may import only Mathlib, `Spec/` and `Interface/`, and the coherence gate requires a definition
  that a note cites or a statement uses to be in `Spec/`.
- **What moved:** each declaration keeps its full name, namespace, binders, body and docstring;
  only its module changed. The original module imports the new `Spec/` module, and every lemma and
  proof stays where it was. No existing `Spec/`, `Interface/` or challenge declaration changes.
- **New modules and their declarations:**
  - `lean/AnalysisBase/Spec/FunctionalAnalysis/AlmostPeriodic.lean`:
    `AnalysisBase.FunctionalAnalysis.translate` and `IsAlmostPeriodic` (Definition 5.1), from
    `FunctionalAnalysis/AlmostPeriodic.lean`.
  - `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean`:
    `PDEBase.HamiltonJacobi.translateInSpace` and `IsAlmostPeriodicInSpace` (Definition 5.3), from
    `HamiltonJacobi/AlmostPeriodicHamiltonian.lean`.
  - `lean/PDEBase/Spec/HamiltonJacobi/EvaluationCones.lean`:
    `PDEBase.HamiltonJacobi.IsPeriodicContinuousOnBall`, `PeriodicContinuousBall`,
    `evalHamiltonian`, `evalSet`, `evalCone`, `evalSetZero` and `evalConeZero` (Sections 6.1 and
    6.2), from `HamiltonJacobi/EvaluationCones.lean`. One change of form: the three closure
    proofs of the submodule `PeriodicContinuousBall` (`zero_mem'`, `add_mem'`, `smul_mem'`) called
    private lemmas of the library file, which a `Spec/` module can't reach, and are now written
    inline (`rfl`, `congrArg₂ (· + ·)`, `congrArg (c • ·)`). They are proofs of membership, so
    the carrier, and the meaning, are unchanged.
- **Taken from the Chapter 2 branch:** `lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean`
  and the matching edit of `HamiltonJacobi/LagrangianOfHamiltonian.lean` are byte-for-byte the move
  of `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian` recorded above for Chapter 2 (branches
  `claude/tran-ch2-notes-b1bc62` and `tran/ch2-reconcile`), so the two branches merge cleanly. The
  challenge of Lemma 6.14 and Theorem 6.27 needs it, and its note `Lagrangian-Of-Hamiltonian` is on
  the Chapter 2 branch, which therefore lands first.
- **New challenges:** `Challenges/AnalysisBase/FunctionalAnalysis/AlmostPeriodic`,
  `Challenges/AnalysisBase/FunctionalAnalysis/PeriodicIntegralBound`,
  `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicHamiltonian`,
  `Challenges/PDEBase/HamiltonJacobi/EvaluationCones` and
  `Challenges/PDEBase/HamiltonJacobi/ActionInequality`, each with its configuration and each
  copying the signatures of its solution. They are new, so no existing challenge changed. The
  moves were made as text, without a build; the branch is built before it lands. Each moved
  definition has a note, and none is approved; this entry records no approval.
## 11 December 2026: two new `Spec/` modules for Chapter 4 of Tran's book

Chapter 4 (the cell problem, the effective Hamiltonian, periodic homogenization and the explicit correctors) was proved proof-first, and its statements need library challenges, which may import only Mathlib, `Spec/` and `Interface/`. The definitions those statements use move into two new modules. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean`: `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian`, `IsCellSolution`, `IsCellConstant` (from `HamiltonJacobi/CellProblem.lean`), `quadraticPotentialHamiltonian`, `normPotentialHamiltonian` (from `HamiltonJacobi/EffectiveHamiltonianOneDim.lean`), all unchanged, and `effectiveHamiltonian`.
- `lean/PDEBase/Spec/HamiltonJacobi/CorrectorExamples.lean`: `correctorPotentialCos`, `correctorEx2V1`, `correctorEx2V2`, `correctorEx3V1`, `correctorEx3V2` (from `HamiltonJacobi/CorrectorExamples/NonuniquenessExamples.lean`), unchanged, and `cosPrim`, which was `private` there and is now public under the same short name, because `correctorEx2V1` and `correctorEx3V1` are written with it.

`effectiveHamiltonian` keeps its name, its arguments and its value, but not its body. It was `(hH.existsUnique_isCellConstant p).exists.choose`, which uses Theorem 4.3, and a `Spec/` module cannot contain that theorem. It is now `Classical.epsilon (IsCellConstant H p)`, and the argument `hH : IsPeriodicCoerciveHamiltonian H` stays (as `_hH`), so every statement about `H̄` still reads `effectiveHamiltonian hH p` and no call site changes. Under `hH` a cell constant exists and is unique, so the value is that constant, as before: `isCellConstant_effectiveHamiltonian`, whose proof changes from `choose_spec` to `Classical.epsilon_spec`, and `effectiveHamiltonian_eq_of_isCellConstant` say so.

Two library files also change their public statements without changing their meaning: in `HamiltonJacobi/EffectiveHamiltonianLargeTime.lean` and `HamiltonJacobi/PeriodicHomogenization.lean` the targets wrote `Eu n` for a `private abbrev Eu n := EuclideanSpace ℝ (Fin n)`, which a challenge cannot name, so their signatures now write `EuclideanSpace ℝ (Fin n)`. Proofs are unchanged. The definitions await their notes' audits; this entry records no approval.
## 11 December 2026: `lean/AnalysisBase/Interface/NewtonianKernel.lean`, new

Branch `claude/bd-proofs` (direct proof of `bd_compact_embedding`, ruling R24) needs a fundamental solution of `-Δ` on `E d` for every `d ≥ 2` inside `AnalysisBase`, for the translation estimate of fields of bounded deformation. The library reaches TauCeti only through `Interface/`, and `AnalysisBase` cannot import `PDEBase/Interface/Potential.lean` (layering), so this new `Interface/` module restates in `AnalysisBase.Newtonian` the upstream results `TauCeti.newtonianKernel`, `TauCeti.planarNewtonianKernel`, their local integrability and that of their gradients, integration by parts across the pole, and regularity and Poisson's equation for the potential of a compactly supported source. It adds no definition and no proof beyond the upstream term. No existing `Spec/`, `Interface/` or challenge file changes. This entry records no approval.
## 11 December 2026: `Challenges/NumericsBase/Schemes/MonotoneSchemes.lean`, projections that reach every grid point

Codex's audit of `Monotone-Scheme-Convergence` (11 December, [comparison](../reviews/Monotone-Scheme-Convergence.codex.comparison.md)) objected to the hypothesis `hπ_fix : ∀ k, ∀ x ∈ X k ∩ U, π k x = x` of `monotoneScheme_limit_isStaticViscositySolution` (Tran, Theorem 3.16), which the book doesn't have: a shifted rounding satisfies (3.31) and fixes no grid point. With the owner's approval of 11 December, the target now has the weaker hypothesis `hπ_onto : ∀ k, ∀ z ∈ X k ∩ U, ∃ x ∈ U, π k x = z`.

- Fixing the grid points implies reaching them, so the new target implies the old one, and it covers the shifted rounding.
- The book's proof uses the hypothesis without stating it, when it locates the discrete maxima near `y` (`chapter3-HJ.tex`, lines 874–878). The restriction that remains is finding `TRAN-THM-3-16-PROJECTION-ONTO` in `paper_registry/Tran2021.toml`, of kind deviation.
- The proof gains the lemma `eventually_abs_sub_lt_on_grid`: for a grid point `z = π k x`, `dist x z < δ k`, and `u` is uniformly continuous on a compact neighbourhood of the ball, so `u_k → u` uniformly on the grid points of a closed ball in `U`.

This entry records no approval: the note `Monotone-Scheme-Convergence` needs new audits.
## 12 December 2026: `lean/PDEBase/Spec/Control/PeriodicTonelli.lean`, minimizers on the torus with integrable action

Antigravity's audits of `Action-Minimizer`, `Fixed-Endpoint-Value` and `Action-Minimizer-Speed-Bound` (12 December, [comparison](../reviews/Action-Minimizer.antigravity.comparison.md), [comparison](../reviews/Fixed-Endpoint-Value.antigravity.comparison.md), [comparison](../reviews/Action-Minimizer-Speed-Bound.antigravity.comparison.md)) found that the two definitions did not say what Tran says (Definition 7.1, `chapter-weakkam.tex`, lines 102–109; Lemma D.2, `appendix-minimizers.tex`, lines 59–66):

- `IsActionMinimizer` compared a path only with paths ending at the same point of `ℝⁿ`, where the book compares it with every curve ending at the same point of the torus. For `n = 1`, `T = 1`, `L = v² / 2`, `x₀ = 0`, the velocity `ω ≡ 1` satisfied it, although the constant curve has the same endpoints on the torus and less action.
- Neither definition required the action integrand to be integrable, so a velocity of infinite action counted with Lean's value `0` for a non-integrable integral. For `L(y, v) = v⁴ + 1`, `fixedEndpointValue L 1 0 0` was `0` instead of `1`, and the true minimizer `ω ≡ 0` was not an `IsActionMinimizer`. For `T < 0` the comparison was reversed.

The changes:

- `IsActionMinimizer L T x₀ ω` is now `0 < T ∧ Admissible 2 T 0 ω ∧ IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T ∧ ∀ ω', Admissible 2 T 0 ω' → IntervalIntegrable (…ω'…) volume 0 T → (∃ k : Fin n → ℤ, path x₀ 0 ω' T = path x₀ 0 ω T + WithLp.toLp 2 (fun i => (k i : ℝ))) → lagAction L T x₀ ω ≤ lagAction L T x₀ ω'`. Competitors end at the same point of the torus, the integrability is as in `CauchyAdmissible`, and `T > 0` is the book's. For a periodic Tonelli Lagrangian this is Definition 7.1, and the docstring now says why.
- `fixedEndpointValue L T x₀ x₁` now takes its infimum over velocities with an integrable action integrand as well. Both endpoints stay fixed in `ℝⁿ`, which Antigravity accepted as a disclosed difference; the docstring now says so, and says that the value has no meaning for `T ≤ 0`, which every theorem excludes.

Under `IsPeriodicTonelli L θ` and `T > 0` every `L²` velocity has an integrable action integrand (`intervalIntegrable_lag_path`), so `fixedEndpointValue` has the same value as before there, and the proofs of Lemmas D.2 and D.4 and Theorem D.1 change only in how they build elements of the infimum's index set. The private `IsLiftMinimizer` of `PDEBase.Control.MinimizerRegularity` is the former `IsActionMinimizer`; an `IsActionMinimizer` is one (`isLiftMinimizer_of_isActionMinimizer`), so the proofs of Theorem D.6 and of `minimizer_speed_bound` are unchanged.

Challenges:

- `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean`: `isActionMinimizer_of_initialCost` gains the hypotheses `hL : IsPeriodicTonelli L θ`, `hT : 0 < T` and `hgper : AnalysisBase.Domains.IsPeriodic g`, which Theorem D.1 of the book has (its `L` and `g` are on the torus, and `T > 0`). Its conclusion is now stronger, minimality against paths ending at the same point of the torus, and that needs them: a competitor ending at `x₁ + k` is a competitor of the initial-cost problem from `x₀ - k`, with the same action and the same cost only because `L` and `g` are periodic. The docstring of `minimizer_regularity` no longer says "fixed-endpoint".
- `Challenges/PDEBase/Control/MinimizerSpeedBound.lean`: the docstring of `minimizer_speed_bound` claimed that `D = √n` covers the torus, which is false (for `L = (v - 10)² / 2` on `𝕋¹` the minimizer from `0` has displacement `10`); it now calls the theorem Lemma 7.2 with a bound on the displacement. A new target, `minimizer_speed_bound_torus`, is Lemma 7.2 itself, with no bound on the displacement, proved in the new module `PDEBase.Control.MinimizerSpeedBoundTorus` (which the configuration now names as the solution module) from `minimizer_displacement_bound`.

This entry records no approval: the notes `Action-Minimizer`, `Fixed-Endpoint-Value`, `Action-Minimizer-Speed-Bound`, `Periodic-Action-Minimizer-Regularity` and `Fixed-Endpoint-Value-Lower-Semicontinuous` need new audits.

## 11 December 2026: `lean/MFG/Spec/Systems/ExtendedInverse.lean`, new

Task EXTENDED-INVERSE-MONOTONE (branch `feat/harvest-dec11`) states its targets about the extended inverse of a coupling, and its challenge `Challenges/MFG/Systems/ExtendedInverse.lean` may import only `Spec/`. This new module holds the two definitions the targets use, `MFG.Systems.IsExtendedInverse` and `MFG.Systems.extendedInverse`, moved unchanged from the solution module. No existing `Spec/`, `Interface/` or challenge declaration changes. This entry records no approval: the note `Extended-Inverse` needs audits.
## 12 December 2026: five PDEBase challenges, after Codex's objections

Branch `fix/codex-objections-pde` answers Codex's failed audits of five notes (each comparison is `reviews/<Note>.codex.comparison.md`). No `Spec/` or `Interface/` file changes. This entry records no approval: all five notes need new audits.

- `Challenges/PDEBase/Elliptic/W2pContinuousCoefficients.lean` (`Elliptic-Interior-W2p-Estimate-Modulus`): in `interior_w2p_estimate_of_modulus`, `hmod` now takes the limit of the modulus over `nhdsWithin 0 (Set.Ioi 0)` instead of `Set.Ici 0`. The old filter contained the endpoint and forced `ω(0) = 0`, which the note (and Gilbarg–Trudinger) doesn't assume. The new hypothesis is weaker, so the theorem is stronger; the proof treats `x = y` directly.
- `Challenges/PDEBase/FokkerPlanck/PowerIteration.lean` (`Fokker-Planck-Power-Differential-Inequality`): two targets added, `fokker_planck_power_diff_ineq_one_top` and `fokker_planck_power_diff_ineq_top_one`, the endpoint pairs `(p, q) = (1, ∞)` and `(∞, 1)` of GPV Proposition 4.12 that the real-exponent target left out, with the same constants and the `L^∞` norm as `eLpNorm · ⊤` on the cell. `fokker_planck_power_diff_ineq` is unchanged.
- Same file (`Fokker-Planck-Power-Sobolev-Interpolation`): `fokker_planck_power_sobolev_interpolation` gains `hf_diff` (`m ^ (βnext / 2)` differentiable) and `hf_grad` (`‖∇(m ^ (βnext / 2))‖²` integrable on the cell). Without them the gradient and the energy integral could be Mathlib's junk `0`, so the statement read as mathematics wasn't GPV Lemma 4.14, where `m` is smooth and the energy genuine. They are added hypotheses, but ones the book's smooth positive densities satisfy, and the proof doesn't use them; the only caller, `fokker_planck_power_iteration`, supplies them from `m > 0` and `m(·, t) ∈ C²`.
- `Challenges/PDEBase/HamiltonJacobi/SubsolutionControlBound.lean` (`Subsolution-Control-Bound`): target added, `subsolution_control_bound_top`, the endpoint `p = ∞` of GPV Proposition 3.12, `u(t, x) ≤ M_T + (T - t) M` when `|V| ≤ M`. The existing targets are unchanged.
- `Challenges/PDEBase/HamiltonJacobi/SubsolutionIntegralIdentity.lean` (`Subsolution-Integral-Identity`): `gpv_lemma_3_17_printed_false` is restated as the negation of the printed display of GPV Lemma 3.17 under all of the lemma's hypotheses (with `γ > 1`, in dimension 1). The old target exhibited a function satisfying (3.27) only at `t = 0`, which isn't a subsolution on any time interval, so it didn't refute the lemma. The new witness, `u = 6 + 5 sin(2πx)` and `V = -20π² sin(2πx) - 50π² cos²(2πx)`, is a subsolution at every time. The new statement is stronger than the old one.

## 11 December 2026: `lean/AnalysisBase/Interface/Lp/Iterated.lean`, new

Task `CYLINDER-SLICEWISE-SOBOLEV` adds `lean/AnalysisBase/Interface/Lp/Iterated.lean` in namespace `AnalysisBase.Lp` thinly restating `MeasureTheory.AEStronglyMeasurable.eLpNorm_prod_right` (`aestronglyMeasurable_eLpNorm_prod_right`) and `TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm` (`eLpNorm_prod_eq_eLpNorm_eLpNorm`) from pinned TauCeti revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`, so library modules in `AnalysisBase.Sobolev` can characterize cylinder `L^p` norms slicewise for every `1 ≤ p ≤ ∞` (including the endpoint `p = ∞`) without importing TauCeti directly (section 14 of `plan.md`). No new definitions are introduced, no existing `Spec/`, `Interface/`, or challenge file is modified, and this entry records no approval.

## 12 December 2026: eight new `Spec/` modules for the weak power-growth estimates

Branch `claude/fgu-weak-def-notes` restores three MFG notes that the landing of Ferreira–Gomes–Ucer Theorem 3 left out, `Power-Growth-Coercivity-Bounds`, `Uniform-Estimates-Split-Constant` and `Uniform-Estimates-Split-Constant-Regularizer`, as the owner decided on 12 December 2026. Their statements use library definitions that had no notes, and the landing gate requires a definition note's declarations to live in `Spec/` or `Interface/`. These definitions move, under their names and namespaces, into new modules, and each production module they left imports its new `Spec/` module. No existing `Spec/`, `Interface/` or challenge file changes. Where a definition needs a proved result in order to elaborate, its `Spec/` module reaches the proved module through a new `Interface/` module that only re-exports it, as `Spec/Sobolev/Torus` reaches proved domain results through `Interface/Domains`: `lean/MFG/Interface/Systems/PowerGrowth.lean`, `lean/MFG/Interface/Weak/PowerGrowthPairing.lean`, `lean/AnalysisBase/Interface/Lp/DualityPower.lean` and `lean/AnalysisBase/Interface/Sobolev/TorusFlux.lean`. None of the re-exported modules imports the specification it serves.

- `lean/MFG/Spec/Systems/PowerGrowth.lean`: `Point`, `Field`, `Gradient`, `IsPeriodic`, `UnitCube`, `cubeMeasure`, `MemLpPer`, `dotFunctional`, `betaBar`, `gammaBar`, `betaBar'`, `RegularityH`, `HypothesisMonotone`, `HypothesisPowerGrowth` and `simpleFlux` from `MFG/Systems/PowerGrowth.lean`, and `Hfin` from `MFG/Systems/PowerGrowthBoundary.lean`. Mathlib only. In `Hfin`, `Ioi` is written `Set.Ioi`, the same constant.
- `lean/MFG/Spec/Weak/PowerGrowthSpace.lean`: `X`, `K`, `densityRep`, `valueRep`, `gradientRep` and the instances `densityExponentFact` and `gradientExponentFact` from `MFG/Weak/PowerGrowthSpace.lean`.
- `lean/MFG/Spec/Weak/PowerGrowthOperator.lean`: `A` from `MFG/Weak/PowerGrowthOperator.lean`, `valueRegularizer` and `regularizedOperator` from `MFG/Weak/PowerGrowthRegularized.lean`, and `CoercivityBounds` from `MFG/Weak/PowerGrowthAprioriSplit.lean`. The definition of `A` needs the proved pairing `exists_operator_functional`, so the lemmas before `A` in `PowerGrowthOperator.lean` move unchanged to the new production module `MFG/Weak/PowerGrowthPairing.lean`.
- `lean/AnalysisBase/Spec/Monotone/PowerMap.lean`: `powerMap` from `Monotone/PowerMap.lean`.
- `lean/AnalysisBase/Spec/Lp/DualityMap.lean`: `dualityMap` and the lemma `memLp_dualityPower` that it needs in order to elaborate, from `Lp/DualityMap.lean`.
- `lean/AnalysisBase/Spec/Sobolev/TorusGradientField.lean`: `gradientField` from `Sobolev/Torus.lean`.
- `lean/AnalysisBase/Spec/Sobolev/TorusRegularizerIso.lean`: `regularizerIso` from `Sobolev/TorusRegularizerIsotropic.lean`, with the helpers its definition needs. Those helpers were private there and become public here under new names: `pairing` is `isoPairing`, `flux` is `isoFluxCoord`, `isoFlux` keeps its name, and the lemmas `memLp_flux`, `continuous_flux`, `abs_flux_le` and `flux_growth` are `memLp_isoFluxCoord`, `continuous_isoFluxCoord`, `abs_isoFluxCoord_le` and `isoFluxCoord_growth`. Their statements and proofs are otherwise unchanged, and the private lemmas left behind refer to the new names.

New definition notes: `Power-Growth-Coordinate-Setting`, `Power-Growth-Exponents`, `Power-Growth-Regularity-H1`, `Power-Growth-Monotone-Hypothesis`, `Power-Growth-Hypothesis`, `Power-Growth-Boundary-Extensions`, `Power-Growth-Product-Space`, `Power-Growth-MFG-Operator`, `Power-Growth-Value-Regularizer`, `Power-Map`, `Lp-Duality-Map`, `Torus-Gradient-Field` and `Torus-Isotropic-Regularizer`. All of them, and the three restored notes, need audits; this entry records no approval.
## 12 December 2026: three challenges of `feat/harvest-dec11`, after Codex's objections

Branch `feat/harvest-dec11` answers Codex's failed audits of nine notes (commit `a0fc7e684`; each comparison is `reviews/<Note>.codex.comparison.md`). The three challenges below are new on this branch and not yet on `main`, but they were audited, so the changes are recorded here. No `Spec/` or `Interface/` file changes. This entry records no approval: the notes need new audits.

- `Challenges/MFG/Systems/ExtendedInverse.lean` (`Extended-Inverse-Properties`): the five qualitative targets `existsUnique_isExtendedInverse`, `g_extendedInverse`, `monotone_extendedInverse`, `continuous_extendedInverse` and `complementarity_iff_eq_extendedInverse` lose `β`, `hβ : 0 < β` and the two-sided power growth `hg_growth`, which they replace by `hg_unbdd : ¬BddAbove (g '' Set.Ici 0)`. Power growth implies unboundedness (`MFG.Systems.not_bddAbove_of_rpow_growth`), so the new targets imply the old ones, and they cover couplings such as `exp`, which have no power upper bound; the task asked for exactly this hypothesis. `extendedInverse_rpow_bounds` is unchanged.
- `Challenges/AnalysisBase/Lp/NormRpowIntegral.lean` (`Lp-Norm-Rpow-Integral`): `lp_norm_rpow_eq_integral` and `memLp_of_norm_rpow_integrable` take `0 < r` instead of `1 ≤ r`. Both hold for every finite positive exponent, as the task asked; the weaker hypothesis makes them stronger.
- `Challenges/AnalysisBase/Monotone/StrictUniqueness.lean` (`Coercive-Of-Rpow-Lower-Bound-At-Point`): `isCoerciveOperator_of_rpow_lower_bound_at` loses `hC₁ : 0 ≤ C₁` and `hC₀ : 0 ≤ C₀`. Replacing the error constants by their positive parts only weakens the lower bound, so the theorem holds for any real `C₁`, `C₀`, and the new target implies the old one.
## 12 December 2026: uniform variation bound in `TD2WeakStar` of AshrafyanGomes2026

- `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` and its copy
  in `Spec/Definitions.lean` (`AG-TD2-Weak-Star`): `CrowdCollision.TD2WeakStar` gains the clause
  `∃ C : ENNReal, C < ⊤ ∧ ∀ n, (μs n).variation Set.univ ≤ C`. The paper defines weak-*
  convergence in `𝓜(Ω; ℝ²)` in duality with `C₀(Ω; ℝ²)` (Section 2, lines 400–401), and the
  predicate tested only against continuous fields with compact support in `Ω`, with no bound on the
  variations: that is vague convergence, strictly weaker. Codex's audit gave the counterexample
  `ψₙ = (n+2)² max(x − 1 + 1/(n+2), 0)` on `(0,1)²`, which converges vaguely to `0` while its
  pairing with `(0, x(1−x)y(1−y)) ∈ C₀` tends to `+∞`. With the bound, density of `C_c` in `C₀`
  makes the predicate equivalent to the paper's weak-* convergence, and uniform boundedness gives
  the converse. The definition is stronger, so `relaxed_closedness`, `relaxed_compactness` and
  `strict_recovery`, which conclude it, are stronger; each already bounds the variations, and the
  proofs supply the bound. The docstring now says weak-* convergence. This replaces the docstring
  change of 11 December 2026.
## 12 December 2026: `lean/PDEBase/Spec/HamiltonJacobi/DiscountedCell.lean`, new, for Section 4.7 of Tran's book

Packets `TRAN-DISCOUNTED-CELL-ESTIMATES` and `TRAN-HOMOGENIZATION-EXISTENCE` were proved proof-first, and their statements need library challenges, which may import only Mathlib, `Spec/` and `Interface/`. With the owner's approval of 12 December 2026, the one definition those statements use that was outside `Spec/` moves into a new module, as the Chapter 4 entry of 11 December did. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/PDEBase/Spec/HamiltonJacobi/DiscountedCell.lean`: `PDEBase.HamiltonJacobi.discountedCellSolution` (from `HamiltonJacobi/DiscountedCellEstimates.lean`), the discounted cell solution `v^λ(·, p)` of `chapter-periodic.tex`, line 2434.

`discountedCellSolution` keeps its name, its arguments and its value, but not its body. It was `if h : 0 < lam then (hH.existsUnique_discounted_solution p h).exists.choose else 0`, which uses the uniqueness theorem of the same file, and a `Spec/` module cannot contain that theorem. It is now `if 0 < lam then Classical.epsilon (fun v => Continuous v ∧ Bornology.IsBounded (Set.range v) ∧ IsStaticViscositySolution Set.univ (fun y r q => lam * r + H y (p + q)) v) else 0`, and the argument `hH : IsPeriodicCoerciveHamiltonian H` stays (as `_hH`), so no call site changes. For `lam > 0` a bounded continuous solution exists and is unique under `hH`, so the value is that solution, as before: the private lemma `discountedCellSolution_spec`, whose proof changes from `choose_spec` to `Classical.epsilon_spec`, and the public `eq_discountedCellSolution` say so. `DiscountedCellEstimates.lean` now imports the new module; nothing else imports it.

Two library files also change their public statements without changing their meaning: in `HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean` and `HamiltonJacobi/PeriodicHomogenizationExistence.lean` the five target theorems wrote `Eu n` for a `private abbrev Eu n := EuclideanSpace ℝ (Fin n)`, which a challenge cannot name, so their signatures now write `EuclideanSpace ℝ (Fin n)`. Proofs are unchanged. This entry records no approval.

## 13 December 2026: `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicCell.lean`, new, for Chapter 5 of Tran's book

Every result of Tran's book is to be stated for `v0.1` (owner's decision of 13 December 2026), and the statements of Chapter 5 need the standing assumptions and the effective Hamiltonian of the chapter in a challenge, which may import only Mathlib, `Spec/` and `Interface/`. Following the Chapter 4 entries of 11 and 12 December, the four definitions move into a new module. No existing `Spec/`, `Interface/` or challenge file is edited.

- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian` (from `HamiltonJacobi/AlmostPeriodicDiscounted.lean`), unchanged.
- `PDEBase.HamiltonJacobi.IsAlmostPeriodicApproxCorrector` and `PDEBase.HamiltonJacobi.IsAlmostPeriodicCellConstant` (from `HamiltonJacobi/AlmostPeriodicCell.lean`), unchanged.
- `PDEBase.HamiltonJacobi.almostPeriodicEffectiveHamiltonian` (from `HamiltonJacobi/AlmostPeriodicCell.lean`) keeps its name, its arguments and its value, but not its body. It was `(hH.existsUnique_isAlmostPeriodicCellConstant p).exists.choose`, which uses Theorem 5.7, and a `Spec/` module cannot contain that theorem. It is now `Classical.epsilon (IsAlmostPeriodicCellConstant H p)`, and the argument `hH` stays (as `_hH`), so no call site changes. Under `hH` exactly one cell constant exists, so the value is that constant, as before: the proof of `isAlmostPeriodicCellConstant_almostPeriodicEffectiveHamiltonian` changes from `choose_spec` to `Classical.epsilon_spec`, and `almostPeriodicEffectiveHamiltonian_eq_of_isAlmostPeriodicCellConstant` is unchanged.

`AlmostPeriodicDiscounted.lean` now imports the new module. The three library modules of Chapter 5 build. This entry records no approval.

## 13 December 2026: `lean/PDEBase/Spec/HamiltonJacobi/RadialWells.lean` and `HomogenizationRate.lean`, new, for Sections 4.6 and 4.7 of Tran's book

Two new `Spec/` modules, for the statements of Theorem 4.35 and Theorems 4.37 and 4.40 of Tran's book (owner's decision of 13 December 2026 that every result of the book is stated for `v0.1`). No existing `Spec/`, `Interface/` or challenge file is edited.

- `RadialWells.lean` defines `PDEBase.HamiltonJacobi.IsRadialWellProfile` (the profile `φ` with `m` wells of display `eq: H bar nonconvex general radial 1`) and `PDEBase.HamiltonJacobi.IsRadialWellBranches` (its monotone branches `φ₀, …, φ₂ₘ`).
- `HomogenizationRate.lean` defines `PDEBase.HamiltonJacobi.IsBoundedLipschitzOnStrips`, the class of functions bounded and Lipschitz on every strip `[0, T] × ℝⁿ`, which names the hypotheses written out in `homogenization_cauchy` (Theorem 4.7) so that the rate theorems can state them once per function.

This entry records no approval.

## 13 December 2026: `lean/PDEBase/Spec/HamiltonJacobi/FlatParts.lean`, new, for Section 4.4.2 of Tran's book

Theorem 4.23 and Example 4.25 were proved in `HamiltonJacobi/EffectiveHamiltonianFlatParts.lean` without a challenge, since their conclusion uses `PDEBase.HamiltonJacobi.HasFlatPartAtMin` (Definition 4.22), which was defined there. The definition moves, unchanged, into the new module, which that file now imports, and a new challenge `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianFlatParts.lean` copies the six proved statements. No existing `Spec/`, `Interface/` or challenge file is edited, and no proof changes. This entry records no approval.

## 13 December 2026: `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean`, new, for Sections 6.3, 6.4 and Appendix G of Tran's book

A new `Spec/` module for the statements of Theorems 6.17, 6.22 and 6.26, Corollaries 6.18 and 6.21, Lemma 6.23 and Lemmas G.1 and G.2. It defines `PDEBase.HamiltonJacobi.IsTonelliHamiltonian` (condition `eq: H Tonelli`), `PDEBase.HamiltonJacobi.IsBackwardCharacteristic` (the curves of Theorem 6.11, with the action written with `lagrangianOfHamiltonian` and asked to be integrable) and `PDEBase.HamiltonJacobi.IsGlobalCharacteristic` (display `global-chara` of Appendix G). No existing `Spec/`, `Interface/` or challenge file is edited. This entry records no approval.
## 13 December 2026: `lean/PDEBase/Spec/Control/LagrangianFlow.lean` and `MatherMeasures.lean`, new, for Chapter 7 batch C of Tran's book

Two new `Spec/` modules for the statements of batch C of `docs/proposals/TRAN-CH7-STATEMENTS.md` (the flow and the measures: Lemmas 7.12, 7.13, 7.17, 7.20 corrected, Theorems 7.9, 7.14–7.16, 7.18, 7.19, 7.21, 7.45 and four project lemmas on the flow), with the definitions of sections 1.1–1.5 of that proposal, which the owner accepted on 13 December 2026. No existing `Spec/`, `Interface/` or challenge file is edited.

- `LagrangianFlow.lean` defines `PDEBase.Control.IsEulerLagrangeCurve`, `eulerLagrangeFlow`, `TorusPhase`, `torusPhaseLift`, `torusPhaseProj`, `torusLagrangian` and `torusEulerLagrangeFlow`. The proposal put them in `PDEBase/Spec/Control/EulerLagrangeFlow.lean`, which already holds `IsCalibratedOn`; a new module beside it leaves that file, which an objection fix may still change, untouched. The definitions are the proposal's.
- `MatherMeasures.lean` defines `PDEBase.Control.IsFlowInvariant` (Definition 7.8, as measure preservation of every time-`t` map), `IsClosedMeasure` (the holonomic class, with the integrability of `|v|`, owner's decision 3), `IsMatherMeasure` (Definition 7.11), `matherSetTorus`, `matherSet` and `projectedMatherSet`, as the proposal wrote them.

The flow targets (`Challenges/PDEBase/Control/EulerLagrangeFlow.lean`: existence and uniqueness of Euler–Lagrange curves, the group law, continuity, periodicity) are stated so that the flow is known not to be its default value, the identity, before any measure statement (`Challenges/PDEBase/Control/MatherMeasures.lean`). This entry records no approval.

## 12 December 2026: docstrings of two Tran Chapter 4 challenges, after Antigravity's objections

Branch `fix/tran-objections` answers Antigravity's failed audits of `Periodic-Homogenization-Oscillating-Uniform` and `Effective-Hamiltonian-Large-Time-Periodic` (`reviews/<Note>.antigravity.comparison.md`, and the findings in `comms/periodic-homogenization-oscillating-uniform-audit/` and `comms/effective-hamiltonian-large-time-periodic-audit/`). Only docstrings change, identically in each challenge and its library proof; no signature, definition or proof changes, so the fingerprints are unchanged.

- `Challenges/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean`, `exists_uniform_lipschitz_solution_oscillating`: the docstring said the proof never uses "Theorem 1.36's `H`-Lipschitz structure condition", as though Step 1 of Theorem 4.7 quoted Theorem 1.36. It quotes Theorem 1.38 (`a priori estimate gives uniqueness`, `chapter1-HJ.tex`, line 1911), which has no such condition. The docstring now names Theorem 1.38 and says that the constants depend on `H` and the Lipschitz constant `K` of `u₀`, not on `u₀` itself.
- `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean`, `IsPeriodicCoerciveHamiltonian.periodic_of_shifted_solution`: the docstring cited Theorem 4.12 as the source. The book poses that problem on the torus and states no such lemma, so the docstring now calls it a project lemma with no printed source, and says that coercivity of `H` is not used.

## 13 December 2026: `lean/AnalysisBase/Spec/Convex/Bregman.lean`, new

Task CONVEX-BREGMAN-DIVERGENCE (branch `feat/pilot-sonnet-a`) states its targets about the Bregman divergence, and its challenge `Challenges/AnalysisBase/Convex/Bregman.lean` may import only `Spec/`. This new module holds the one definition the targets use, `AnalysisBase.Convex.bregman`. No existing `Spec/`, `Interface/` or challenge declaration changes. This entry records no approval: the note `Bregman-Divergence` needs audits.
## 13 December 2026: `lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean`, `IsStandardMollifier` support in the open ball

The module is new on branch `statements/tran-ch7-d` (Tran's Chapter 7, batch D). Codex's audit of `Standard-Mollifier` (`reviews/Standard-Mollifier.codex.comparison.md`) found that the book does define a standard mollifier, in `appendix-HJ-notions.tex`, lines 146–149, with support in the open ball `B(0, 1)` (line 60), while the definition asked for `tsupport ρ ⊆ Metric.closedBall 0 1`, which also admits the full-radius bump. The condition is now `tsupport ρ ⊆ Metric.ball 0 1`, as the book prints it, and the docstring cites the appendix. The hypothesis `hρ` of `regularizedCauchy_gradient_bound` and `regularizedCauchy_sub_le` in `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean` is therefore stronger, and the two targets are the book's Lemmas 7.25 and 7.26 for exactly the book's class of mollifiers; their text is unchanged. This entry records no approval.
## 13 December 2026: docstrings of two Tran challenges, after Antigravity's and Codex's objections

Branch `fix/tran-objections-c` finishes the answers to the failed audits of `Cauchy-Existence-Perron-Given-Constants` and `Static-Viscosity-Supersolution-Stability` (`reviews/<Note>.antigravity.comparison.md` and `reviews/<Note>.codex.comparison.md`). The notes were corrected earlier (commits `d4c119f6c` and `3d226d45e`), but the docstrings still carried two of the claims objected to. Only docstrings change, identically in each challenge and its library proof; no signature, definition or proof changes, so the fingerprints are unchanged.

- `Challenges/PDEBase/HamiltonJacobi/CauchyExistenceLipschitzData.lean`, `exists_viscositySolution_cauchy_of_constants`: the docstring cited Tran's Theorem 1.36, existence part, as the source, and the library file's module docstring called the lemma the "Theorem 1.36 existence assembly". The book states no such result and its proof is not this one (it uses the comparison principle, under the structure condition), so both now call it a project lemma with no printed source, related to Theorem 1.36, proved by the project's Lipschitz-in-`x` Perron construction with the barriers of Theorem 1.34.
- `Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean`, `isStaticViscositySupersolution_of_tendstoLocallyUniformly`: the "by stability results" sentence of the proof of Theorem 4.3 is on line 321 of `chapter-periodic.tex`, not line 312.

## 13 December 2026: `Characteristics.lean` and four Tran Chapter 6 challenge targets, after Codex's and Antigravity's objections

Branch `fix/tran-objections-b` answers failed audits of the statements of Sections 6.3, 6.4 and Appendix G of Tran's book (`reviews/<Note>.codex.comparison.md` and `reviews/<Note>.antigravity.comparison.md`). No target is proved, so no proof changes.

- `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean`, `IsBackwardCharacteristic` (Codex, `Backward-Characteristic`): for an arbitrary `H` the real-valued `lagrangianOfHamiltonian` sends an infinite supremum to `0`, so with `H = 0` the curve `ξ(t) = t` was accepted with zero action although the true action is infinite. The predicate now also asks that `q ↦ q · ξ'(t) - H(ξ(t), q)` be bounded above at every `t < 0`, which makes the action the true one. Under `eq: H Tonelli`, the only setting in which the predicate is used, this holds automatically, so the targets that use it keep their meaning.
- Same file, `IsGlobalCharacteristic` (Codex, `Global-Characteristic`): `D_p H` was Mathlib's gradient with no differentiability guard, so with `H(y, q) = |q|`, `v = 0` and `ξ = 0` the predicate held with the junk gradient `0`. It now asks that `H(ξ(t), ·)` be differentiable at `p + Dv(ξ(t))`, and that `t ↦ Dv(ξ(t))` be continuous, which is the book's "`v` is `C¹` along `ξ`" (`appendix-2d-rate.tex`, line 46). In Lemmas G.1 and G.2, the two targets that use it, both hold along the book's curves: `H` is smooth away from `0`, and for `k > 1` it is differentiable at `0`.
- `Challenges/PDEBase/HamiltonJacobi/BackwardCharacteristicsRate.lean` (Codex and Antigravity, `Backward-Characteristic-Rate` and `Backward-Characteristic-Rate-Affine`): the book's constant depends on `H`, `H̄` and `p` only, and the targets chose it after `v`, `x` and `ξ`. In both, `∃ C` now comes before `v`, `x` and `ξ`. In Corollary 6.18 the quotient becomes the centered `(ξ(t) - ξ(0))/t`: with `x` any lift in `ℝⁿ` the printed `ξ(t)/t` admits no constant uniform over lifts, since `ξ + k` is a characteristic from `x + k`, while for `x` in the unit cube, the book's reading of `x ∈ 𝕋ⁿ`, the two forms are equivalent.
- `Challenges/PDEBase/HamiltonJacobi/OptimalRate.lean`, `homogenization_rate_one_dim`, and `OptimalRateTwoDim.lean`, `homogenization_rate_two_dim` (Codex and Antigravity, `Optimal-Rate-One-Dimension` and `Optimal-Rate-Two-Dimensions`): the book's constant depends only on `H` and `‖Du₀‖_∞`, and the targets chose it after `u₀`. The Lipschitz bound `K` is now an explicit argument, and `∃ C` comes before `u₀`, its solutions and their hypotheses.

## 13 December 2026: `IsCalibratedOn` and the Theorem 2.52 target, after Codex's and Antigravity's objections

Branch `fix/tran-objections-a` answers the failed audits of `Calibrated-Curve`, `Calibrated-Curve-Differentiability`, `Maximal-Subsolution-On-Set` and `Maximal-Subsolution-On-Set-Solution` (`reviews/<Note>.codex.comparison.md` and `reviews/<Note>.antigravity.comparison.md`).

- `lean/PDEBase/Spec/Control/EulerLagrangeFlow.lean`, `PDEBase.Control.IsCalibratedOn`: for `a ≤ b` in `I` the body now also asks `Set.Icc a b ⊆ I` and `AbsolutelyContinuousOnInterval γ a b`. Without them a step function or a Cantor function, whose derivative is `0` almost everywhere, and a smooth curve on a set of times with a gap, where `derivWithin γ I` is `0`, satisfied the identity through Lean's value `0` for a derivative that does not exist. The book's calibrated curves are `C¹` on intervals, so they satisfy the new definition. The three targets of `Challenges/PDEBase/Control/AubryLagrangian.lean` that use it are unchanged in text: the two that assume it already assume `C¹` on an interval, and the conclusion of `exists_calibrated_line_aubry`, which gives a `C¹` curve on `ℝ`, is stronger but still what the book states.
- `Challenges/PDEBase/HamiltonJacobi/MaximalSubsolutionFormulas.lean`, `maximalSubsolutionOn_isStaticViscositySolution` (Theorem 2.52): a hypothesis `(constrainedSubsolutions H μ K).Nonempty` is added. For an unbounded `K` the critical level `μ_*(K)` need not be attained, and at `μ = μ_*(K)` the class can be empty, where the theorem is false (finding `TRAN-THM-2-52-ATTAINED`). The first conclusion, `LocallyLipschitzOn Kᶜ`, is strengthened to one Lipschitz constant near every point of `Kᶜ`, which is what the book's `C^{0,1}(ℝⁿ \ K)` and its proof give (misprint 46). The theorem has no proof yet.
- `lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean`: docstrings only (line numbers, and the reading of `C^{0,1}(ℝⁿ \ K)`); no definition changes.

This entry records no approval.

## 15 December 2026: `CoercivityBounds` asks `0 < c`, `1 < α` and `0 < β`, after Codex's and Antigravity's objections

Branch `fix/coercivity-bounds-positivity` answers the failed audits of `Power-Growth-Coercivity-Bounds` (`reviews/Power-Growth-Coercivity-Bounds.codex.comparison.md`, 13 December, and `reviews/Power-Growth-Coercivity-Bounds.antigravity.comparison.md`, 13 December), as the owner decided on 15 December.

- `lean/MFG/Spec/Weak/PowerGrowthOperator.lean`, `MFG.Weak.PowerGrowth.CoercivityBounds`: three fields are added, `hc : 0 < c`, `hα : 1 < α` and `hβ : 0 < β`, the conditions of the paper's power-growth assumption (`onH.powergrowth`). Without them `c = 0` made both bounds trivial through `a / 0 = 0` (for instance the predicate held for `H ≡ 0`), a negative `c` reversed them, and `‖0‖ ^ α` took a junk value for `α ≤ 0`. The two inequalities are unchanged.
- The two places that build the structure pass the new fields: `coercivityBounds_of_powerGrowth` (`lean/MFG/Weak/PowerGrowthAprioriSplit.lean`) from `HypothesisPowerGrowth`, and the regularized Hamiltonians' bounds in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/WeakGrowth/Limit.lean` from the weak power-growth hypothesis. No theorem statement changes; the theorems that took `0 < c` or `0 < β` separately keep those hypotheses.
- Notes whose fingerprints change, and need fresh audits: `Power-Growth-Coercivity-Bounds`, `Uniform-Estimates-Split-Constant` and `Uniform-Estimates-Split-Constant-Regularizer`. The fingerprint of `FGU-Theorem-Weak-Growth`, whose proof uses the definition, is unchanged, so its audits stand. No challenge uses the definition.
## 14 December 2026: docstring of a BV rectangle-limit challenge, after Codex's objection

Branch `fix/scope-objections-d` answers Codex's failed audit of `Rectangle-BV-Pairing-Limit-Given-Traces` (`reviews/Rectangle-BV-Pairing-Limit-Given-Traces.codex.comparison.md`), which found that calling the hypothesis on `f_k` a "zero-trace" identity is false for a hypothesis on one coordinate: the identity `∫_Ω ζ g_k = -∫_Ω f_k ∂_t ζ` for all `ζ ∈ C¹(ℝ × ℝ)` gives zero trace on the sides `t = a` and `t = b` only, and assumes nothing in `x`.

- `Challenges/AnalysisBase/BoundedVariation/RectangleLimit.lean`, `tendsto_integral_mul_deriv_t_of_zero_trace`: the docstring now calls it the integration-by-parts identity without boundary term and says which sides it gives zero trace on, as the library's proof in `lean/AnalysisBase/BoundedVariation/RectangleLimit.lean` now says. Only the docstring changes: no signature, hypothesis or conclusion changes, so the fingerprint is unchanged. The docstring of the combined `MemBV` target is unchanged, since there both coordinates are assumed and the approximations do have zero trace on every side.

This entry records no approval.
## 15 December 2026: coercivity of `½H² + D_xH · p` in eight Tran Chapter 7 targets, by the owner's decision

The owner confirmed on 15 December 2026 the finding `TRAN-BERNSTEIN-PHI-COERCIVE` (`paper_registry/Tran2021.toml`): the Bernstein steps of Chapter 7 (proofs of Theorem 7.22, lines 993–996, and Lemma 7.25, lines 1255–1258, and the existence asserted in Remark 7.27) need `Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p` to be coercive in `p` uniformly in `x`. Chapter 1 assumes this explicitly (`Lec7-coercivity of H`, `chapter1-HJ.tex`, line 1290, used by Theorem 1.25), and Chapter 7's standing assumptions do not imply it. The decision: the results that need it get that hypothesis. Branch `fix/tran-bernstein-coercive` adds `(hΦ : PDEBase.Parabolic.IsCoercivePhi (hamOfTonelli L))`, Chapter 1's own predicate from `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean`, which the spec module `ViscousAdjoint.lean` already imports; no `Spec/` file changes. `D_xH` there is the Fréchet derivative of `(x, p) ↦ H(x, p)`, which exists for `H = hamOfTonelli L` with `L` periodic Tonelli (the library's `hasFDerivAt_hamOfTonelli`), so the hypothesis is not about Lean's value `0`.

- `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean`: `viscousCell_properties` (Theorem 7.22: its Bernstein step), `integral_hessian_sq_mul_adjoint_le` (Lemma 7.24: its constant uses the uniform gradient bound of 7.22), `existsUnique_regularizedCauchySolution` (Remark 7.27: global classical existence rests on a Bernstein gradient bound, as in Theorem 1.25), `regularizedCauchy_gradient_bound` (Lemma 7.25: its Bernstein step) and `regularizedCauchy_sub_le` (Lemma 7.26: its doubling of variables uses the uniform Lipschitz bound of 7.25).
- `Challenges/PDEBase/HamiltonJacobi/ViscousAdjointMather.lean`: `isMatherMeasure_of_viscousAdjoint` (Theorem 7.23) and `isMatherMeasure_of_backwardAdjoint` (Theorem 7.29), whose proofs pass to the narrow limit in integrands unbounded in `p` using the support bound of the measures, which comes from the gradient bounds of 7.22 and 7.25, and use `H̄^ε(0) → H̄(0)` and Lemma 7.26; and `le_of_integral_le_matherMeasures` (Theorem 7.30), whose proof constructs the solutions of `eq:C1` and uses Lemmas 7.25 and 7.26 and Theorem 7.29.
- Unchanged: `existsUnique_stationaryAdjointDensity` and `exists_backwardAdjointKernel` (linear problems for a given classical solution, whose gradient is bounded by its definition; no Bernstein step), and `integral_backwardAdjointKernel_eq_one` (Lemma 7.28).

Every changed target stays non-vacuous: for `L(x, v) = ½|v|² - V(x)` with `V` periodic and `C²`, `H = ½|p|² + V(x)` and `Φ ≥ |p|⁴/32 - max|DV| |p|` once `|p|² ≥ 4 max|V|`, so `Φ → +∞` uniformly in `x`; for `V = 0`, `Φ = |p|⁴/8`, and the vacuity examples of the notes all have `V = 0`. No target is proved, so no proof changes. The eight notes say so in their Statement and Fidelity, and the finding is `resolved`. This entry records no approval.

## 15 December 2026: `lean/PDEBase/Spec/Control/DiscountedLagrangianValue.lean`, new, for Theorem 2.18 of Tran's book

Packet `TRAN-DISCOUNTED-LAGRANGIAN` was proved proof-first, and its statements need library challenges, which may import only Mathlib, `Spec/` and `Interface/`. With the owner's approval of 15 December 2026, the three definitions those statements use that were outside `Spec/` move into a new module, as the Section 4.7 entry of 12 December did. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/PDEBase/Spec/Control/DiscountedLagrangianValue.lean`: `PDEBase.Control.DiscountedLagrangianAdmissible`, `PDEBase.Control.discountedLagrangianAction` and `PDEBase.Control.discountedLagrangianValue` (from `Control/DiscountedLagrangianValue.lean`), the admissible velocities, the discounted action and the value function of the infinite-horizon discounted Lagrangian problem of Theorem 2.18 and Remark 2.19 (`chapter2-HJ.tex`, lines 647–685).

The definitions keep their names, namespace, arguments, bodies and docstrings, and use only `PDEBase.Control.path` of `Spec/Control/Path.lean`. `Control/DiscountedLagrangianValue.lean` now imports the new module, and `HamiltonJacobi/DiscountedLagrangianViscosity.lean` reaches it through that file. No proof changes. The challenges `Challenges/PDEBase/Control/DiscountedLagrangianValue.lean` and `Challenges/PDEBase/HamiltonJacobi/DiscountedLagrangianViscosity.lean` copy the thirteen proved statements. The definitions await the audits of their notes. This entry records no approval of the definitions themselves.

## 15 December 2026: `lean/NumericsBase/Spec/Schemes/PeriodicFokkerPlanck.lean`, new, for the periodic Fokker–Planck midpoint scheme

Task `SCHEMES-PERIODIC-FP-MIDPOINT` states its results as a library challenge, which may import only Mathlib, `Spec/` and `Interface/`, so the definitions it uses are in a new `Spec/` module. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/NumericsBase/Spec/Schemes/PeriodicFokkerPlanck.lean`: the centred and second differences on `ZMod N`, the linearized HJB operator, the Fokker–Planck operator and its matrix, the grid node `xMin + h * i.val` (not periodic), the discrete mass and moments, `IsPeriodicFPMidpointStep` and `IsPeriodicStrangStep2D`. The definitions await the audits of their notes. This entry records no approval of the definitions themselves.

## 16 December 2026: `lean/AnalysisBase/Spec/FunctionalAnalysis/WienerAlgebra.lean`, new, for the analytic Wiener algebras

Task `FOURIER-WIENER-ALGEBRA-ANALYTIC` states its results as a library challenge, which may import only Mathlib, `Spec/` and `Interface/`, so the definitions its statements use are in a new `Spec/` module. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/FunctionalAnalysis/WienerAlgebra.lean`: `WienerSummable`, `wienerNorm`, `convFourier`, `diffFourier`, `evalFourier`, `RealFourier`, `delta0`, `convPow` and `expWiener`, the weighted norm on sequences over the integers, convolution with its identity, powers and exponential, the derivative multiplier, the Fourier series and the Hermitian condition. The solution module `AnalysisBase.FunctionalAnalysis.WienerAlgebra` imports them. The definitions await the audits of their notes. This entry records no approval of the definitions themselves.
## 16 December 2026: `lean/PDEBase/Interface/ParametricIntegral.lean`, new, for periodic mass coordinates

Task `CONTINUITY-EQUATION-PERIODIC-MASS-COORDINATES` needs the cumulative mass `(t, x) ↦ ∫₀ˣ m(t, y) dy` of a `C^∞` density to be `C^∞`, which is smoothness of a parametric integral over `[0, 1]`. The pinned Mathlib has no such result, and TauCeti has it as `TauCeti.contDiffOn_integral_smul_of_contDiffOn` (`TauCeti/Analysis/Calculus/ParametricIntegral.lean`), which library modules may reach only through `Interface/`. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/PDEBase/Interface/ParametricIntegral.lean`: `PDEBase.Upstream.contDiffOn_intervalIntegral_unit`, which restates that result for `p ↦ ∫ u in 0..1, H p u` with `p ∈ ℝ × ℝ`, `H` of class `C^n` on `U ×ˢ univ` and `U` open. The proof is a few lines: the unit interval as a probability space, `g = 1`, and the transfer of the integral from `unitInterval` to `0..1`. It is used by `PDEBase.FokkerPlanck.PeriodicMassCoordinates` and appears in no statement. This entry records no approval.

Addendum, same day: the same module also gains `PDEBase.Upstream.hasDerivAt_intervalIntegral_unit`, a restatement of `TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn` for `[0, 1]`, used by `PDEBase.FokkerPlanck.QuantileGeodesicConvexity` (differentiation under the integral sign). It appears in no statement and records no approval.
## 16 December 2026: `lean/AnalysisBase/Interface/ParametricIntegral.lean`, new, for the sharp periodic Wirtinger inequality

Task `PERIODIC-C1-SHARP-WIRTINGER` differentiates a parametric integral over `[0, 1]` of a jointly `C¹` integrand, and Mathlib has no such theorem for a whole-space `C¹` integrand (it has the dominated-convergence criteria, which need a bound to be found by hand). TauCeti's `contDiff_integral_Icc_of_contDiff` and `hasFDerivAt_integral_Icc_of_contDiff` state it, over `Set.Icc 0 1`. A new interface module restates both for `∫ t in 0..1`, as the library's other TauCeti uses do, and the solution reaches TauCeti only through it. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Interface/ParametricIntegral.lean`: `AnalysisBase.ParametricIntegral.contDiff_intervalIntegral_unit` and `hasFDerivAt_intervalIntegral_unit`, each proved from the TauCeti theorem by rewriting the set integral over `Icc 0 1` as the interval integral. This entry records no approval.

## 16 December 2026: `lean/NumericsBase/Spec/Schemes/PeriodicGridDifference.lean`, new, for the discrete Poincare inequality on the periodic grid

Task `SCHEMES-PERIODIC-GRID-SBP-POINCARE` states its results as a library challenge, which may import only Mathlib, `Spec/` and `Interface/`, so the definitions it uses are in a new `Spec/` module, on the periodic grid `ZMod N` of `Spec/Schemes/PeriodicFokkerPlanck.lean`. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/NumericsBase/Spec/Schemes/PeriodicGridDifference.lean`: the forward and backward differences `periodicForwardDiff` and `periodicBackwardDiff` (mesh `1 / N`), the inner product `periodicGridInner` (`NeZero N`) and the spectral gap `periodicGridGap` `= 4 N² sin²(π / N)`. The intended regime is `N ≥ 1`; the note says so. The definitions await the audits of their notes. This entry records no approval of the definitions themselves.

## 17 December 2026: `lean/AnalysisBase/Spec/Domains/TorusVectorCalculus.lean`, new, for the vector calculus of the periodic cell

Task `TORUS-VECTOR-CALCULUS-PIOLA` states its results as a library challenge, which may import only Mathlib, `Spec/` and `Interface/`, so the definitions its statements use are in a new `Spec/` module. No existing `Spec/`, `Interface/` or challenge file is edited, and no `Interface/` file is added: differentiation under the cell integral uses Mathlib directly.

- `lean/AnalysisBase/Spec/Domains/TorusVectorCalculus.lean`: `AnalysisBase.Domains.dtVec` (time derivative), `divVec` (divergence), `jac` (Jacobian matrix), `matDeriv` (material derivative) and `matDerivVec` (vector material derivative), all built on the existing `partialDeriv` of `Spec/Domains/Torus.lean` for time-dependent functions and fields on `EuclideanSpace ℝ (Fin d)`. The definitions await the audits of their note. This entry records no approval of the definitions themselves.

## 17 December 2026: `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean`, minimality in Section 6

Proposition 5.8 (`smooth_optimality`) was proved on 11 December 2026, with the library's BD trace and Gauss–Green formula, so the claims of Section 6 that the paper derives from it can now be stated. The registry marked Propositions 6.1 and 6.3 and Section 6.4 as `restricted` only because those claims were missing. Four targets are added; no definition, no `Spec/` or `Interface/` file and no existing target changes.

- `sectorStream_isMin` (Proposition 6.1): with the lifting `ψ_b = κθ`, `ψ_*` lies in `𝒜` and `ℬ`, minimizes `J` on `𝒜` and `𝒥` on `ℬ`, and both minima are `(2κα/π) log(R/ρ)`.
- `squareFamily_isMin` (Proposition 6.3): with the lifting `xy`, every `ψ_a`, `0 ≤ a ≤ π⁻²`, lies in `𝒜_{xy}` and `ℬ_{xy}`, minimizes `J` and `𝒥`, and both minima are `2/π`.
- `diskFamily_mem_classA` (Section 6.4): every competitor `ψ_t` lies in `𝒜` for the lifting `κxy`, so it has the prescribed trace, and its energy in `𝒜` is the integral of the pointwise intensity, the quantity the existing targets compute.
- `diskSaddle_not_minimizer` (Section 6.4): `J[ψ_{t_c}] < J[ψ₀]`, so `ψ₀ = κxy` minimizes neither `J` on `𝒜` nor `𝒥` on `ℬ`, and `min_ℬ 𝒥 = inf_𝒜 J ≤ (53/36) κR²`.

None is vacuous: each class is nonempty (it contains the function the target names), and the energies are the explicit values of the existing targets. This entry records no approval.

## 19 December 2026: `lean/AnalysisBase/Spec/Transport/Law.lean` and `RichSpace.lean`, new, for laws of random variables in the Wasserstein space

Tasks `TRANSPORT-L2-LAW-WASSERSTEIN` and `TRANSPORT-RICH-SPACE-REALIZATION` state their results as library challenges, which may import only Mathlib, `Spec/` and `Interface/`, so the definitions their statements use are in two new `Spec/` modules. No existing `Spec/`, `Interface/` or challenge file is edited, and no `Interface/` file is added: the modules use TauCeti's `WassersteinSpace` and its pushforward directly, as other `Spec/` modules use TauCeti.

- `lean/AnalysisBase/Spec/Transport/Law.lean`: `AnalysisBase.Transport.lawOfFun` (the law `ℒ(X)` of an `L²(P)` random variable as a point of `WassersteinSpace 2 E`, obtained by choice from TauCeti's `exists_coe_eq_map_of_memLp`), `lawOfLp`, `pairLaw` (law of a pair in `WassersteinSpace 2 (WithLp 2 (E × F))`), `diracZeroLaw`, the total versions `safeLaw` and `safePairLaw` (the Dirac mass at `0` off `L²`), and the marginal maps `marginalFst` and `marginalSnd` (TauCeti's `WassersteinSpace.map` by the coordinate projections), with the helper `memLp_toLp_pair` and the instance `fact_one_le_two`.
- `lean/AnalysisBase/Spec/Transport/RichSpace.lean`: `AnalysisBase.Transport.IsRichSpace`, the existence of a measurable `Γ : Ω → ℝ` with `P.map Γ = volume.restrict (Icc 0 1)`.

The definitions await the audits of their notes. This entry records no approval.
## 16 December 2026: `lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean`, new, for Øksendal's Definition 2.2.1

Branch `ricardo/oksendal-sde` starts the formalization of Øksendal's *Stochastic Differential Equations*, which the researcher decided on 16 December 2026 and the owner agreed to (`handoffs/OKSENDAL.md`). Library challenges about Brownian motion need its definition in `Spec/`, so a new module is added. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean`: `AnalysisBase.Stochastic.IsPreBrownianMotion` (Definition 2.2.1, in the coordinate form (2.2.15): the coordinates of `B - x` are real pre-Brownian motions in Mathlib's sense, `IsPreBrownianReal`, and the coordinate processes are independent) and `AnalysisBase.Stochastic.IsBrownianMotion` (the same with almost surely continuous paths, Øksendal's convention from p. 13 on).

The coordinate form is the one the work list prescribes; its equivalence with the joint laws (2.2.2) is a theorem still to be proved. The note `Brownian-Motion` gives the differences from the book. The definitions await the audits of their notes. This entry records no approval.

## 16 December 2026: `lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean` and `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean`, new, for Øksendal's Section 3.1

Night session 1 on branch `ricardo/oksendal-sde` starts Chapter 3 of Øksendal's *Stochastic Differential Equations*, following the design for the Itô integral that the researcher recorded in `handoffs/OKSENDAL.md` on 16 December 2026, which the owner is to confirm when the definitions are audited. Library challenges about the integral need these definitions in `Spec/`, so two new modules are added. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean`: `AnalysisBase.Stochastic.IsFilteredPreBrownianReal`, a real pre-Brownian motion started at `0` (Mathlib's `IsPreBrownianReal`) that is adapted to a filtration `ℱ` and whose increments `B t - B s` are independent of `ℱ s`. Øksendal integrates against the filtration generated by `B` (Definition 3.1.2), and in Section 3.3 against larger ones; this is the property his construction uses, which he derives for the filtration generated by `B` after (2.2.11). That the filtration generated by a measurable pre-Brownian motion has it is a theorem still to be proved (item 3 of the work list).
- `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean`: `timeVolume` (Lebesgue measure on `[S, T]` on the time axis `ℝ≥0`), `itoClass` (the class `V(S, T)` of Definition 3.1.4, as the subspace of `L²(dt ⊗ P)` on `[S, T] × Ω` of the classes with a jointly measurable adapted representative), `ElementaryGen` with `ElementaryGen.process`, `ElementaryGen.toLp` and `ElementaryGen.integral` (the generators `e(ω) 1_{[a, b)}(t)` of the elementary processes (3.1.9), with `e` bounded and `ℱ a`-measurable, and their integrals `e (B_b - B_a)` (3.1.10)), `elementaryEmbedding` and `elementaryIntegral` (finite linear combinations of generators, as classes in `L²(dt ⊗ P)` and as integrals in `L²(P)`), `elementaryClosure` (their closure), `itoIntegralCLM` (Mathlib's `LinearMap.extendOfNorm` of the elementary integral to that closure, Definition 3.1.6) and `itoIntegral` (the integral of a process `f`: `itoIntegralCLM` at its class when `f` is square integrable and its class lies in the closure, and `0` otherwise).

As the design says, the integral is defined on the closure of the elementary processes, so it does not wait for Øksendal's density argument (Steps 1–3): that the closure is `V(S, T)` is a theorem still to be proved. `itoIntegral` on processes was added beside the map on classes so that statements about several intervals, such as Theorem 3.2.1 (i), and about the integral as a process of its upper limit, as in Theorem 3.2.5, can be written without restriction maps between `L²` spaces. Elements of `L²` are built with `MemLp.toLp` when the function is square integrable and are `0` otherwise, and the theorems assume what makes them square integrable. The definitions await the audits of their notes and the owner's confirmation of the design. This entry records no approval.

## 16 December 2026: `lean/AnalysisBase/Spec/Stochastic/TransitionDensity.lean` and `lean/AnalysisBase/Interface/PiWithDensity.lean`, new, for Øksendal's (2.2.2)

Night session 1 on branch `ricardo/oksendal-sde` states the finite-dimensional laws (2.2.2) of Brownian motion. The library challenge `Challenges.AnalysisBase.Stochastic.BrownianMotionTransition` writes them with Øksendal's transition density, so the density is a definition in `Spec/`, and the proofs multiply coordinatewise densities, for which TauCeti has a theorem that Mathlib lacks, reached through `Interface/`. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/TransitionDensity.lean`: `transitionDensity n t x y = (2πt)^{-n/2} exp(-|x - y|² / (2t))`, Øksendal's `p(t, x, y)`, meant for `t > 0`. The book's convention `p(0, x, y) dy = δ_x(y)` is a measure, not a value, and is not encoded.
- `lean/AnalysisBase/Interface/PiWithDensity.lean`: `AnalysisBase.Stochastic.Upstream.pi_withDensity₀` and `pi_withDensity`, restating `TauCeti.pi_withDensity₀` and `TauCeti.pi_withDensity` from `TauCeti/MeasureTheory/Measure/PiWithDensity.lean` at TauCeti revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`: the product of measures with densities is the product measure with the product density. They are used in proofs only, and no statement mentions them.

The definition awaits the audit of its note and the owner's confirmation. This entry records no approval.

## 17 December 2026: `lean/AnalysisBase/Spec/Stochastic/ItoIntegralMultidim.lean`, new, for Øksendal's Definition 3.3.1

Night session 8 on branch `ricardo/oksendal-sde` states the properties of the multidimensional Itô integral of Øksendal's *Stochastic Differential Equations*, Definition 3.3.1. The library challenge `Challenges.AnalysisBase.Stochastic.ItoIntegralMultidim` is about that integral, so its definition is added to `Spec/`, in a new module, so that the modules importing `Spec/Stochastic/ItoIntegral.lean` are unchanged. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/ItoIntegralMultidim.lean`: `AnalysisBase.Stochastic.itoIntegralMatrix B ℱ P S T v : Fin m → Lp ℝ 2 P`, for `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` and an `m × n` matrix `v : Fin m → Fin n → ℝ≥0 → Ω → ℝ` of processes: the vector whose `i`-th component is `∑ j, itoIntegral (fun t ω ↦ B t ω j) ℱ P S T (v i j)`, the book's column vector of sums of 1-dimensional Itô integrals against the coordinates of `B`.

The definition awaits the audit of its note and the owner's confirmation. This entry records no approval.

## 17 December 2026: `lean/AnalysisBase/Interface/GaussianHermite.lean`, new, for Øksendal's (4.1.13)

Night session 8 on branch `ricardo/oksendal-sde` proves the computation behind `(dB_t)² = dt` in the proof of Theorem 4.1.2 of Øksendal's *Stochastic Differential Equations*, the library challenge `Challenges.AnalysisBase.Stochastic.BrownianQuadraticVariation`. It needs a fourth moment of the Gaussian, `E[(Z² - 1)²] = 2` for a standard Gaussian `Z`. A search of Mathlib at the pin found no fourth moment of `gaussianReal`. TauCeti proves that the Hermite polynomials are orthogonal under `gaussianReal 0 1`, which gives the moment since `H₂ = X² - 1`. The library reaches TauCeti only through `Interface/`, so a thin restatement is added. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Interface/GaussianHermite.lean`: `AnalysisBase.Stochastic.Upstream.integral_hermite_mul_hermite_gaussianReal`, restating `TauCeti.integral_hermite_mul_hermite_gaussianReal` from `TauCeti/Analysis/SpecialFunctions/Hermite/Orthogonality.lean` at TauCeti revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`: `∫ x, Hₘ(x) Hₙ(x) ∂(gaussianReal 0 1) = if m = n then n! else 0`. It is used in proofs only, and no statement mentions it.

The restatement awaits the owner's confirmation. This entry records no approval.

## 17 December 2026: `lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean`, new, for Øksendal's Definition 3.3.2 and (3.3.1)

Night session 9 on branch `ricardo/oksendal-sde` states the extension of the Itô integral to the class `W(S, T)` of Øksendal's *Stochastic Differential Equations*, Section 3.3. The library challenge `Challenges.AnalysisBase.Stochastic.ItoIntegralW` is about the class and the integral, so their definitions are added to `Spec/`, in a new module, so that the modules importing `Spec/Stochastic/ItoIntegral.lean` are unchanged. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean`: `AnalysisBase.Stochastic.itoClassW ℱ P S T : Set (ℝ≥0 → Ω → ℝ)`, Definition 3.3.2: the processes that are jointly measurable, adapted to `ℱ`, and have `∫⁻ t, ENNReal.ofReal (f t ω ^ 2) ∂(timeVolume S T) < ∞` for `P`-almost every `ω`. `AnalysisBase.Stochastic.itoIntegralW B ℱ P S T f : Ω → ℝ`, (3.3.1): a limit in probability (`TendstoInMeasure`) of `elementaryIntegral B ℱ P S T (φ n)` along elementary processes `φ n` with `P {ω | ENNReal.ofReal ε ≤ ∫⁻ t, ENNReal.ofReal ((φ_n(t, ω) - f t ω) ^ 2) ∂(timeVolume S T)} → 0` for every `ε > 0`, chosen with `Classical` when such a sequence and limit exist, and `0` otherwise.

As with `itoIntegralCLM`, the definition does not wait for the theorems that make it the book's integral: that approximating sequences exist for `f ∈ W(S, T)` (`ElementaryApprox`), that their integrals converge in probability (`ItoIntegralWConvergence`), that the limits agree almost surely (`ItoIntegralWUnique`), and hence that `itoIntegralW` is the limit along every approximating sequence and agrees with `itoIntegral` on `V(S, T)` (`ItoIntegralW`). The integrals `∫_S^T (·)² dt` are lower Lebesgue integrals, so no junk value of a Bochner integral enters the definitions. The definitions await the audits of their notes and the owner's confirmation of the design. This entry records no approval.

## 17 December 2026: `lean/AnalysisBase/Spec/Stochastic/ItoProcess.lean`, new, for Øksendal's Definition 4.1.1

Night session 10 on branch `ricardo/oksendal-sde` states the one-dimensional Itô processes of Øksendal's *Stochastic Differential Equations*, Definition 4.1.1. The library challenge `Challenges.AnalysisBase.Stochastic.ItoProcess` is about Itô processes, so their definition is added to `Spec/`, in a new module that imports `Spec/Stochastic/ItoIntegralW.lean`. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/ItoProcess.lean`: `AnalysisBase.Stochastic.IsItoProcess X u v B ℱ P : Prop`, a structure: `v ∈ itoClassW ℱ P 0 T` for every `T` (the book's `v ∈ W_H`, which gives (4.1.4)); `u` jointly measurable (`Measurable (Function.uncurry u)`, which the book does not ask, so that `∫_0^t u ds` is a Lebesgue integral) and adapted to `ℱ`; (4.1.5) as `∀ᵐ ω ∂P, ∀ t, ∫⁻ s, ‖u s ω‖ₑ ∂(timeVolume 0 t) < ∞`; and (4.1.3) as `∀ t, X t =ᵐ[P] fun ω ↦ X 0 ω + ∫ s, u s ω ∂(timeVolume 0 t) + itoIntegralW B ℱ P 0 t v ω`, almost surely for each `t`, since `itoIntegralW` is defined up to a null set for each interval.

The definition awaits the audit of its note (`vault/AnalysisBase/Stochastic/Ito-Process.md`) and the owner's confirmation of the design, in particular the joint measurability of `u` and the "almost surely for each `t`" form of (4.1.3). This entry records no approval.

## 17 December 2026: `lean/AnalysisBase/Interface/ProjectiveLimitCountable.lean`, new, for the existence of Brownian motion

Night session 1 of 17–18 December on branch `ricardo/oksendal-sde` proves that a Brownian motion exists (the owner's ruling ST5; library challenge `Challenges.AnalysisBase.Stochastic.BrownianExistence`), as Øksendal's *Stochastic Differential Equations* does in Section 2.2: Kolmogorov's extension theorem gives the laws, and Kolmogorov's continuity theorem a continuous version. Mathlib at the pin has the finite-dimensional laws of Brownian motion (`BrownianReal.projectiveFamily`) and the uniqueness of projective limits, but no extension theorem for an uncountable set of times. TauCeti proves the extension theorem for a countable index type, which is enough at the dyadic times and at any countable set of times. The library reaches TauCeti only through `Interface/`, so a thin restatement is added. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Interface/ProjectiveLimitCountable.lean`: `AnalysisBase.Stochastic.Upstream.exists_isProjectiveLimit_of_countable`, restating `TauCeti.Measure.exists_isProjectiveLimit_of_countable` from `TauCeti/MeasureTheory/Measure/ProjectiveLimit/Countable.lean` at TauCeti revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`: a projective family of probability measures on the finite subproducts of a countable family of standard Borel spaces has a projective limit, which is a probability measure. It is used in proofs only, and no statement mentions it.

The restatement awaits the owner's confirmation. This entry records no approval.

## 18 December 2026: `lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotionMultidim.lean` and `lean/AnalysisBase/Spec/Stochastic/ItoProcessMultidim.lean`, new, for Øksendal's Section 4.2

Night session 2 of 17–18 December on branch `ricardo/oksendal-sde` states the general Itô formula of Øksendal's *Stochastic Differential Equations*, Theorem 4.2.1, as the library challenge `Challenges.AnalysisBase.Stochastic.ItoFormulaMultidim`, committed before its proof. The challenge is about `n`-dimensional Itô processes against an `m`-dimensional Brownian motion for a filtration, so their definitions are added to `Spec/`, in two new modules. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotionMultidim.lean`: `AnalysisBase.Stochastic.IsFilteredPreBrownianMotion B ℱ P : Prop`, for `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)`, a structure extending `IsPreBrownianMotion B 0 P` with the fields `adapted : Adapted ℱ B` and `indep_sub : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (ℱ s) P`, the `m`-dimensional form of `IsFilteredPreBrownianReal`. The independence of the vector of increments, not only of each coordinate's, is what the rule `dB_i dB_j = 0` for `i ≠ j` needs.
- `lean/AnalysisBase/Spec/Stochastic/ItoProcessMultidim.lean`: `AnalysisBase.Stochastic.IsItoProcessMultidim X u v B ℱ P : Prop`, for `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)`, `u : Fin n → ℝ≥0 → Ω → ℝ`, `v : Fin n → Fin m → ℝ≥0 → Ω → ℝ` and `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)`, a structure with the conditions of `IsItoProcess` for each `u i` and `v i j`, and (4.2.1) as `∀ i t, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ X 0 ω i + ∫ s, u i s ω ∂(timeVolume 0 t) + ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (v i j) ω`, almost surely for each `i` and `t`.

The definitions await the audits of their notes (`vault/AnalysisBase/Stochastic/Filtered-Brownian-Motion-Multidim.md`, `vault/AnalysisBase/Stochastic/Ito-Process-Multidim.md`) and the owner's confirmation of the design. This entry records no approval.

## 18 December 2026: `lean/AnalysisBase/Spec/Stochastic/ContinuousItoProcess.lean`, new, for the Itô processes of Øksendal's Chapters 4 and 5

Night session 2 of 17–18 December on branch `ricardo/oksendal-sde` names the hypotheses on `X` that Itô's formula (Theorem 4.1.2 of Øksendal's *Stochastic Differential Equations*) takes, as the owner ruled for the work before Chapter 5: they get a structure that extends `IsItoProcess`, and `IsItoProcess` stays as it is. The structure is added to `Spec/`, in a new module, so that the statements of Chapter 5 can use it and the modules importing `Spec/Stochastic/ItoProcess.lean` are unchanged. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/ContinuousItoProcess.lean`: `AnalysisBase.Stochastic.IsContinuousItoProcess X u v B ℱ P : Prop`, a structure extending `IsItoProcess X u v B ℱ P` with the fields `measurable : Measurable (Function.uncurry X)`, `adapted : Adapted ℱ X` and `ae_continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω`, the three hypotheses on `X` of the challenge `ItoFormula`.

The definition awaits the audit of its note (`vault/AnalysisBase/Stochastic/Continuous-Ito-Process.md`) and the owner's confirmation of the design, in particular its name, and whether an `n`-dimensional analogue extending `IsItoProcessMultidim` should be added for Chapter 5. This entry records no approval.

## 18 December 2026: `lean/AnalysisBase/Interface/Lp/SetIntegralSq.lean`, new, for Øksendal's Theorem 5.2.1

Night session 2 of 17–18 December on branch `ricardo/oksendal-sde` prepares the uniqueness proof of Øksendal's *Stochastic Differential Equations*, Theorem 5.2.1, whose drift term needs the Cauchy–Schwarz inequality `(∫ g dμ)² ≤ μ(univ) ∫ g² dμ` for a finite measure. TauCeti proves it for a set integral over a set of finite measure. The library reaches TauCeti only through `Interface/`, so a thin restatement is added instead of a second proof. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Interface/Lp/SetIntegralSq.lean`: `AnalysisBase.Lp.Upstream.sq_setIntegral_le_measureReal_mul_setIntegral_sq`, restating `TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq` from `TauCeti/MeasureTheory/Integral/Bochner/Basic.lean` at TauCeti revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`: over a set `S` of finite measure, `(∫_S f dμ)² ≤ μ(S) ∫_S f² dμ` for a real `f` with `f` and `f²` integrable on `S`. It is used in proofs only, through `AnalysisBase.Lp.sq_integral_le_measureReal_univ_mul` (`lean/AnalysisBase/Lp/NormIntegralSq.lean`), and no statement mentions it.

The restatement awaits the owner's confirmation. This entry records no approval.

## 18 December 2026: `lean/AnalysisBase/Spec/Stochastic/StochasticDifferentialEquation.lean`, new, for Øksendal's Theorem 5.2.1

Night session 3 of 17–18 December on branch `ricardo/oksendal-sde` states the existence and uniqueness theorem for stochastic differential equations of Øksendal's *Stochastic Differential Equations*, Theorem 5.2.1, as the library challenge `Challenges.AnalysisBase.Stochastic.StochasticDifferentialEquation`, committed before its proof. The challenge is about solutions of such equations, so their definition is added to `Spec/`, in a new module that imports `Spec/Stochastic/ItoIntegralW.lean`. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/StochasticDifferentialEquation.lean`: `AnalysisBase.Stochastic.IsSDESolution X b σ Z B ℱ P T : Prop`, for `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)`, `b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`, `σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ`, `Z : Ω → EuclideanSpace ℝ (Fin n)` and `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)`, a structure with the fields `measurable : Measurable (Function.uncurry X)`, `adapted : Adapted ℱ X` ((5.2.4), for a filtration `ℱ` in the role of the book's `F_t^Z`), `ae_continuousOn : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)`, `lintegral_sq_lt_top : ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞` ((5.2.5)), and `ae_eq : ∀ t ≤ T, ∀ i, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ Z ω i + ∫ s, b s (X s ω) i ∂(timeVolume 0 t) + ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (X s ω) i j) ω` ((5.2.3) in integrated form, as in `IsItoProcessMultidim`).

The definition awaits the audit of its note (`vault/AnalysisBase/Stochastic/SDE-Solution.md`) and the owner's confirmation of the design, in particular: continuity asked on `[0, T]` only, while joint measurability and adaptedness are asked for all `t`; no null sets in the filtration; and no `n`-dimensional analogue of `IsContinuousItoProcess`, since this structure carries the same three properties itself. This entry records no approval.

## 18 December 2026: `Challenges/AnalysisBase/Stochastic/ItoRepresentationDensity.lean`, redundant hypotheses removed

Night session 18 of 17–18 December on branch `ricardo/oksendal-sde` wrote this challenge (Øksendal, Lemmas 4.3.1 and 4.3.2) earlier the same session, with `AEStronglyMeasurable h (timeVolume 0 T)` beside `MemLp h 2 (timeVolume 0 T)`, believing that `MemLp` at the Mathlib pin includes no measurability. It does: `eLpNorm` is `∞` on a function that isn't almost everywhere strongly measurable (the entry of 31 October above), so `MemLp.aestronglyMeasurable` holds. The hypothesis `hhm` of `memLp_exp_itoIntegral` and the conjunct `AEStronglyMeasurable (h j) (timeVolume 0 T)` in the conclusion of `exists_sum_exp_itoIntegral_eLpNorm_sub_lt` are removed. Both statements are equivalent to the earlier ones. Neither had been audited or landed, and the note `vault/AnalysisBase/Stochastic/Ito-Exponentials-Dense.md`, whose fidelity section repeated the mistake, is corrected.

## 18 December 2026: `lean/AnalysisBase/Spec/Stochastic/LinearFiltering.lean`, new, for Øksendal's Section 6.2

Night session 19 of 17–18 December on branch `ricardo/oksendal-sde` states Lemma 6.2.3 of Øksendal's *Stochastic Differential Equations*, that the state and the observations of the one-dimensional linear filtering problem form a Gaussian process, as the library challenge `Challenges.AnalysisBase.Stochastic.LinearFilteringGaussian`, committed before its proof. The challenge and the later results of Section 6.2 (Lemmas 6.2.4–6.2.7 and the Kalman–Bucy filter, Theorem 6.2.8) all take the book's setting (6.2.3), (6.2.4) with its conditions of p. 88, so that setting is added to `Spec/`, in a new module that imports `Spec/Stochastic/ContinuousItoProcess.lean` and `Spec/Stochastic/FilteredBrownianMotionMultidim.lean`. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/LinearFiltering.lean`: `AnalysisBase.Stochastic.IsLinearFilteringProblem X Z U V F C G D ℱ P : Prop`, for processes `X Z U V : ℝ≥0 → Ω → ℝ` and coefficients `F C G D : ℝ≥0 → ℝ`, a structure with the fields `brownian : IsFilteredPreBrownianMotion (fun t ω ↦ !₂[U t ω, V t ω]) ℱ P`, `system : IsContinuousItoProcess X (fun t ω ↦ F t * X t ω) (fun t _ ↦ C t) U ℱ P` ((6.2.3)), `observation : IsContinuousItoProcess Z (fun t ω ↦ G t * X t ω) (fun t _ ↦ D t) V ℱ P` ((6.2.4)), `observation_zero : ∀ ω, Z 0 ω = 0`, `hasGaussianLaw_initial : HasGaussianLaw (X 0) P`, `measurable_F`, `measurable_C`, `measurable_G`, `measurable_D`, `bounded : ∀ T, ∃ M, ∀ t ≤ T, |F t| ≤ M ∧ |C t| ≤ M ∧ |G t| ≤ M ∧ |D t| ≤ M` and `bounded_away_D : ∀ T, ∃ δ > 0, ∀ t ≤ T, δ ≤ |D t|`.

The definition awaits the audit of its note (`vault/AnalysisBase/Stochastic/Linear-Filtering-Problem.md`) and the owner's confirmation of the design, in particular: any filtration for which `(U, V)` is a Brownian motion, with `X_0` then `ℱ_0`-measurable through the adaptedness of `X`, in place of the book's canonical space and independent `X_0`; `X` and `Z` as continuous Itô processes, under ruling ST4; measurable coefficients, which the book leaves tacit; and nothing asked of the paths of `U` and `V`. Non-vacuity is not yet shown in Lean. This entry records no approval.

## 18 December 2026: `lean/AnalysisBase/Spec/Stochastic/LinearFilteringInnovation.lean`, new, for Øksendal's Lemma 6.2.5

Night session 21 of 17–18 December on branch `ricardo/oksendal-sde` states Lemma 6.2.5 of Øksendal's *Stochastic Differential Equations*, on the innovation process of the one-dimensional linear filtering problem, as the library challenges `Challenges.AnalysisBase.Stochastic.LinearFilteringInnovation` ((i), (ii), (iv), the inclusion of (iii), and the existence of the estimate's version) and `Challenges.AnalysisBase.Stochastic.LinearFilteringInnovationSpace` ((iii)), committed before their proofs. The challenges and the later results of Section 6.2 (Lemmas 6.2.6 and 6.2.7, Theorem 6.2.8) use the book's spaces `L(Z, t)`, `L(N, t)`, `L(R, t)`, its estimate `X̂_s = P_{L(Z, s)}(X_s)` and its innovation process (6.2.12), so these are added to `Spec/`, in a new module that imports `Spec/Stochastic/ItoIntegral.lean` (for `timeVolume`). No existing `Spec/`, `Interface/` or challenge file is edited.

- `AnalysisBase.Stochastic.linearClosedSpan Y P t : Submodule ℝ (Lp ℝ 2 P)`, for a process `Y : ℝ≥0 → Ω → ℝ`: the `topologicalClosure` of `Submodule.span ℝ {W | (W : Ω → ℝ) =ᵐ[P] (fun _ ↦ 1) ∨ ∃ s ≤ t, (W : Ω → ℝ) =ᵐ[P] Y s}`, the same set as the inline `L(Z, T)` of the challenge `LinearFilteringObservationSpace` (Lemma 6.2.4), with an instance `HasOrthogonalProjection` for it.
- `AnalysisBase.Stochastic.IsFilteringEstimate X Z Xhat P : Prop`, a structure with the fields `measurable : Measurable (Function.uncurry Xhat)` and `ae_eq_starProjection : ∀ T, ∀ᵐ s ∂(timeVolume 0 T), ∃ Y : Lp ℝ 2 P, (Y : Ω → ℝ) =ᵐ[P] X s ∧ ((linearClosedSpan Z P s).starProjection Y : Ω → ℝ) =ᵐ[P] Xhat s`: `Xhat` is a jointly measurable version of `s ↦ P_{L(Z, s)}(X_s)`, for almost every time.
- `AnalysisBase.Stochastic.innovation Z Xhat G t ω = Z t ω - ∫ s, G s * Xhat s ω ∂(timeVolume 0 t)`: the innovation process (6.2.12), the integral taken path by path.

The definitions await the audit of their note (`vault/AnalysisBase/Stochastic/Linear-Filtering-Innovation-Process.md`) and the owner's confirmation of the design, in particular: the book's `∫_0^t (GX)^∧_s ds` read as a path integral of a jointly measurable version of the estimate, asked to represent the projection only for almost every time; and the existence of such a version as a target of the challenge, so that the statements about the innovation process are not vacuous. This entry records no approval.

## 19 December 2026: `lean/AnalysisBase/Spec/Stochastic/LinearFilteringMultidim.lean`, new, for Øksendal's Section 6.3

Night session 23 of 18–19 December on branch `ricardo/oksendal-sde` states Theorem 6.3.1 of Øksendal's *Stochastic Differential Equations*, the multidimensional Kalman–Bucy filter, as the library challenge `Challenges.AnalysisBase.Stochastic.KalmanBucyFilterMultidim`, committed before its proof. Its setting, the multidimensional linear filtering problem (6.3.1), (6.3.2) with the conditions of pp. 88 and 107, is added to `Spec/`, in a new module that imports `Spec/Stochastic/ItoProcessMultidim.lean` and `Spec/Stochastic/FilteredBrownianMotionMultidim.lean`. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/LinearFilteringMultidim.lean`: `AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P : Prop`, for processes `X`, `Z`, `U`, `V` in `EuclideanSpace ℝ (Fin n)`, `(Fin m)`, `(Fin p)`, `(Fin r)` and coefficients `F`, `C`, `G`, `D` that are functions of time with values in `Matrix`, a structure with the fields `brownian : IsFilteredPreBrownianMotion (fun t ω ↦ WithLp.toLp 2 (Fin.append (U t ω).ofLp (V t ω).ofLp)) ℱ P`, `system : IsItoProcessMultidim X (fun i t ω ↦ ∑ j, F t i j * X t ω j) (fun i j t _ ↦ C t i j) U ℱ P` ((6.3.1)), `observation : IsItoProcessMultidim Z (fun k t ω ↦ ∑ j, G t k j * X t ω j) (fun k l t _ ↦ D t k l) V ℱ P` ((6.3.2)), the joint measurability, adaptedness and almost surely continuous paths of `X` and of `Z`, `observation_zero : ∀ ω, Z 0 ω = 0`, `hasGaussianLaw_initial : HasGaussianLaw (X 0) P`, the measurability of every entry of `F`, `C`, `G` and `D`, `bounded` (the entries of the four matrices are bounded on bounded intervals), `isUnit_mul_transpose : ∀ t, IsUnit (D t * (D t)ᵀ)` and `bounded_inv` (the entries of `(D t * (D t)ᵀ)⁻¹` are bounded on bounded intervals).

The definition awaits the audit of its note (`vault/AnalysisBase/Stochastic/Linear-Filtering-Problem-Multidim.md`) and the owner's confirmation of the design, in particular: the conditions of p. 88 on `X_0`, `Z_0` and the coefficients, which Section 6.3 does not repeat; `(U, V)` written with `Fin.append`; matrices as Mathlib's `Matrix`, with the products `F(t) X_t` and `G(t) X_t` written as sums; and the joint measurability, adaptedness and continuity of `X` and `Z` as fields, since the project has no `n`-dimensional `IsContinuousItoProcess`. Non-vacuity is not yet shown in Lean. This entry records no approval.

## 19 December 2026: `lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean`, new, for Øksendal's Definition 7.1.1

Night session 24 of 18–19 December on branch `ricardo/oksendal-sde` states the rest of Section 7.1 of Øksendal's *Stochastic Differential Equations*: existence, uniqueness, (7.1.6), time-homogeneity and the Markov property of the Itô diffusions of Definition 7.1.1, as the library challenge `Challenges.AnalysisBase.Stochastic.ItoDiffusion`, committed before its proof. Chapters 7 to 12 are about these processes, so their definition is added to `Spec/`, in a new module that imports `Spec/Stochastic/FilteredBrownianMotionMultidim.lean` and `Spec/Stochastic/ItoIntegralW.lean`. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean`: `AnalysisBase.Stochastic.IsItoDiffusion X b σ s x B ℱ P : Prop`, for `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)`, `b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`, `σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ`, a time `s : ℝ≥0`, a point `x` and `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)`, a structure with the fields `exists_lipschitz` ((7.1.5), for some constant `D`), `brownian : IsFilteredPreBrownianMotion B ℱ P`, `measurable_brownian`, `ae_continuous_brownian`, `measurable`, `adapted : Adapted ℱ X`, `ae_continuousOn` (on `Set.Ici s`), `lintegral_sq_lt_top : ∀ T, ∫⁻ ω, ∫⁻ t, ‖X t ω‖ₑ ^ 2 ∂(timeVolume s T) ∂P < ∞`, and `ae_eq`, (7.1.4) in integrated form, `(fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ x i + ∫ r, b (X r ω) i ∂(timeVolume s t) + ∑ j, itoIntegralW (fun r ω ↦ B r ω j) ℱ P s t (fun r ω ↦ σ (X r ω) i j) ω` for each `t ≥ s` and each `i`.

The definition awaits the audit of its note (`vault/AnalysisBase/Stochastic/Ito-Diffusion.md`) and the owner's confirmation of the design, which follows the proposal of night session 23, in particular: the conditions on the coefficients and on `B` are part of the structure, as they are part of Definition 7.1.1, while `IsSDESolution` leaves them to the theorems; `X` is a function on all times, whose values before `s` need only be measurable and adapted; and any filtration for which `B` is a Brownian motion is allowed. Non-vacuity is a target of the challenge (`exists_isItoDiffusion`). This entry records no approval.

## 19 December 2026: `lean/AnalysisBase/Spec/Stochastic/FirstExitTime.lean`, new, for Øksendal's Example 7.2.2

Night session 24 of 18–19 December on branch `ricardo/oksendal-sde` states the second half of Section 7.2 of Øksendal's *Stochastic Differential Equations*: first exit times as stopping times (Example 7.2.2), (7.2.6), (7.2.7), and the mean value property (7.2.8), (7.2.9) for the harmonic measure, as the library challenge `Challenges.AnalysisBase.Stochastic.HittingDistribution`, committed before its proof. Sections 7.4 and 7.5 and Chapter 9 use the same times, so their definition is added to `Spec/`, in a new module that imports Mathlib only. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/FirstExitTime.lean`: `AnalysisBase.Stochastic.firstExitTime H a w : WithTop ℝ≥0 := sInf ((↑) '' {t : ℝ≥0 | a < t ∧ w t ∉ H})`, for a set `H : Set E`, a time `a : ℝ≥0` and a path `w : ℝ≥0 → E`: the first exit time `inf {t > a ; w t ∉ H}` from `H` after `a`, with the value `⊤` if the path never leaves `H` after `a`. For a process `X`, `τ_H` is `fun ω ↦ firstExitTime H 0 fun t ↦ X t ω`.

Mathlib's `MeasureTheory.hittingAfter X Hᶜ a` is the infimum over `t ≥ a`, which is another time for a path that is outside `H` at time `a`, so the book's strict inequality needs its own definition. It awaits the audit of its note (`vault/AnalysisBase/Stochastic/First-Exit-Time.md`) and the owner's confirmation of the design, in particular that it is a function of one path and not of a process. The harmonic measure gets no definition: it is written as the image of `P` under `X_{τ_G}`. This entry records no approval.

## 19 December 2026: `lean/AnalysisBase/Interface/AnalyticSet.lean`, new, for Øksendal's Example 7.2.2

The same session proves that the first exit time from a Borel set is a random variable up to a null set, which Øksendal's Example 7.2.2 and (7.2.8) need. The event `{τ_H < t}` is the projection of a Borel set, so it is analytic. Mathlib at the pin has that the image of a Borel set is analytic (`MeasurableSet.analyticSet_image`), but not that analytic sets are measurable up to null sets. TauCeti proves this. The library reaches TauCeti only through `Interface/`, so a thin restatement is added. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Interface/AnalyticSet.lean`: `AnalysisBase.Stochastic.Upstream.nullMeasurableSet_of_analyticSet`, restating `TauCeti.MeasureTheory.AnalyticSet.nullMeasurableSet` from `TauCeti/MeasureTheory/MeasurableSpace/Analytic.lean` at TauCeti revision `1f9b4414105d86e487a4ac4c3d3397076a44d0d2`: an analytic subset of a metrizable space is null-measurable for every s-finite measure on a σ-algebra that contains the Borel sets. It is used in proofs only, and no statement mentions it.

The restatement awaits the owner's confirmation. This entry records no approval.

## 20 December 2026: challenges for the Hyperbolic chapter's theorem notes, `Challenges/PDEBase/Hyperbolic/`

Fourteen theorem notes of `PDEBase/Hyperbolic` had a proof on `main` and no challenge, so the ledger gave them formal evidence "no statement" (`docs/audits/2026-12-20-challenge-coverage.md`). Their definitions are all in `lean/PDEBase/Spec/Hyperbolic/` (`Wave.lean`, `ConservationLaw.lean`), so each statement is copied from its declaration verbatim, docstring included, and no `Spec/` or `Interface/` file changes.

- New: `RiemannProblem.lean` (`riemann_problem_shock`, `riemann_problem_rarefaction`), `RankineHugoniot.lean` (`isIntegralSolution_piecewiseConst_iff`) and `WaveEnergy.lean` (`wave_unique_interval`, `wave_finite_propagation`).
- Extended: `WaveDuhamel.lean` gains `waveDuhamel_contDiffOn`, `waveDuhamel_wave`, `waveDuhamel_tendsto` and `waveDuhamel_tendsto_deriv`, and `WaveHalfLine.lean` gains `waveHalfLine_contDiffOn`, `waveHalfLine_wave`, `waveHalfLine_boundary`, `waveHalfLine_tendsto` and `waveHalfLine_tendsto_deriv`. Their module docstrings said the other theorems used definitions outside `Spec/`, which stopped being true when `waveDuhamel` and `waveHalfLine` moved into `Spec/Hyperbolic/Wave.lean`. The existing targets `waveDuhamel_intervalIntegrable` and `waveHalfLine_intervalIntegrable` keep their statements; only their docstrings now match the solution's.

No statement changes meaning, and every target passes `check_challenge` against the proof already on `main`. This entry records no approval.

## 19 December 2026: `lean/AnalysisBase/Spec/Stochastic/Generator.lean`, new, for Øksendal's Definition 7.3.1

Night session 24 of 18–19 December on branch `ricardo/oksendal-sde` states Section 7.3 of Øksendal's *Stochastic Differential Equations*: the generator of an Itô diffusion (Definition 7.3.1), Lemma 7.3.2, Theorem 7.3.3 and Examples 7.3.4 and 7.3.5, as the library challenge `Challenges.AnalysisBase.Stochastic.Generator`, committed before its proof. Chapters 7 to 12 use the generator and its differential operator throughout, so both definitions are added to `Spec/`, in a new module that imports Mathlib only. No existing `Spec/`, `Interface/` or challenge file is edited.

- `lean/AnalysisBase/Spec/Stochastic/Generator.lean`: `AnalysisBase.Stochastic.HasGeneratorAt X P f x a : Prop`, for a process `X : ℝ≥0 → Ω → E`, a function `f : E → ℝ`, a point `x` and a number `a`, a structure with the fields `eventually_integrable : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), Integrable (fun ω ↦ f (X t ω)) P` and `tendsto : Tendsto (fun t : ℝ≥0 ↦ (∫ ω, f (X t ω) ∂P - f x) / t) (𝓝[>] 0) (𝓝 a)`: for the diffusion started at `x`, `f ∈ D_A(x)` and `A f(x) = a`.
- `AnalysisBase.Stochastic.diffusionOperator b σ f x : ℝ`, the operator `L f(x) = ∑_i b_i(x) ∂_i f(x) + ½ ∑_{i,j} (σ σᵀ)_{ij}(x) ∂_ij f(x)` on the right side of (7.3.3), with the derivatives written as Fréchet derivatives in the directions `EuclideanSpace.single i 1`, as in the general Itô formula.

The definitions await the audit of their note (`vault/AnalysisBase/Stochastic/Ito-Diffusion-Generator.md`) and the owner's confirmation of the design, in particular: the generator as a predicate for one process and one point, in the style of `HasDerivAt`, and not as an operator with a domain; the condition that `E[f(X_t)]` exists for small `t > 0`, which the book leaves implicit; and its relation to `AnalysisBase.TimeSpaces.semigroupGenerator`, which is a limit in norm. Non-vacuity is shown by the targets on Brownian motion (`hasGeneratorAt_add_brownian`). This entry records no approval.

## 20 December 2026: challenges for twenty-six helper theorem notes, `Challenges/AnalysisBase/`, `Challenges/PDEBase/Hyperbolic/` and `Challenges/NumericsBase/FiniteElements/`

The owner decided on 20 December 2026 that the helper theorem notes classified in `docs/audits/2026-12-20-challenge-coverage.md` get challenges too. Twenty-six of them are in the foundation libraries. Their definitions are all in `Spec/`, so each statement is copied from its declaration verbatim, docstring included, and no `Spec/` or `Interface/` file changes.

- Extended: `AnalysisBase/Domains/CubeTorus.lean` gains the eleven `cubeToTorus_*` transfer lemmas; `PDEBase/Hyperbolic/RiemannProblem.lean` gains `fluxDerivInv_spec`; `NumericsBase/FiniteElements/MeshGeometry.lean` gains `Mesh.isCompact_cell`, `Mesh.convex_cell`, `Mesh.measurableSet_cell`, `Mesh.interior_cell_nonempty`, `Mesh.volume_cell_pos`, `Mesh.volume_cell_lt_top`, `Mesh.volume_frontier_cell`, `Mesh.euclideanNorm_sub_le_diam`, `Mesh.diam_le_size`, `Mesh.one_le_card`, `Mesh.size_pos`, `Mesh.card_eq_one_of_zero` and `Mesh.size_eq_zero_of_zero`. The existing targets of these three files keep their statements.
- New: `AnalysisBase/Monotone/EventuallyConstantRegularization.lean` (`weak_vi_on_testSet_of_eventually_eq`).

No statement changes meaning, and every target passes `check_challenge` against the proof already on `main`. This entry records no approval.

## 19 December 2026: `lean/AnalysisBase/Spec/Stochastic/CharacteristicOperator.lean`, new, for Øksendal's Definitions 7.5.1 and 7.5.2

Night session 24 of 18–19 December on branch `ricardo/oksendal-sde` states the first part of Section 7.5 of Øksendal's *Stochastic Differential Equations*: the characteristic operator (Definition 7.5.1), traps (Definition 7.5.2), Lemma 7.5.3 and Theorem 7.5.4, as the library challenge `Challenges.AnalysisBase.Stochastic.CharacteristicOperator`, committed before its proof. Chapter 9 uses the characteristic operator for the Dirichlet problem, so both definitions are added to `Spec/`, in a new module that imports Mathlib and the Spec module `FirstExitTime`. No existing `Spec/`, `Interface/` or challenge file is edited.

- `AnalysisBase.Stochastic.HasCharacteristicOperatorAt X P f x a : Prop`, for a process `X : ℝ≥0 → Ω → E` in a topological space, a function `f : E → ℝ`, a point `x` and a number `a`, a structure. If `E[τ_U] < ∞` for some open `U ∋ x`, the fields `eventually_integrable` and `tendsto` ask that `f(X_{τ_U})` be integrable for all small open `U ∋ x`, and that `(E[f(X_{τ_U})] - f(x)) / E[τ_U]` tend to `a` along the filter `(𝓝 x).smallSets ⊓ 𝓟 {U | IsOpen U ∧ x ∈ U}`. If `E[τ_U] = ∞` for every open `U ∋ x`, the field `eq_zero` asks that `a = 0`.
- `AnalysisBase.Stochastic.IsTrap X P x : Prop`, `∀ᵐ ω ∂P, ∀ t, X t ω = x`.

The definitions await the audit of their note (`vault/AnalysisBase/Stochastic/Ito-Diffusion-Characteristic-Operator.md`) and the owner's confirmation of the design, in particular the reading of `U ↓ x`: the open sets shrink to `x`, while the book asks only for a decreasing sequence with intersection `{x}`, with which Theorem 7.5.4 is false (row 7 of the misprint list, finding `OKS-CHARACTERISTIC-OPERATOR-SHRINKING`). Non-vacuity is shown by Theorem 7.5.4 itself, for every diffusion and every `C²` function. This entry records no approval.

## 20 December 2026: challenges for seventeen pending MFG theorem notes, `Challenges/MFG/Potential/` and `Challenges/MFG/FiniteState/`

Ten results and seven helpers of `MFG/Potential` and `MFG/FiniteState` had a proof on `main` and no challenge (`docs/audits/2026-12-20-challenge-coverage.md`; the owner decided on 20 December 2026 that helpers get challenges too). Their definitions are all in `Spec/` (`MFG/Spec/FiniteState/Basic.lean`, `MFG/Spec/Potential/Basic.lean`, and the `Spec/` and `Interface/` modules their solutions already import), so each statement is copied from its declaration verbatim, docstring included, and no `Spec/` or `Interface/` file changes.

- Extended: `Potential/ClassicalOptimality.lean` gains `torus_stationary_potential_mfg_saddle_point`; `FiniteState/Verification.lean` gains `verification_le_cost_of_hj_solution`, `verification_eq_cost_of_optimal_feedback` and `discrete_time_verification_le_cost` (its module docstring said they used definitions outside `Spec/`, which stopped being true when they moved to `MFG/Spec/FiniteState/Basic.lean`; the existing target `discrete_time_verification_eq_cost` keeps its statement).
- New: `Potential/FiniteState.lean` (`hasDerivWithinAt_totalHamiltonian_zero`, `totalHamiltonian_eq_initial`, `exists_potential_minimizer_and_vi`, `potential_vi_iff_kkt_on_support`), `FiniteState/Kolmogorov.lean` (`isCompact_and_convex_probSimplex`, `sum_mul_markovRateMatrix_eq_sum_stateDiff`, `kolmogorov_sum_eq_initial`, `kolmogorov_nonneg`, `kolmogorov_mem_probSimplex`, `markovKernel_pushforward_mem_probSimplex`) and `FiniteState/Existence.lean` (`existsUnique_probSimplex_fixedPoint_of_contractingWith`, `exists_probSimplex_variational_equilibrium`, `existsUnique_probSimplex_variational_equilibrium_of_strictMono`).

No statement changes meaning, and every target passes `check_challenge` against the proof already on `main`. The branch lands once these notes' panels are complete. This entry records no approval.

## 19 December 2026: `lean/AnalysisBase/Spec/Stochastic/DiffusionResolvent.lean`, new, for Øksendal's Definition 8.1.2

Night session 24 of 18–19 December on branch `ricardo/oksendal-sde` states the resolvent part of Section 8.1 of Øksendal's *Stochastic Differential Equations*: Definition 8.1.2, Lemma 8.1.3 and Theorem 8.1.5, as the library challenge `Challenges.AnalysisBase.Stochastic.DiffusionResolvent`. The definition is added to `Spec/`, in a new module that imports Mathlib only. No existing `Spec/`, `Interface/` or challenge file is edited.

- `AnalysisBase.Stochastic.diffusionResolvent X P α g x : ℝ := ∫ ω, (∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * g (X x t.toNNReal ω)) ∂P`, for a family of processes `X : E → ℝ≥0 → Ω → E` with `X y` started at `y`: the resolvent operator `R_α g(x) = E^x[∫_0^∞ e^{-αt} g(X_t) dt]`.

The definition awaits the audit of its note (`vault/AnalysisBase/Stochastic/Ito-Diffusion-Resolvent.md`) and the owner's confirmation of the design, in particular: that it is a function of a family of processes on one probability space, and not of the laws of the diffusion, and that `α > 0` and the boundedness of `g` are hypotheses of the theorems. The library's other resolvents (`unboundedResolvent`, `monotoneResolvent`, `polyharmonicResolvent`) are resolvents of operators, and not expectations over a process. This entry records no approval.
## 20 December 2026: challenges for nine approved MFG theorem notes, `Challenges/MFG/Potential/` and `Challenges/MFG/Weak/`

Nine approved theorem notes of `MFG/Potential` and `MFG/Weak` had a proof on `main` and no challenge (`docs/audits/2026-12-20-challenge-coverage.md`): five results, and four helpers that the owner decided on 20 December 2026 get challenges too. Their definitions are all in `Spec/` and the `Interface/` modules their solutions already import, so each statement is copied from its declaration verbatim, docstring included, and no `Spec/` or `Interface/` file changes.

- New: `Potential/ClassicalOptimality.lean` (`cylinder_primal_dual_weak_duality_c1`, `cylinder_classical_solution_minimizes_primal_and_dual`, `cylinder_smooth_primal_minimizer_euler_lagrange`), `Potential/Defect.lean` (`hamiltonian_flux_defect_nonneg`, `hamiltonian_flux_defect_eq_zero_iff`, `coupling_fenchel_defect_nonneg_and_eq_zero_iff`, `clipped_source_preserves_conjugate_and_identifies_coupling`) and `Weak/PowerGrowthAprioriSplit.lean` (`uniform_estimates_split`, `uniform_estimates_split_of_regularizer`).

The MFG notes still waiting for their panel are left to a later branch, since a landing refuses an MFG statement before its panel is complete. No statement changes meaning, and every target passes `check_challenge` against the proof already on `main`. This entry records no approval.

## 19 December 2026: `lean/AnalysisBase/Spec/Stochastic/StochasticDifferentialEquation.lean`, `IsSDESolution` gains the conditions on its integrands

The Codex audit of the note `SDE-Solution` (`reviews/SDE-Solution.codex.comparison.md`, 19 December 2026, from the registered source) found that `IsSDESolution` did not characterize a solution of (5.2.3). The structure asked nothing of the integrands `b_i(s, X_s)` and `σ_ij(s, X_s)`. With `b(t, x) = 1 / t`, `σ = 0` and `Z = 0`, the drift integral `∫_0^t ds / s` diverges, Lean's Bochner integral is `0`, and `X = 0` satisfied every field. The stochastic integral had the same gap: `itoIntegralW` takes the value `0` when its integrand is not approximated, and nothing put `σ_ij(s, X_s)` in the class `W`. This is a vacuity of the kind the rules forbid, and the owner ruled on 19 December 2026 that the definition be repaired.

Four fields are added, between `lintegral_sq_lt_top` and `ae_eq`. They are the conditions of an Itô process (`IsItoProcessMultidim`) on `[0, T]`, for the drift `b_i(s, X_s)` and the diffusion `σ_ij(s, X_s)`:

- `measurable_drift : ∀ i, Measurable (Function.uncurry fun s ω ↦ b s (X s ω) i)`;
- `adapted_drift : ∀ i, Adapted ℱ fun s ω ↦ b s (X s ω) i`;
- `ae_lintegral_drift_lt_top : ∀ i, ∀ᵐ ω ∂P, ∫⁻ s, ‖b s (X s ω) i‖ₑ ∂(timeVolume 0 T) < ∞`;
- `mem_itoClassW : ∀ i j, (fun s ω ↦ σ s (X s ω) i j) ∈ itoClassW ℱ P 0 T`.

The book presupposes them: it reads (5.2.3) as the Itô interpretation (5.1.2), whose integrals are those of Chapters 3 and 4 (Definition 4.1.1 for the drift, Definition 3.3.2 for the diffusion). The joint measurability of the drift is ruling ST3 of `docs/STOCHASTIC_PLAN.md`. For measurable `b` and `σ` with the growth condition (5.2.1), the four fields follow from the fields `measurable`, `adapted` and `lintegral_sq_lt_top`, so Theorem 5.2.1 means what it meant: its existence statement now also asserts them, and its uniqueness statement assumes them of both solutions, which the book's solutions satisfy. The three challenges that mention `IsSDESolution` (`StochasticDifferentialEquation`, `WeakUniqueness`, `GeometricBrownianMotion`) are unchanged as text, and their meaning changes with the definition. No proof of them is on `main`; the proofs on branch `proof/oksendal-sde-lean` are changed to match, in `SDEPicardConvergence.lean` and `GeometricBrownianMotionUnique.lean`, with the new module `AnalysisBase.Stochastic.SDEIntegrands`.

The owner also ruled on 19 December 2026 that `measurable` and `adapted` stay asked for all `t ≥ 0`, though the equation is posed on `[0, T]`: a solution on `[0, T]` extends to all times by `X_{min(t, T)}`, which keeps every field, so existence and uniqueness lose nothing. The note `SDE-Solution` says so. The other points of the entry of 18 December (no null sets in the filtration, no `n`-dimensional analogue of `IsContinuousItoProcess`) still await confirmation, and the note needs a new audit of this version.

## 20 December 2026: challenges for ten foundation theorem notes, `Challenges/NumericsBase/FiniteElements/` and `Challenges/AnalysisBase/`

Ten theorem notes had a proof on `main` and no challenge, so the ledger gave them formal evidence "no statement" (`docs/audits/2026-12-20-challenge-coverage.md`). Their definitions are all in `Spec/` (`NumericsBase/Spec/FiniteElements/Mesh.lean`, `AnalysisBase/Spec/GeometricMeasure/Boxes.lean`, `AnalysisBase/Spec/Monotone/Linear.lean`), so each statement is copied from its declaration verbatim, docstring included, and no `Spec/` or `Interface/` file changes.

- Extended: `NumericsBase/FiniteElements/MeshGeometry.lean` gains `Mesh.ae_existsUnique_mem_interior_cell`, `Mesh.setLIntegral_Icc_eq_sum_cell`, `Mesh.setIntegral_Icc_eq_sum_cell`, `Mesh.cell_inter_cell_eq_frontier_inter`, `Mesh.cell_inter_shift_cell_eq_frontier_inter`, `extremePoints_simplexHull`, `Mesh.cell_inter_cell_eq_convexHull` and `Mesh.cell_inter_shift_cell_eq_convexHull`. Its module docstring said they used definitions outside `Spec/`, which stopped being true when `Mesh` and its companions moved to `Spec/FiniteElements/Mesh.lean`. The existing target `volume_restrict_unitCube_Ico_eq_Icc` keeps its statement. The mesh's side facts (compactness, convexity and measurability of cells, and the like) are helpers, and get no challenge.
- New: `AnalysisBase/GeometricMeasure/BrunnMinkowski.lean` (`brunn_minkowski_boxUnion`) and `AnalysisBase/Monotone/MaximalMonotoneAdjoint.lean` (`IsMaximalMonotoneLinear.isSelfAdjoint_of_isFormalAdjoint`).

No statement changes meaning, and every target passes `check_challenge` against the proof already on `main`. This entry records no approval.

## 19 December 2026: the joint measurability of the drift of an Itô process is settled, no file changed

The entries of 17 and 18 December for `Spec/Stochastic/ItoProcess.lean`, `ItoProcessMultidim.lean` and `ContinuousItoProcess.lean` say that the joint measurability of the drift `u` (`measurable_drift`), which Øksendal's Definition 4.1.1 does not ask, awaits the owner's confirmation. It was decided before those entries were written: ruling ST3 of 17 December 2026 in `docs/STOCHASTIC_PLAN.md`, "The drift `u` of an Itô process is jointly measurable, and adapted". The owner confirmed it again on 19 December 2026, after a Codex audit made from a scan of the book, not the registered source, objected to the three notes for lack of a ruling; that audit has been redone from the registered source, and it passes the three notes, citing ST3. No `Spec/`, `Interface/` or challenge file is changed by this entry.

## 19 December 2026: `lean/AnalysisBase/Spec/Stochastic/StochasticDifferentialEquation.lean`, docstring only

The Codex audit of the repaired `IsSDESolution` (`reviews/SDE-Solution.codex.comparison.md`, 19 December 2026) accepted the four new fields and found two statements about the definition that were not true. The definition is unchanged; the module docstring and the note `SDE-Solution` now describe it correctly.

- The docstring and the note said that only the values of `b` and `σ` for `t ≤ T` enter. Since the repair that holds only for the equation and the integrability conditions: `measurable_drift`, `adapted_drift` and the measurability and adaptedness inside `mem_itoClassW` are asked at all times. The entry above, of the same day, says that extending a solution by `X_{min(t, T)}` keeps every field. It keeps them when `b` and `σ` are jointly measurable, as Theorem 5.2.1 assumes; for coefficients measurable only on `[0, T] × ℝⁿ` the coefficients have to be extended too, for instance by `b(min(t, T), x)`.
- The note called the integrals of the equation genuine without saying that this needs a Brownian motion. The docstring and the note's Statement now say that the structure asks nothing of `B` or `P`, and is the book's notion of a solution when `B` is an `m`-dimensional Brownian motion for the filtration, which the theorems assume.

## 19 December 2026: `lean/PDEBase/Spec/Elliptic/Unimodal.lean`, new file

Task HARMONIC-UNIMODAL-NO-CRITICAL-POINTS. The file holds `PDEBase.Elliptic.IsUnimodalOn`: a real function `g` is unimodal on a set `S` if it is nonconstant on `S` and, along some homeomorphism `γ : Circle ≃ₜ S` and some `θ₀ ∈ (0, 2π)`, `t ↦ g (γ (Circle.exp t))` is monotone on `[0, θ₀]` and antitone on `[θ₀, 2π]`. It was first written inside the challenge and the solution; it moves here so that both import one definition. No existing definition changes. This entry records no approval.

## 19 December 2026: `lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean`, docstring only

The Codex audits of `Ito-Class` and `Ito-Integral` (`reviews/Ito-Class.codex.comparison.md` and `reviews/Ito-Integral.codex.comparison.md`, 19 December 2026) found two docstrings that said more than the definitions do. The definitions are unchanged, and the notes already described them correctly.

- `itoClass` said that condition (iii), `E ∫_S^T f² dt < ∞`, is membership in `L²`. That holds for s-finite `P` only: for `P` not s-finite Mathlib's `Measure.prod` is zero, and with counting measure on `ℝ` and `f = 1` the class of `f` is `0` while `E ∫_0^1 f² dt = ∞`. The docstring now says so.
- `itoIntegralCLM` said that outside the Brownian case the extension is `0`. The definition, through `LinearMap.extendOfNorm`, tests whether the elementary integral is bounded, not whether `B` is a Brownian motion, and a deterministic driver can satisfy the bound and give a nonzero extension. The docstring now states the bound.


## 20 December 2026: the projection of Proposition 4.4 and equation (4.16) of AshrafyanGomes2026

Asked by the owner on 20 December 2026 ("you should prove everything"), about the two rows of the
paper's record that read "restricted". The challenge
`Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` gains three targets and no definition; no
existing definition or target changes, and `Spec/Definitions.lean` is unchanged. New targets:
`kernelProj_isProjection`, after `coercivity` (the first assertion of Proposition 4.4, line 961:
`P₀` is linear, maps into `𝒦₀`, is the identity on `𝒦₀` a.e., and is bounded from `L¹` to
`W^{1,1}`), and `normalization_invariance` and `normalization_energy`, after
`diskNormalization_energy` (equation (4.16) and the two sentences after it, for the projection
`kernelProj` of any set; the existing targets state them on a disk). The two normalization targets
assume less than the paper: any set, and any open set. The two new notes,
`AG-Kernel-Projection-Properties` and `AG-Normalization-Invariance-Domains`, need audits. This
entry records no approval.
## 20 December 2026: `lean/AnalysisBase/Spec/Stochastic/LinearFiltering.lean` and `LinearFilteringMultidim.lean`, two new fields each

The Codex audits of `Linear-Filtering-Problem` and `Linear-Filtering-Problem-Multidim` (`reviews/Linear-Filtering-Problem.codex.comparison.md` and `reviews/Linear-Filtering-Problem-Multidim.codex.comparison.md`, 19 December 2026) objected that the noises `U` and `V` were only a pre-Brownian motion for the filtration, with nothing asked of their paths. Their counterexample changes the driver to `U_t = W_t + 1_{t = R}`, with `R = 1 + Φ(W_1)`, which keeps every law and every Itô integral but has a spike at `R` on almost every path, so the definition accepted tuples that the book's continuous drivers exclude. The owner accepted the objection on 20 December 2026 (ruling ST7 of `docs/STOCHASTIC_PLAN.md`, consistent with ST1). `IsLinearFilteringProblem` and `IsLinearFilteringProblemMultidim` gain the fields `ae_continuous_U : ∀ᵐ ω ∂P, Continuous fun t ↦ U t ω` and `ae_continuous_V`, the same for `V`, beside `brownian`, which is unchanged. The project has no filtered Brownian (as opposed to pre-Brownian) structure to put in place of `brownian`. No theorem constructs either structure, so no proof changes; the challenges that assume them (`KalmanBucyFilter`, `KalmanBucyFilterMultidim`, the `LinearFiltering*` challenges) are unchanged as text, and assume more. This entry records no approval.

## 20 December 2026: `lean/AnalysisBase/Spec/Stochastic/CharacteristicOperator.lean`, one new field

The Codex audit of `Ito-Diffusion-Characteristic-Operator` (`reviews/Ito-Diffusion-Characteristic-Operator.codex.comparison.md`, 19 December 2026) gave a one-point counterexample: the process `X_0 = 0`, `X_t = 1` for `t > 0` has `τ_U = 0` for every small open `U ∋ 0`, so the quotient `(E[f(X_{τ_U})] - f(x)) / E[τ_U]` is Lean's `0 / 0 = 0`, and the definition gave `𝒜 f(0) = 0` for `f(y) = y`, where the book's quotient has no meaning. The owner accepted the objection on 20 December 2026 (ruling ST8 of `docs/STOCHASTIC_PLAN.md`). `HasCharacteristicOperatorAt` gains the field `lintegral_firstExitTime_pos : ∀ U, IsOpen U → x ∈ U → 0 < E[τ_U]`. Every Itô diffusion satisfies it, by `lintegral_firstExitTime_pos_of_isItoDiffusion`, which moves from a private lemma of `AnalysisBase/Stochastic/CharacteristicOperator.lean` to `AnalysisBase/Stochastic/DynkinFormula.lean`; the proofs of Theorem 7.5.4, Example 7.5.5 and the harmonic extension (`CharacteristicOperator.lean`, `CharacteristicOperatorCircle.lean`, `HarmonicExtension.lean`) supply it. The challenges `CharacteristicOperator`, `CharacteristicOperatorCircle` and `HarmonicExtension` are unchanged as text, and their conclusions now say more. This entry records no approval.

## 20 December 2026: notes only, for `Ito-Diffusion`, `Ito-Diffusion-Resolvent` and `Linear-Filtering-Innovation-Process`

The owner's rulings of 20 December 2026 on the Codex objections (`reviews/<Note>.codex.comparison.md`, 19 December 2026) change no `Spec/` file for these three notes. `IsItoDiffusion` keeps `measurable_brownian` (ruling ST6), and its note says that this is the book's notion restricted to jointly measurable `B`, and why that restricts nothing essential on a complete space. The Statement of `Ito-Diffusion-Resolvent` asks the processes to be jointly measurable, and that of `Linear-Filtering-Innovation-Process` asks for square-integrable observations and locally integrable paths, says that the Bochner integral gives `0` outside them, and corrects its description of `linearClosedSpan` (ruling ST9). The docstrings of `linearClosedSpan` and `innovation` in `lean/AnalysisBase/Spec/Stochastic/LinearFilteringInnovation.lean` say the same; the definitions are unchanged.

## 20 December 2026: `lean/AnalysisBase/Spec/Stochastic/CharacteristicOperator.lean`, a second new field, and the `HarmonicExtension` challenge

The Codex audits of `Ito-Diffusion-Characteristic-Operator` and `Ito-Diffusion-Harmonic-Extension` (`reviews/Ito-Diffusion-Characteristic-Operator.codex.comparison.md` and `reviews/Ito-Diffusion-Harmonic-Extension.codex.comparison.md`, 20 December 2026) objected that the arbitrary time `untopA` gives at `∞` could matter. For the characteristic operator, a finite lower integral `E[τ_U]` does not make a non-measurable `τ_U` finite almost surely, and their countable–cocountable counterexample has a limit that exists for one fallback time and not for another. For the harmonic extension, `τ_D < ∞` was asked only at the point `x`, while `φ̃` was given by the formula at every `y ∈ D`, so `φ̃` could depend on the fallback at starts that never leave `D` (their counterexample `D = (-1,1) × ℝ`, `b(z) = (z₁, 1)`, `σ = 0`). The owner accepted both objections on 20 December 2026 and restored Øksendal's hypotheses (ruling ST10 of `docs/STOCHASTIC_PLAN.md`). `HasCharacteristicOperatorAt` gains the field `ae_firstExitTime_ne_top`: if `E[τ_U] < ∞` for some open `U ∋ x`, then `τ_U < ∞` almost surely for all small open `U ∋ x`. Theorem 7.5.4 (`AnalysisBase/Stochastic/CharacteristicOperator.lean`) supplies it from the almost sure measurability of `τ_{U₀}` and `τ_U ≤ τ_{U₀}`. In `Challenges/AnalysisBase/Stochastic/HarmonicExtension.lean` both targets, `integral_harmonicExtension_comp_firstExitTime` and `hasCharacteristicOperatorAt_harmonicExtension`, now assume `hτ : ∀ y ∈ D, ∀ᵐ ω ∂P, firstExitTime D 0 (fun t ↦ X y t ω) ≠ ⊤` in place of the same at `x` only, as Example 7.5.6 does; `x` moves after `hτ`. The solutions in `AnalysisBase/Stochastic/HarmonicExtension.lean` copy the new signatures and use `hτ` at `x`. The challenges `CharacteristicOperator` and `CharacteristicOperatorCircle` are unchanged as text. This entry records no approval.

## 20 December 2026: `lean/PDEBase/Spec/Hyperbolic/Wave.lean`, docstring only

The Codex audit of `Wave-Half-Line-Formula` (`reviews/Wave-Half-Line-Formula.codex.comparison.md`, 5 December 2026) found two errors in the docstring of `waveHalfLine`. It said that Evans writes formula (10) on open regions, whereas the printed formula (p. 69) is on `x ≥ t ≥ 0` and `0 ≤ x ≤ t`; and it said that the formula extends continuously across `x = t` when `g 0 = 0`, which is false for discontinuous `g` (`h = 0`, `g = 1` on `(0, ∞)` and `0` elsewhere). The docstring now gives Evans's closed regions and says that `g 0 = 0` makes the branches agree on `x = t`, and that continuity also needs `g` continuous and `h` locally integrable on `[0, ∞)`. The definition is unchanged. This entry records no approval.

## 20 December 2026: `lean/NumericsBase/Spec/FiniteElements/Mesh.lean`, `Mesh.IsShapeRegular` requires `0 < δ`

The Codex audit of `Mesh-Shape-Regularity` (`reviews/Mesh-Shape-Regularity.comparison.md`, 28 November 2026) objected that the definition held for every mesh when `δ ≤ 0`: at `δ = 0` Lean reads `T.diam i / 0` as `0`, so any point of a cell is a center, and at `δ < 0` the radius is negative and no `y` satisfies the bound, whereas the source's shape parameter is positive. The owner accepted the objection on 20 December 2026 ("Require 0 < δ"). `Mesh.IsShapeRegular T δ` is now `0 < δ ∧ ∀ i, ∃ c, …`, the ball condition unchanged. The proofs of `kuhnMesh_isShapeRegular` (`MeshSequence.lean`) and `intervalMesh_isShapeRegular` (`MeshSequenceInterval.lean`) supply the positivity of their constants, and `abs_fderiv_sub_cellSlope_le` (`InterpolationDensity.lean`) takes the ball condition as the second component. The theorems of `InterpolationDensity.lean` keep their separate hypothesis `0 < δ`, now redundant, so that their statements are unchanged. No challenge mentions `IsShapeRegular`. This entry records no approval.

## 21 December 2026: claims in the text of AshrafyanGomes2026

Asked by the owner on 21 December 2026, after a claim-by-claim comparison of the paper with the
challenge found claims made in the paper's text that no target stated. The challenge
`Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` gains eight targets and no definition; no
existing definition or target changes, and `Spec/Definitions.lean` is unchanged. New targets:
`influxDensity_perpGrad`, `totalCollision_perpGrad` and `denseEnergy_eq_symGrad`, after
`sum_sq_symVelGrad` (Section 4.2, lines 486–503 and 641–716: for `ψ ∈ C²(Ω)`, the symmetric part of
`D(D^⊥ψ)` is `A[ψ]`, the total collision functional with `m ≡ 1` is `J[ψ]`, and
`J = (√2/π) ∫ |E(D^⊥ψ)|`); `classA_subset_classB` and `energyB_lebesgue`, after
`representsTD2_iff` (Section 5.1, line 1137, `𝒜 ⊂ ℬ`, and lines 1146–1155, the Lebesgue
decomposition of `𝒥`); `sectorStream_isMin_of_ne`, after `sectorStream_isMin` (lines 2284–2290,
Proposition 6.1 for `κ < 0`); and `diskSaddle_min_attained` and `kernelProj_diskFamily`, after
`diskSaddle_not_minimizer` (Section 6.4, lines 2598–2617: A2–A3 on the disk, attainment of
`min_ℬ 𝒥`, and `P₀ψ_t = 0`). `classA_subset_classB` and `energyB_lebesgue` assume less than the
paper, only an open set. The five new notes, `AG-Dense-Energy-Reduction`, `AG-Class-Inclusion`,
`AG-Relaxed-Energy-Lebesgue`, `AG-Sector-Radial-Flow-Sign` and `AG-Disk-Saddle-Attained`, and the
edited `AG-Dense-Energy-Density`, need audits. This entry records no approval.

## 21 December 2026: the integrated identities of Section 4.2 take the paper's setting

The owner's decision of 21 December 2026, after the Codex audit of `AG-Dense-Energy-Reduction`
(job q1067, `reviews/AG-Dense-Energy-Reduction.codex.comparison.md`) objected to
`totalCollision_perpGrad` and `denseEnergy_eq_symGrad`. The objection: they took any open `Ω` and
`ψ ∈ C²(Ω)` and equated Bochner integrals, so for `Ω = (0,1)²`, `m = 1` and `ψ = 1/x`, whose
collision energy is `+∞`, both sides were `0` (`integral_undef`), as for the zero flow. The paper
(Section 4.2, line 641) assumes `ψ ∈ C²(Ω̄)` on a bounded domain. Both targets now assume
`Bornology.IsBounded Ω` and `ψ` `C²` on an open set containing `closure Ω` (the reading of `C²(Ω̄)`
already used for `Z` in `smooth_optimality`), and each also concludes that its integrand is
integrable on `Ω`, so the energy is finite; the integrals stay Bochner integrals. No definition and
no other target changes, and `influxDensity_perpGrad`, which is pointwise, is unchanged. The note
`AG-Dense-Energy-Reduction` changes with them and needs a new audit; `AG-Relaxed-Energy-Lebesgue`
gains a link and needs one too. This entry records no approval.

## 21 December 2026: the authors' revision of AshrafyanGomes2026

The owner revised the paper on 21 December 2026, after the findings of the formalization, and
asked that the formalization be brought up to date before the revision is posted to arXiv. Three
statements of the revision were not covered, and `Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean`
gains three targets for them; no definition or existing target changes, and `Spec/` is unchanged:
`eq_kernelPoly_of_TD2VanishesOn_loc`, after `eq_kernelPoly_of_TD2VanishesOn` (Lemma 4.1 now
assumes `u ∈ L¹_loc(Ω)`, revision lines 781–792); `tendsto_influx_div_perpGrad`, after
`denseEnergy_eq_symGrad` (Section 4.2, lines 645–648: the limit of Lemma 3.1 for `m ≡ 1` and
`v = D^⊥ψ` without Assumption A1); and `fixedTrace_compactness`, before `coercivity` (the new claim
`cl:fixed_trace_compactness`, lines 954–962). Their notes, `AG-Kernel-Lemma` and
`AG-Dense-Energy-Reduction` (changed) and `AG-Fixed-Trace-Compactness` (new), need audits. This
entry records no approval.

## 21 December 2026: the challenge of AshrafyanGomes2026 states the headline results

On the owner's instruction of 21 December 2026, the challenge should state the paper's main
results, not every lemma and proof step. `Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean`
now has 13 targets, one for each headline result, in the paper's order: Lemma 3.1
(`influx_smallRadius`), Proposition 3.2 (`collisionIntegral_closedForm`), Lemma 4.1
(`eq_kernelPoly_of_TD2VanishesOn_loc`), Proposition 4.2 (`zeroTraceKernel_geometry`), Proposition
4.4 (`dense_coercivity`), Theorems 5.4 and 5.5 (`relaxed_existence`, `strict_recovery`), Theorem
5.6 (`relaxation_identity_min`), Proposition 5.7 (`dense_duality_optimality`), Proposition 5.8
(`smooth_optimality`), Proposition 6.1 (`sectorStream_isMin`), Corollary 6.2
(`zeroCollision_minimizers`) and Proposition 6.3 (`squareFamily_nonuniqueness`). Eight are new:
each is the conjunction of earlier targets that stated parts of one result, proved in
`lean/Papers/AshrafyanGomes2026/Headline.lean` from those theorems. Proposition 4.2 and Corollary
6.2 now take the hypotheses of their off-disk part (bounded, connected, `hext`) for the disk part
too, which a disk satisfies. Nine definitions that no headline target uses (`symVelGrad`,
`denseEnergy`, `symGradPairing`, `symGradVariation`, `bdNorm`, `disk`, `diskFamily`,
`diskKernel`, `sectorField`) leave that file; no definition changes, and `Spec/` is unchanged.

The 37 targets of the paper's further results (Remark 3.3, Section 4.2, (4.12), Example 4.3,
Claim 1, the projection of Proposition 4.4, (4.16), Remark 4.5, Section 5.1, Lemma 5.1,
Proposition 5.2, Corollary 5.3, Proposition 6.1 for `κ ≠ 0`, Section 6.4) move unchanged to the new
supplementary challenge `Challenges/Papers/AshrafyanGomes2026/Supplementary.lean`, with all the
definitions, so their 19 notes keep their statements and audits and name the new challenge. The
other 21 targets, the parts of the eight joined results and the proof steps of Propositions 6.1
and 6.3 (`TD2_sectorStream`, `sectorField_interior`, `sectorField_natural_bc`,
`denseEnergy_sectorStream`, `sectorStream_smooth`, `TD2_squareFamily`, `TD2_squareFamily_fst_pos`,
`denseEnergy_squareFamily`, `intensity_squareFamily`) and the `W^{1,1}` form of Lemma 4.1, are no
longer targets; they stay proved, as lemmas of the solution. The ten notes whose target changed,
`AG-Influx-Asymptotics`, `AG-Collision-Integral-Closed-Form`, `AG-Kernel-Lemma`,
`AG-Kernel-Geometry`, `AG-Coercivity`, `AG-Relaxation-Identity`, `AG-Dense-Duality`,
`AG-Sector-Radial-Flow`, `AG-Zero-Energy-Minimizers` and `AG-Square-Nonuniqueness`, need audits.
This entry records no approval.

## 26 December 2026: exact statements for FerreiraGomesUcer2025 and GomesUcer2026

On the owner's instruction, two new challenges state what the recorded restrictions of these papers
left open. No existing `Spec/` file, challenge or definition changes.

- `Challenges/Papers/FerreiraGomesUcer2025/Exact.lean`, with the copy `Spec/Exact.lean`, states the
  paper's three main theorems in its own terms: `H` Lebesgue measurable, Euclidean norms, no
  periodicity asked of `V`, any natural dimension, the limiting flux determined by `D_pH`, test densities with a positive
  essential infimum, and `L^1` and `W^{1,1}` in the definitions of solution. A fourth target proves
  the limit in (H2). The registry's rows for the three theorems now name these. The Palomar challenge
  `MainTheorems.lean` stays as submitted, by the owner's ruling of 4 December 2026.
- `Challenges/Papers/GomesUcer2026/Supplementary.lean`, with the copy `Spec/Supplementary.lean`,
  repeats the definitions of `MainTheorems.lean` and proves that three of them lose nothing: the
  pair of conditions in Definition 1.1 is the distributional inequality, the two conditions of
  Definition 1.7 are equivalent, and Assumptions 2 to 6 with the Euclidean norm imply the forms used.

The fifteen new notes need audits. This entry records no approval.
## 22 December 2026: `lean/AnalysisBase/Spec/Holder/Taylor.lean`, new

`taylorPoly`, the order-`k` Taylor polynomial of a function between real normed spaces, moves here
from `lean/AnalysisBase/Holder/TaylorJets.lean`, with the same name, namespace, signature and body.
It has a note, `Taylor-Poly`, and the headline results of that module state facts about it, so it
belongs in the specification layer, and `Challenges/AnalysisBase/Holder/TaylorJets.lean` can now
state all of them. The challenge is new on the same branch. The owner agreed to the move on 22
December 2026; it awaits the panel's audits. This entry records no approval.
