# Fidelity audit: Effective-Hamiltonian-Large-Oscillation

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex:1450–1474, 1750–1762` (Tran2021, author source).

Corollary 4.33: continuous coercive even H≥0, zero set boundary of a bounded domain U, H=max(H₁,H₂). Continuous even H₁ is coercive quasiconvex, equals H outside U and is negative inside; continuous even H₂ equals H inside U, is negative outside closure U (the printed complement is contradictory at the boundary), and tends to −∞. Unlike 4.28, quasiconcavity of H₂ is not required. V is continuous periodic, with arbitrary minimum. If osc V≥max(cl U)H=max H₂, then Hbar=max(Hbar₁,−min V) pointwise and Hbar is quasiconvex.

## Binder and hypothesis inventory

Rows shared by several listed targets apply to every occurrence; target-specific rows are identified.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | source |
| H : ℝⁿ → ℝ | source |
| H₁ : ℝⁿ → ℝ | source |
| H₂ : ℝⁿ → ℝ | source |
| V : ℝⁿ → ℝ | source |
| U : Set ℝⁿ | source |
| hH_nn : ∀ p, H p ≥ 0 | source |
| hH_min : ∃ p, H p = 0 | source |
| hU_open : IsOpen U | source |
| hU_bdd : bounded U | source |
| hH_zero : zero set = frontier U | source |
| hH_even : ∀ p, H(−p)=H p | source |
| hH_max : ∀ p, H p=max(H₁ p,H₂ p) | source |
| hH₁_cont : continuous H₁ | source |
| hH₁_qconv : quasiconvex H₁ | source |
| hH₁_even : even H₁ | source |
| hH₁_out : ∀ p ∉ U, H₁ p=H p | source |
| hH₁_in : ∀ p ∈ U, H₁ p<0 | source |
| hH₂_cont : continuous H₂ | source |
| hH₂_even : even H₂ | source |
| hH₂_in : ∀ p ∈ U, H₂ p=H p | source |
| hH₂_out : negativity off closure U; corrected reading, misprints/Tran2021.md row 35 | source |
| hH₂_lim : H₂ tends to −∞ at spatial infinity | source |
| hV : continuous V | source |
| hVp : periodic V | source |
| y₀ : minimum point | source |
| y₁ : maximum point | source |
| hy₀ : ∀ y, V y₀ ≤ V y | source |
| hy₁ : ∀ y, V y ≤ V y₁ | source |
| hosc : ∀ p ∈ closure U, H p ≤ V y₁−V y₀ | source |
| formula-only p : ℝⁿ | source |
| hHV : IsPeriodicCoerciveHamiltonian for the indicated Hamiltonian | standing |
| hHV.continuous : joint continuity | standing |
| hHV.periodic : all integer shifts k, positions y and momenta p | standing |
| hHV.coercive : ∀ M, ∃ R, ∀ y,p, R≤‖p‖ → M≤H(y,p) | standing |
| hH₁V : IsPeriodicCoerciveHamiltonian for the indicated Hamiltonian | standing |
| hH₁V.continuous : joint continuity | standing |
| hH₁V.periodic : all integer shifts k, positions y and momenta p | standing |
| hH₁V.coercive : ∀ M, ∃ R, ∀ y,p, R≤‖p‖ → M≤H(y,p) | standing |
| effectiveHamiltonian: chosen cell constant c | source |
| IsCellConstant: witness v : ℝⁿ → ℝ | source |
| IsCellConstant: Continuous v | source |
| IsCellConstant: IsPeriodic v | source |
| IsPeriodic: every integer shift k and position y | standing |
| IsCellConstant: IsCellSolution at the specified momentum and level | source |
| IsCellSolution: static subsolution inequality for every y and supergradient q | source |
| IsCellSolution: static supersolution inequality for every y and subgradient q | source |
| Fréchet differential tests: every positive error η and sufficiently close point z | source |
| quasiconvexity: all sublevels, or all line segments and their weights | source |

## Source against note; note against Lean

Both signatures at `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianOneWell.lean:42` and `:70` match Corollary 4.33 after the explicitly documented boundary correction. No production solution is present for these queued declarations; their Lean statements are the challenge targets, not proved results.

I checked the source conditions at `literature/books/Tran2021/chapter-periodic.tex:1453`–`:1473` and the corollary at `:1750`–`:1762`. The note correctly omits quasiconcavity of H₂, keeps evenness, and allows arbitrary min V. The inequality over every point of closure U is the same as the maximum inequality on that compact set. The equality of that maximum with max H₂ is a consequence of continuity, agreement inside, and negativity off the closure. The table's corrected hH₂_out reading follows the source's actual proof at line 1611 and is recorded as misprint 35 and finding TRAN-THM-4-28-CLOSURE; imposing the printed negativity on the boundary would contradict H₂=H=0 there.

Although the note calls omission of connectedness a generalization, connectedness already follows: U={H₁<0}, since H≥0 off U. A strict sublevel of a quasiconvex function is convex. Also U is nonempty since its frontier is nonempty (H has a zero). Thus U is a domain in positive dimension; there is no unclassified extra hypothesis or unsupported generalization.

## Constants, definitions, and traps

There are no estimate witnesses. y₀ and y₁ are arbitrary extremizers: their values are unique, so the right-hand side does not depend on their selection. Coercivity of each separable Hamiltonian is equivalent to that of its momentum part, because the continuous periodic V is bounded. Every field of both bundles is listed above. The epsilon-selected effective Hamiltonians have genuine unique cell constants; no fallback extremum is used. The theorem needs the full large-oscillation threshold, including equality, and states both the max formula and global quasiconvexity.

Nonvacuity in positive dimension: take U the unit ball, H=(‖p‖²−1)², H₁=H outside U and ‖p‖²−1 inside, H₂=H inside U and 1−‖p‖² outside. These functions are continuous and even; H₁ is quasiconvex, H₂ tends to −∞. Take V(y)=1−cos(2πy₁), whose oscillation is 2≥max over closure U of H=1. At n=0 the zero-set/boundary assumptions are incompatible; this harmless endpoint is explicitly noted and is not the only case supported by the theorem. No derivatives, integrals or divisions appear. The known support, duality and weak-compactness traps are inapplicable.

Verdict: PASS

Mechanical warnings: `mfg.py coherence` reported 1421 notes, 0 problems, plus the informational 349 upstream declarations without notes. No zero-argument Prop warning was printed. The inspected closure has no fixed theorem assumed as a Prop field. Final form verification is `mfg.py audit-form`; no new build or proof audit is claimed.
