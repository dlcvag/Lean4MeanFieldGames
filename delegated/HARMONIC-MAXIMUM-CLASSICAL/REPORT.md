# Report: `HARMONIC-MAXIMUM-CLASSICAL`

## What Was Stated and Proved

Both target theorems from A. Friedman, *Foundations of Modern Analysis* (`friedmanFoundationsModernAnalysis1982`), Section 4.9, printed p. 156 (PDF p. 82; standing definitions on printed p. 155, PDF p. 81; two printed pages per PDF page, PDF page $k$ holds printed pages $2k - 8$ and $2k - 7$) were stated and proved in `lean/PDEBase/Elliptic/HarmonicMaximum.lean` (namespace `PDEBase.Elliptic`), with proposals and exact character-for-character signatures recorded in `docs/proposals/HARMONIC-MAXIMUM-CLASSICAL.md`:

1. **`PDEBase.Elliptic.harmonic_weak_maximum_principle`** (proposed note `Harmonic-Weak-Maximum-Principle`; Friedman §4.9, Theorem 4.9.2, printed p. 156):
   For $0 < n$, a bounded nonempty open set $U \subseteq \mathbb{R}^n$, and $u : \mathbb{R}^n \to \mathbb{R}$ harmonic on $U$ (`InnerProductSpace.HarmonicOnNhd u U`) and continuous on $\overline{U}$ (`ContinuousOn u (closure U)`), $u$ attains its maximum over $\overline{U}$ at a point of $\partial U$ (`∃ y ∈ frontier U, ∀ x ∈ closure U, u x ≤ u y`) and satisfies `sSup (u '' closure U) = sSup (u '' frontier U)`.
   - Proved as a corollary of `PDEBase.Elliptic.weak_maximum_principle` (`a x i j = if i = j then 1 else 0`, `b = 0`, `θ = 1`) via a private bridge lemma `laplacian_euclid_eq_sum_fderiv` identifying Mathlib's `Δ u x` on `EuclideanSpace ℝ (Fin n)` with $\sum_{i=1}^n D^2 u(x)(e_i, e_i)$.

2. **`PDEBase.Elliptic.harmonic_dirichlet_uniqueness`** (proposed note `Harmonic-Dirichlet-Uniqueness`; Friedman §4.9, Theorem 4.9.1, printed p. 156):
   For $0 < n$, a bounded nonempty open set $U \subseteq \mathbb{R}^n$, and $u_1, u_2 : \mathbb{R}^n \to \mathbb{R}$ harmonic on $U$ and continuous on $\overline{U}$ such that $u_1 = u_2$ on $\partial U$ (`frontier U`), $u_1 = u_2$ throughout $\overline{U}$ (`closure U`).
   - Proved directly from `harmonic_weak_maximum_principle` applied to $u_1 - u_2$ and $u_2 - u_1$ using `HarmonicOnNhd.sub`, following Friedman's deduction on p. 156.

## What Mathlib and the Library Already Had

- **Mathlib** (`Mathlib/Analysis/InnerProductSpace/Harmonic/` and `Mathlib/Analysis/InnerProductSpace/Laplacian.lean`): defines `Laplacian.laplacian` (`Δ`), `InnerProductSpace.HarmonicAt`, `InnerProductSpace.HarmonicOnNhd`, and `InnerProductSpace.HarmonicContOnCl`. Under `Mathlib/Analysis/Complex/Harmonic/` it also has 2D complex-plane harmonic results (local analyticity, circle mean-value property, Poisson representation on disks, and Liouville's theorem on `ℂ`). Searches across `.lake/packages/mathlib` confirmed that Mathlib has **no** maximum principle for harmonic functions on bounded open sets in $\mathbb{R}^n$ and **no** uniqueness theorem for the Dirichlet problem.
- **Library** (`lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean`): contrary to the note in `TASK.md` calling `WeakMaximumPrinciple.lean` "the library's weak-solution version", `WeakMaximumPrinciple.lean` already proves the **classical** ($C^2(U) \cap C(\overline{U})$) weak maximum principle (`PDEBase.Elliptic.weak_maximum_principle`) and classical Dirichlet uniqueness (`PDEBase.Elliptic.classical_dirichlet_uniqueness`) for general uniformly elliptic nondivergence operators written in explicit coordinate Fréchet second derivatives, with no mention of Mathlib's `HarmonicOnNhd` or `Δ`. `HarmonicMaximum.lean` therefore provides the clean harmonic interface on `HarmonicOnNhd` as thin corollaries of `WeakMaximumPrinciple` rather than duplicating the perturbation proof.

## Non-Vacuity and Edge Cases Checked

- **Dimension $n = 0$ (`hn : 0 < n`)**: In `EuclideanSpace ℝ (Fin 0)` (a singleton), $U = \mathrm{univ}$ is open, bounded, and nonempty, yet `frontier U = ∅`. Without `0 < n`, both theorems would be **false**: $u \equiv 1$ falsifies Theorem 4.9.2 (`sSup (u '' closure U) = 1 ≠ 0 = sSup ∅` and no $y \in \partial U$ exists), and $u_1 \equiv 0$, $u_2 \equiv 1$ falsify Theorem 4.9.1 (vacuously equal on $\partial U = \emptyset$ while distinct on $\overline{U}$).
- **Empty domain $U = \emptyset$ (`hUne : U.Nonempty`)**: Without `U.Nonempty`, boundary attainment in Theorem 4.9.2 is false ($\partial \emptyset = \emptyset$), `sSup` degenerates to Mathlib's `0` default on `∅`, and the boundary hypothesis of Theorem 4.9.1 quantifies over `∅`. With `0 < n`, `IsOpen U`, `Bornology.IsBounded U`, and `U.Nonempty`, both `closure U` and `frontier U` are nonempty compact sets.
- **Openness and `HarmonicOnNhd`**: Because `IsOpen U` holds, Mathlib's `HarmonicOnNhd u U` (`∀ x ∈ U, ContDiffAt ℝ 2 u x ∧ Δ u =ᶠ[𝓝 x] 0`) is equivalent to $u \in C^2(U)$ with $\Delta u(x) = 0$ for all $x \in U$, and depends only on values of $u$ on $U$.

## What Is Left Out

Nothing was left out; both requested results are proved with no `sorry`s and no extra axioms.

## New Definitions

**None.** No new definitions, structures, or `abbrev`s were introduced. (Note: when vault notes are later created from `docs/proposals/HARMONIC-MAXIMUM-CLASSICAL.md`, the upstream Mathlib predicate `InnerProductSpace.HarmonicOnNhd` in their statement closure will need an upstream note under `plan.md` §14.)

## Points for Owner Consideration

1. **`HarmonicOnNhd u U` + `ContinuousOn u (closure U)` vs. `HarmonicContOnCl u U`**: Mathlib also provides a 2-field bundle `InnerProductSpace.HarmonicContOnCl u U` (`Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl`). We kept `HarmonicOnNhd u U` and `ContinuousOn u (closure U)` separate to match Friedman's two explicit clauses, mirror `PDEBase.Elliptic.WeakMaximumPrinciple`, and avoid pulling an extra upstream predicate wrapper into the statement closure (`plan.md` §14).
2. **Maximum-only vs. maximum-and-minimum in Theorem 4.9.2**: Friedman's Theorem 4.9.2 states only $\max_{\overline{\Omega}} u = \max_{\partial \Omega} u$ (unlike Evans §6.4.1 Theorem 1, which states both maximum and minimum), so `harmonic_weak_maximum_principle` states only the maximum to match the source faithfully; the minimum follows immediately by applying it to `-u` via `HarmonicOnNhd.neg`.
