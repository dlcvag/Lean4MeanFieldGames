# Report for `FRIEDMAN-L1-NONREFLEXIVE`

## Summary

Completed the delegated task `FRIEDMAN-L1-NONREFLEXIVE` on branch `work/FRIEDMAN-L1-NONREFLEXIVE` in `~/WorkLocal/lean4mfg/delegated/FRIEDMAN-L1-NONREFLEXIVE`.

## 1. What was stated and proved

In `lean/AnalysisBase/Lp/L1NotReflexive.lean` (`namespace AnalysisBase.Lp`), with matching proposal in `docs/proposals/FRIEDMAN-L1-NONREFLEXIVE.md`:

- **`AnalysisBase.Lp.not_reflexive_l1_open`** (proposed note `L1-Not-Reflexive`, Friedman, *Foundations of Modern Analysis*, Dover, 1982, Section 4.14, Corollary 4.14.7, printed p. 181):

```lean
theorem not_reflexive_l1_open {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ¬ Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 (volume.restrict Ω)))
```

  Proved directly via sequential Eberlein–Šmulian (`AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive`, cf. Brezis, §4.3, Remark 5): fixing `B(x₀, r) ⊆ Ω`, the normalized indicators of the shrinking balls `B_k = B(x₀, r / (k + 1))` have unit `L¹(Ω)` norm; a weakly convergent subsequence `u_{φ k} ⇀ u₀` would have `∫_Ω u₀ = 1` yet `∫_{Ω \ B_m} u₀ = 0` for every `m`, and dominated convergence gives `∫_Ω u₀ = 0` since `{x₀}` has Lebesgue measure zero when `0 < n`.

### Edge-case finding (`n = 0` and `Ω = ∅`)

- **`n = 0` counterexample (`reflexive_l1_univ_fin_zero`, proved as a private lemma in `L1NotReflexive.lean`):** The task's informal one-line summary "`L^1(Ω)` is not reflexive for a nonempty open `Ω ⊆ ℝ^n`" omits `0 < n`. In Friedman's book, Euclidean space `R^n` is defined only for positive integers `n ≥ 1` (Section 1.7, printed p. 16; Section 3.1, Example 7, printed p. 94). In Lean, `EuclideanSpace ℝ (Fin 0)` is a singleton (`Unique`) with positive finite Lebesgue measure (`volume Set.univ = 1`), so for `n = 0` and `Ω = Set.univ`, `Ω` is open and nonempty, yet `Lp ℝ 1 (volume.restrict Ω)` is one-dimensional and **is reflexive**. Accordingly, `(hn : 0 < n)` is included in `not_reflexive_l1_open`.
- **`Ω = ∅` counterexample (`reflexive_l1_empty`, proved as a private lemma in `L1NotReflexive.lean`):** Friedman's printed Corollary 4.14.7 writes "The space `L¹(Ω)` is not reflexive" for an open set `Ω ⊂ R^n` (Problem 4.14.2, p. 184). For `Ω = ∅`, `volume.restrict ∅ = 0` and `Lp ℝ 1 (volume.restrict ∅)` is the zero space, which is trivially reflexive; `(hΩ_ne : Ω.Nonempty)` makes the standard nonempty-domain convention explicit.

## 2. What Mathlib or the library already had

- **Friedman, Theorem 4.10.6 (printed p. 161)** — *A Banach space is reflexive if and only if its dual space is reflexive* — is **already on `main`** in two places:
  1. `AnalysisBase.FunctionalAnalysis.reflexive_iff_dual_reflexive` in `lean/AnalysisBase/FunctionalAnalysis/Kakutani.lean` (proposal `docs/proposals/FA-KAKUTANI.md`), and
  2. `AnalysisBase.FunctionalAnalysis.reflexive_iff_strongDual_reflexive` in `lean/AnalysisBase/FunctionalAnalysis/Separability.lean` (proposal `docs/proposals/FA-SEPARABILITY.md`).
  Per `TASK.md` ("Also Theorem 4.10.6 (p. 161), a Banach space is reflexive if and only if its dual is, if it is not already on `main`"), Theorem 4.10.6 was dropped rather than duplicated.
- **Related `L^p` and sequence-space results already on `main`:**
  - `AnalysisBase.Lp.reflexive_lp` (`lean/AnalysisBase/Lp/Reflexive.lean`) and `AnalysisBase.Lp.reflexive_lp_of_sigmaFinite` (`lean/AnalysisBase/Lp/DualitySigmaFinite.lean`) prove reflexivity of `Lp ℝ p μ` for `1 < p < ∞`.
  - `AnalysisBase.Lp.endpoint_sequence_spaces_not_reflexive` (`lean/AnalysisBase/Lp/SequenceSpaces.lean`) proves non-reflexivity of the discrete sequence spaces `ℓ¹`, `ℓ^∞`, and `c₀`.
  - Non-reflexivity of `L¹(Ω)` for nonempty open `Ω ⊆ ℝⁿ` (`0 < n`) was present in neither Mathlib nor `lean/`.

## 3. What is left

Nothing is left unproved: Corollary 4.14.7 is stated and proved without `sorry` or extra axioms, and Theorem 4.10.6 is already on `main`.

## 4. New public definitions needing owner approval

**None.** No new public definitions were introduced (`setIntegralCLM` is `private`).

## 5. Uncertainties / notes for review

- Following project convention (`plan.md` §14, `AnalysisBase.Lp`, and `AnalysisBase.FunctionalAnalysis`), `L¹(Ω)` is formalized over real scalars (`Lp ℝ 1 (volume.restrict Ω)`) and dimension positivity is written `(hn : 0 < n)` (matching `AnalysisBase.Sobolev.poincare_bounded_support_c1`).
- Friedman's proof of Corollary 4.14.7 routes through Problem 4.14.2 (`L^∞(Ω)` is not separable), which is an exercise not requested in this task; our proof uses sequential Eberlein–Šmulian (`exists_subseq_weakly_tendsto_of_reflexive`) on normalized shrinking-ball indicators to prove the exact same statement directly.
