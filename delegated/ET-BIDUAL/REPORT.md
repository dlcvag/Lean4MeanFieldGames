# Report: `ET-BIDUAL`

## Summary

Formalized all three results of Ekeland and Témam, *Convex Analysis and Variational Problems* (Classics in Applied Mathematics 28, SIAM, 1999), Chapter III, Section 6.1 (pp. 69–71) in `lean/AnalysisBase/Convex/BidualProblem.lean`, with statement proposals in `docs/proposals/ET-BIDUAL.md`.

## Results Proved

All declarations live in namespace `AnalysisBase.Convex`, with zero `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`bidual_duality_chain`** — eq. `(6.3)` (p. 70):
   - For any real normed spaces `V`, `Y` and `Φ : V × Y → EReal`:
     `(⊥ : EReal) ≤ sup 𝒫* ∧ sup 𝒫* ≤ inf 𝒫** ∧ inf 𝒫** ≤ inf 𝒫 ∧ inf 𝒫 ≤ (⊤ : EReal)`.
   - Proved directly from the definition of `conjugate` (`AnalysisBase.Spec.Convex.Basic`) and `biconjugate_inclusion_le`.

2. **`bidual_strong_duality_of_continuous`** — eq. `(6.5)` (p. 70):
   - For `Φ ∈ Γ₀(V × Y)` satisfying the continuity qualification `(2.7)` (Proposition III.2.3, p. 52 — note that `(2.7)` is on printed page 52, not p. 50 as noted in `TASK.md`):
     `∃ u₀ : V, Φ (u₀, 0) ≠ ⊤ ∧ ContinuousAt (fun p : Y => Φ (u₀, p)) 0`,
     we have `inf 𝒫 = inf 𝒫** ∧ inf 𝒫** = sup 𝒫*`.
   - Proved by combining `(6.3)` with `inf 𝒫 ≤ sup 𝒫*`: the `inf 𝒫 = ⊥` case is immediate, and when `inf 𝒫 ≠ ⊥`, the perturbation value function `h(p) = ⨅ u, Φ (u, p)` is shown to be proper, convex on its effective domain (Lemma III.2.1, p. 50), and bounded above on a ball around `0`, so `AnalysisBase.Convex.subdifferential_nonempty_of_upper_bound` (`Subgradients.lean`) yields a subgradient `p* ∈ ∂h(0)` giving `h 0 ≤ -Φ*(0, p*) ≤ sup 𝒫*`.

3. **`bidual_weak_solutions_of_coercive`** — Proposition III.6.1 (pp. 70–71):
   - For real Banach spaces `V`, `Y`, `Φ ∈ Γ₀(V × Y)` satisfying `(2.7)` (which automatically implies `dom Φ(·, 0) ≠ ∅`) and coercivity `(6.6)` (`∀ C : ℝ, ∃ R : ℝ, ∀ u : V, R ≤ ‖u‖ → (C : EReal) ≤ Φ (u, 0)`):
     - `𝒫**` has at least one minimizer `u** ∈ V**` (a weak solution of `𝒫`), and
     - every minimizing sequence `u : ℕ → V` of `𝒫` has at least one `σ(V**, V*)`-cluster point (`MapClusterPt`) in `WeakDual ℝ (StrongDual ℝ V)`, and every such cluster point solves `𝒫**`.
   - Proved using `bidual_strong_duality_of_continuous`, `exists_affine_minorant` and `fenchel_moreau` (`Biconjugation.lean`), `WeakDual.isCompact_closedBall` (Banach–Alaoglu), and weak-star lower semicontinuity of `u** ↦ Φ**(u**, 0)` (`lowerSemicontinuous_bidual_fst`).

## Notes on Book Wording and Discrepancies

- **Page reference for `(2.7)`:** Qualification `(2.7)` and Proposition III.2.3 appear on printed page 52 (PDF page 67), whereas printed page 50 has Lemmas III.2.1–III.2.2.
- **Cluster points vs. convergent subsequence (p. 70):** We agree with `TASK.md`. Ekeland and Témam's proof on p. 70 claims a bounded minimizing sequence in `V` "contains a subsequence which converges" for `σ(V**, V*)`. That requires sequential compactness of weak-star closed balls in `V**` (e.g., metrizability when `V*` is separable), which fails in general non-reflexive Banach spaces (e.g., for `V = ℓ¹`, `V* = ℓ^∞`, the unit basis `(e_n)` has no `σ((ℓ^∞)*, ℓ^∞)`-convergent subsequence). The theorem statement uses the mathematically valid cluster-point form (`MapClusterPt` in `WeakDual ℝ (StrongDual ℝ V)`), which follows unconditionally from Banach–Alaoglu.
- **No new public definitions:** `(u**, 0) ∈ V** × Y**` is represented inline via `u**.comp ((ContinuousLinearMap.compL ℝ V (V × Y) ℝ).flip (ContinuousLinearMap.inl ℝ V Y))`, and `(0, p*) ∈ V* × Y*` via `(0 : StrongDual ℝ V).coprod pstar`.
- **Reused library/Mathlib results:** `AnalysisBase.Convex.fenchel_moreau`, `AnalysisBase.Convex.exists_affine_minorant` (`Biconjugation.lean`), `AnalysisBase.Convex.subdifferential_nonempty_of_upper_bound` (`Subgradients.lean`), `WeakDual.isCompact_closedBall`, `WeakDual.eval_continuous`, `NormedSpace.inclusionInDoubleDual`.

## Verification

All commands ran sequentially in `~/WorkLocal/lean4mfg/delegated/ET-BIDUAL` on branch `work/ET-BIDUAL`:

1. `lake build AnalysisBase.Convex.BidualProblem check_axioms`
   - `Build completed successfully (9057 jobs).` (0 errors, 0 linter warnings in `BidualProblem.lean` beyond the standard `imports Mathlib` notice).
2. `lake exe check_axioms AnalysisBase.Convex.BidualProblem`
   - `check_axioms: OK (70 declarations)`
3. `python3 tools/mfg.py check`
   - `check_replay: OK (11359 declarations in 472 modules), in 80 s`
   - `check_axioms: OK (10520 declarations)`
   - `coherence: 549 notes, 0 problems`
   - Exited with code `0`.
