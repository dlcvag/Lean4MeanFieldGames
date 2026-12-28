# Report: `LP-SEQUENCE-SPACES`

## What was done

- Wrote `docs/proposals/LP-SEQUENCE-SPACES.md` proposing exact Lean 4 signatures in namespace
  `AnalysisBase.Lp` (module `AnalysisBase.Lp.SequenceSpaces`, using only Mathlib definitions and
  `open scoped ENNReal`) for all three sequence-space results from Brezis, *Functional Analysis,
  Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`, §11.3,
  printed pp. 358–360):
  1. `Linfty-Sequences-Not-Separable` (`AnalysisBase.Lp.not_separableSpace_lp_infty`, Brezis
     Proposition 11.17, printed p. 358): `lp (fun _ : ℕ => ℝ) ∞` is not separable, proved by
     Cantor-style diagonalization (`b n = -1` if `0 ≤ a n n` else `1`) against any putative dense
     sequence `a`.
  2. `C0-Dual-Is-L1` (`AnalysisBase.Lp.c0_dual_is_l1`, Brezis Proposition 11.19, printed p. 359):
     there exists a linear isometric equivalence
     `T : StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ) ≃ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 1` representing
     every continuous linear functional `φ` on `c₀` via the series pairing
     `φ x = ∑' n, T φ n * x n`. Both directions are proved constructively: `T φ` evaluates `φ` at
     finitely supported unit vectors with norm bound obtained by testing against sign vectors on
     each `Finset ℕ`, and `T.symm u` sums `u n * x n` using norm-convergence of finite truncations
     in `ZeroAtInftyContinuousMap ℕ ℝ`.
  3. `Endpoint-Sequence-Spaces-Not-Reflexive`
     (`AnalysisBase.Lp.endpoint_sequence_spaces_not_reflexive`, Brezis Proposition 11.21, printed
     p. 360): none of `lp (fun _ : ℕ => ℝ) 1`, `lp (fun _ : ℕ => ℝ) ∞`, or
     `ZeroAtInftyContinuousMap ℕ ℝ` is reflexive (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ _)`):
     - `c₀` is non-reflexive by pulling back `lp.tsumCLM ℝ ℕ ℝ` along `c0DualEquiv`, which would
       force any representing null sequence `x` to satisfy `x n = 1` for all `n`.
     - `ℓ^∞` is non-reflexive because `c₀` embeds linearly and isometrically onto a complete (hence
       closed) subspace of `ℓ^∞` via `lpBCFₗᵢ`, so reflexivity of `ℓ^∞` would imply reflexivity of
       `c₀` by `AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed`.
     - `ℓ¹` is non-reflexive by applying sequential Eberlein–Šmulian
       (`AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive`) to the bounded
       standard basis sequence `n ↦ lp.single 1 n 1` and testing any weakly convergent subsequence
       `e (φ k)` against the bounded functional summing over `{φ (2 * k) | k : ℕ}`.
- Verified character-for-character agreement between all three proposed signatures in
  `docs/proposals/LP-SEQUENCE-SPACES.md` and `lean/AnalysisBase/Lp/SequenceSpaces.lean`, and ran
  `lake build AnalysisBase.Lp.SequenceSpaces check_axioms`,
  `lake exe check_axioms AnalysisBase.Lp.SequenceSpaces`, and `python3 tools/mfg.py check`.

## Uncertainties and design choices

- **Scope of Proposition 11.21:** Brezis's Proposition 11.21 states that $\ell^1$, $\ell^\infty$,
  $c$, and $c_0$ are not reflexive. Matching `TASK.md` ("the spaces of summable, bounded and null
  sequences are not reflexive"), `endpoint_sequence_spaces_not_reflexive` states non-reflexivity of
  the three canonical Mathlib sequence spaces `lp (fun _ : ℕ => ℝ) 1`, `lp (fun _ : ℕ => ℝ) ∞`, and
  `ZeroAtInftyContinuousMap ℕ ℝ`, omitting $c$ (whose dual in Brezis's Proposition 11.20 is also
  outside this packet). This restriction is explicitly recorded in
  `docs/proposals/LP-SEQUENCE-SPACES.md`.
- **Formulation of `C0-Dual-Is-L1`:** Stating `∃ T : StrongDual ℝ (ZeroAtInftyContinuousMap ℕ ℝ) ≃ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 1, ∀ φ x, φ x = ∑' n, T φ n * x n` as a `Prop` avoids introducing a
  new public `def` while simultaneously capturing both directions of the isometric isomorphism
  $(c_0)^\star \simeq_{\mathrm{li}} \ell^1$ and Brezis's unique series representation formula.

## Surprises

- None: `ZeroAtInftyContinuousMap ℕ ℝ` integrates smoothly with `DiscreteTopology ℕ`,
  `Filter.cocompact_eq_cofinite`, `Nat.cofinite_eq_atTop`, and `lpBCFₗᵢ`, yielding a compact
  463-line file with zero custom definitions or axioms beyond `propext`, `Classical.choice`, and
  `Quot.sound`.
