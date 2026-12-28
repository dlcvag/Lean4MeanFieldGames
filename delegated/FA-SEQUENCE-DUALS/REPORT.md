# Report for `FA-SEQUENCE-DUALS`

## Summary

Formalized and proved all four results from Chapter 11 (Sections 11.2 and 11.3, printed pp. 355–360)
of Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), in
`lean/AnalysisBase/FunctionalAnalysis/SequenceDuals.lean` (namespace
`AnalysisBase.FunctionalAnalysis`), and wrote their exact signature proposals in
`docs/proposals/FA-SEQUENCE-DUALS.md`:

1. **`annihilator_finiteDimensional_and_finrank_eq`** (Proposition 11.13, p. 355, proposed note
   `Annihilator-Dimension-Codimension`):
   Proved that for a closed subspace $M \subset E$ of a Banach space $E$ and its annihilator
   $M^\perp \subset E^*$:
   - (a) `FiniteDimensional ℝ M ↔ FiniteDimensional ℝ (StrongDual ℝ E ⧸ Mperp)` and
     `Module.finrank ℝ M = Module.finrank ℝ (StrongDual ℝ E ⧸ Mperp)`, via the linear equivalence
     `strongDualQuotAnnihilatorLinearEquiv : (StrongDual ℝ E ⧸ Mperp) ≃ₗ[ℝ] StrongDual ℝ M`
     (from Hahn–Banach extension `exists_extension_norm_eq`) combined with Proposition 11.3
     (`finiteDimensional_and_finrank_eq_strongDual`).
   - (b) `FiniteDimensional ℝ (E ⧸ M) ↔ FiniteDimensional ℝ Mperp` and
     `Module.finrank ℝ (E ⧸ M) = Module.finrank ℝ Mperp`, via the linear equivalence
     `strongDualQuotientLinearEquivAnnihilator : StrongDual ℝ (E ⧸ M) ≃ₗ[ℝ] Mperp` combined with
     Proposition 11.3 on the quotient normed space `E ⧸ M`.

2. **`preannihilator_finiteDimensional_and_finrank_eq`** (Proposition 11.14, p. 356, proposed note
   `Preannihilator-Dimension-Codimension`):
   Proved that for a closed subspace $N \subset E^*$ and its preannihilator $N^\perp \subset E$:
   - `FiniteDimensional ℝ N ↔ FiniteDimensional ℝ (E ⧸ Nperp)` and
     `Module.finrank ℝ N = Module.finrank ℝ (E ⧸ Nperp)`, via the mutually dual injective evaluation
     maps `(E ⧸ Nperp) →ₗ[ℝ] Module.Dual ℝ N` and `N →ₗ[ℝ] Module.Dual ℝ (E ⧸ Nperp)`.
   - Under `FiniteDimensional ℝ (StrongDual ℝ E ⧸ N)`, `FiniteDimensional ℝ Nperp` and
     `Module.finrank ℝ Nperp ≤ Module.finrank ℝ (StrongDual ℝ E ⧸ N)`, via the injective linear map
     `Nperp →ₗ[ℝ] Module.Dual ℝ (StrongDual ℝ E ⧸ N)` induced by `NormedSpace.inclusionInDoubleDualLi`.

3. **`separableSpace_lp_and_c0_and_c`** (Proposition 11.16, p. 358, proposed note
   `Lp-Sequences-Separable`):
   Proved that `lp (fun _ : ℕ => ℝ) p` (for `1 ≤ p` and `p ≠ ⊤`), the subspace $c_0$ of null
   sequences in `lp (fun _ : ℕ => ℝ) ⊤`, and the subspace $c$ of convergent sequences in
   `lp (fun _ : ℕ => ℝ) ⊤` are separable (`TopologicalSpace.SeparableSpace`), using
   `lp.hasSum_single` for $\ell^p$ and uniform convergence of finite-rank truncations
   `tendsto_lp_top_truncation_of_tendsto` for $c$ and $c_0$.

4. **`convergentSequences_strongDual_representation`** (Proposition 11.20, p. 359, proposed note
   `Convergent-Sequences-Dual`):
   Proved that every $\varphi \in c^*$ is uniquely represented by $(u, l_0) \in \ell^1 \times \mathbb{R}$
   with $\varphi(x) = \sum_{k=0}^\infty u_k x_k + l_0 \lim_{k \to \infty} x_k$ for all $x \in c$
   and $\|u\|_{\ell^1} + |l_0| = \|\varphi\|_{c^*}$.

## Verification

- `LEAN_NUM_THREADS=4 lake build AnalysisBase.FunctionalAnalysis.SequenceDuals check_axioms`:
  succeeded with 0 errors and 0 warnings.
- `LEAN_NUM_THREADS=4 lake exe check_axioms AnalysisBase.FunctionalAnalysis.SequenceDuals`:
  `check_axioms: OK (28 declarations)`.
- `LEAN_NUM_THREADS=4 python3 tools/mfg.py check`:
  `check_replay: OK (1334 declarations in 56 modules)`,
  `check_axioms: OK (1334 declarations)`,
  `coherence: 173 notes, 0 problems`.
