# Report: `BREZIS-EBERLEIN-SMULIAN`

## What was stated and proved

In `lean/AnalysisBase/FunctionalAnalysis/EberleinSmulian.lean` (with matching proposal in
`docs/proposals/BREZIS-EBERLEIN-SMULIAN.md`), we stated and proved **Brezis, Theorem 3.19
(Eberlein–Šmulian)** (*Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
Chapter 3, Section 3.5, printed p. 70):

- `AnalysisBase.FunctionalAnalysis.reflexive_of_forall_bounded_exists_subseq_weakly_tendsto`
  (proposed vault note: `Eberlein-Smulian-Reflexive`): if $E$ is a real Banach space
  (`[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]`) in which every bounded sequence
  admits a weakly convergent subsequence (`StrictMono φ` and pointwise convergence on every
  `f : StrongDual ℝ E`), then $E$ is reflexive
  (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)`).

### Proof summary

Following Whitley's elementary construction (cf. Brezis, Problem 10, printed pp. 448–450 and 531),
for any $\xi \in E^{\star\star}$ with $\Vert \xi \Vert \le 1$:

1. `finset_goldstine` (private): finite-set Goldstine / Helly's lemma on the closed unit ball of
   $E$ via geometric Hahn–Banach on finite coordinate evaluations.
2. `exists_norm_le_one_three_quarters_le` and `exists_finset_norm_le_one_half_norm_le` (private):
   using compactness of the unit sphere of any finite-dimensional subspace
   `Submodule.span ℝ (G : Set _)` of $E^{\star\star}$ (`isCompact_sphere`), constructs a finite set
   $T \subset B_{E^\star}$ that $1/2$-norms every element of $\operatorname{span}_\mathbb{R}(G)$.
3. `exists_preimage_of_norm_le_one` (private): alternates finite-dimensional $1/2$-norming sets in
   $B_{E^\star}$ with `finset_goldstine` at tolerance $1/(k+1)$ to construct a bounded sequence
   $(u_k)$ in $B_E$ and an increasing chain $(S_k)$ of finite subsets of $B_{E^\star}$, extracts a
   weakly convergent subsequence $u_{\varphi(n)} \rightharpoonup x$, verifies $f(x) = \xi(f)$ on
   $\bigcup_k S_k$, uses geometric Hahn–Banach to place $x$ in the closed linear span of $\{u_k\}$
   (hence $J x - \xi$ in the closure of $\operatorname{span}_\mathbb{R}(\{\xi\} \cup J(\operatorname{range} u))$),
   and concludes $J x = \xi$ from uniform $1/2$-norming on the directed union of finite spans.
4. Rescales from unit vectors $\Vert \Phi \Vert^{-1} \cdot \Phi$ to arbitrary $\Phi \in E^{\star\star}$.

## What Mathlib and the library already had

- **Mathlib**:
  - Canonical bidual maps `NormedSpace.inclusionInDoubleDual`, `NormedSpace.inclusionInDoubleDualLi`,
    and `NormedSpace.inclusionInDoubleDualWeak` (`Mathlib.Analysis.Normed.Module.DoubleDual`).
  - Weak topology `WeakSpace` / `WeakBilin` and equivalence of weak convergence with pointwise dual
    convergence (`WeakBilin.tendsto_iff_forall_eval_tendsto`), plus coincidence of strong and weak
    closures of convex sets (`Convex.toWeakSpace_closure` in
    `Mathlib.Analysis.LocallyConvex.WeakSpace`).
  - Sequential weak-* compactness of closed dual balls over separable spaces
    (`WeakDual.isSeqCompact_closedBall`), geometric Hahn–Banach
    (`geometric_hahn_banach_closed_point`), and finite-dimensional sphere compactness
    (`isCompact_sphere`).
  - Mathlib did **not** contain Eberlein–Šmulian or reflexivity from weak sequential compactness.
- **Lean4MFG (`lean/AnalysisBase/FunctionalAnalysis/`)**:
  - Converse direction (Brezis, Theorem 3.18): `exists_subseq_weakly_tendsto_of_reflexive` in
    `ReflexiveGeneral.lean` (vault note `Eberlein-Smulian-Sequential`), proving that in any
    reflexive real normed space every bounded sequence admits a weakly convergent subsequence.
  - Topological compactness criterion (Brezis, Theorem 3.17, Kakutani):
    `kakutani_reflexive_iff_weakly_compact_ball` in `Kakutani.lean`.

## What is left

Nothing from the task goal remains unproved.

## New definitions

None. All statements use existing Mathlib definitions.

## Uncertainties and design notes

- **Representation of weak convergence:** Consistent with `exists_subseq_weakly_tendsto_of_reflexive`
  (Brezis, Theorem 3.18), `MazurComplements.lean`, and `WeakConvergence.lean`, weak convergence of
  the subsequence $u_{\varphi(n)} \rightharpoonup x$ in $\sigma(E, E^\star)$ is expressed as
  `∀ f : StrongDual ℝ E, Tendsto (fun n => f (u (φ n))) atTop (𝓝 (f x))`. By Brezis, Proposition
  3.5(i) (`WeakBilin.tendsto_iff_forall_eval_tendsto`), this is equivalent to convergence in
  `WeakSpace ℝ E`.
- **Completeness binder:** `[CompleteSpace E]` is included in the signature of
  `reflexive_of_forall_bounded_exists_subseq_weakly_tendsto` to match Brezis's statement ("Assume
  that $E$ is a Banach space...", p. 70) and `kakutani_reflexive_iff_weakly_compact_ball`, even
  though the core helper `exists_preimage_of_norm_le_one` does not invoke completeness directly
  (any normed space satisfying the hypothesis is automatically complete because $J : E \to E^{\star\star}$
  becomes a surjective linear isometry onto the complete bidual).
