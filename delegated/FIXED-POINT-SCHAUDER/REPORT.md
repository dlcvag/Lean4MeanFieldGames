# Report: FIXED-POINT-SCHAUDER

## Summary

Both assigned theorems from Evans, *Partial Differential Equations*, second edition (2010),
Section 9.2.2 — **Theorem 3 (Schauder's Fixed Point Theorem, printed p. 538)** and **Theorem 4
(Schaefer's Fixed Point Theorem, printed p. 539)** — together with the **Schauder projection**
(Step 1 of Theorem 3, printed p. 538), the equivalence with Evans's sequential definition of
nonlinear compactness (Definition, printed p. 539), and the **closed-convex-subset version of
Schaefer's theorem** (printed p. 540), have been stated, proved unconditionally without `sorry` or
extra axioms, and documented in `docs/proposals/FIXED-POINT-SCHAUDER.md`.

## What was stated and proved

1. **`lean/AnalysisBase/FixedPoints/Schauder.lean`** (`namespace AnalysisBase.FixedPoints`, 997
   lines):
   - **`schauder_projection`** (proposed note `Schauder-Projection`, Section 9.2.2, Proof of
     Theorem 3, Step 1, printed p. 538): for any nonempty compact subset `K ⊆ X` of a real normed
     space and any `ε > 0`, there exist a nonempty `s : Finset X` with `(s : Set X) ⊆ K` and a map
     `P : X → X`, continuous on `K`, mapping `K` into `convexHull ℝ (s : Set X)` with
     `‖P u - u‖ < ε` for all `u ∈ K`.
   - **`schauder_fixed_point`** (proposed note `Schauder-Fixed-Point`, Section 9.2, Theorem 3,
     printed p. 538): if `K ⊆ X` is nonempty, compact, and convex in a real normed space `X`, and
     `A : X → X` satisfies `ContinuousOn A K` and `Set.MapsTo A K K`, then `∃ u ∈ K, A u = u`.
   - Internal (`private`) finite-dimensional infrastructure: Kuhn's cubical Sperner parity lemma
     (`kuhn_sperner_parity`), Brouwer's fixed-point theorem on `[0, 1]^n` (`brouwer_unitCube`), and
     Brouwer's fixed-point theorem on the standard `m`-simplex (`brouwer_simplex`, obtained via an
     explicit singularity-free continuous retraction from `[0, 1]^m` onto the `m`-simplex). Applied
     directly to the Schauder barycentric coordinate map on the simplex, this avoids needing affine
     dimension/homeomorphism machinery to balls.

2. **`lean/AnalysisBase/FixedPoints/Schaefer.lean`** (`namespace AnalysisBase.FixedPoints`, 203
   lines):
   - **`isCompact_closure_image_of_isBounded_iff_subseq`** (Section 9.2.2, Definition, printed
     p. 539): proves on any normed space `X` that
     `∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (A '' s))` is equivalent (`↔`) to
     Evans's sequential definition that for every bounded sequence `u : ℕ → X`, `A ∘ u` has a
     convergent subsequence in `X`.
   - **`schaefer_fixed_point_convex`** (proposed note `Schaefer-Fixed-Point-Convex`, Section 9.2.2,
     "A fixed point theorem for convex sets", printed p. 540): if `X` is a real Banach space,
     `K ⊆ X` is closed and convex with `0 ∈ K`, `A : X → X` is continuous on `K`, maps `K` into
     `K`, sends bounded subsets of `K` to sets with compact closure in `X`, and has bounded
     homotopy set `{u ∈ K | ∃ t ∈ Set.Icc (0 : ℝ) 1, u = t • A u}`, then `∃ u ∈ K, A u = u`
     (proved via radial clamping `(M / max M ‖y‖) • y`, Mathlib's `TotallyBounded.convexHull` in a
     complete space, and `schauder_fixed_point`).
   - **`schaefer_fixed_point`** (proposed note `Schaefer-Fixed-Point`, Section 9.2, Theorem 4,
     printed p. 539): specializes `schaefer_fixed_point_convex` to `K = Set.univ`.

## What Mathlib, `lean/`, `TauCeti`, and `vendor/` already had

- **Mathlib (`.lake/packages/mathlib`):**
  - Did **not** contain Brouwer's fixed-point theorem, Schauder's fixed-point theorem, Schaefer's
    fixed-point theorem, simplicial/cubical Sperner's lemma (`IsAntichain.sperner` is Sperner's
    set-family theorem), KKM, topological degree, or sphere non-contractibility (`Mathlib.Topology.Sion`
    proves Sion's minimax theorem via Komiya's 1D connectedness argument rather than Brouwer/KKM).
  - Already contained `TotallyBounded.convexHull` (`Mathlib.Analysis.Convex.TotallyBounded`), which
    in `[CompleteSpace X]` immediately gives compactness of `closure (convexHull ℝ S)` for a
    totally bounded set `S` (Mazur's compactness theorem), and `ContractingWith.exists_fixedPoint`
    (Banach's fixed-point theorem).
  - Contained `IsCompactOperator` (`Mathlib.Analysis.Normed.Operator.Compact.Basic`), defined as
    `∃ K, IsCompact K ∧ f ⁻¹' K ∈ 𝓝 0`. As documented in that file, this definition only makes
    sense for *linear* operators (see Findings below).
- **`lean/`:** Contained `caristi_fixed_point` (`lean/AnalysisBase/Convex/Ekeland.lean`),
  `schauder_compact_adjoint` (`lean/AnalysisBase/FunctionalAnalysis/CompactOperators.lean`, Brezis
  Theorem 6.4 for linear operators), and `exists_weak_vi_convexHull`
  (`lean/AnalysisBase/Monotone/VariationalInequality.lean`, via Sion's minimax theorem). Neither
  `lean/AnalysisBase/Interface/` (`Domains.lean`, `Sobolev.lean`) nor the rest of `lean/` contained
  Brouwer, Schauder, or Schaefer.
- **`TauCeti` (`.lake/packages/TauCeti`):** Does not state Brouwer's, Schauder's, or Schaefer's
  fixed-point theorems directly. However, it **does** prove `TauCeti.not_contractibleSpace_sphere`
  (`¬ ContractibleSpace (sphere (0 : E) 1)` for finite-dimensional nontrivial real normed spaces, via
  reduced singular homology of spheres in `TauCeti/AlgebraicTopology/Sphere/Contractible.lean`) and
  defines `TauCeti.radialRetraction` (`TauCeti/Analysis/Normed/Module/Ball/Retraction.lean`). From
  `TauCeti.not_contractibleSpace_sphere`, sphere non-retraction and Brouwer's fixed-point theorem on
  closed balls follow in roughly 35 lines if wrapped in `lean/AnalysisBase/Interface/`. Because
  library modules outside `Interface/` and `Spec/` may not import `TauCeti` (and `Interface/` is
  outside this task's allowed files), nothing from `TauCeti` was imported or ported; instead, a
  concise `private` combinatorial proof of Kuhn's cubical Sperner lemma in pure Mathlib allowed
  proving both target theorems unconditionally.
- **`vendor/`:** Does not exist on this branch.

## Mathematical findings and edge cases

1. **Empty-set counterexample in Schauder's theorem (Section 9.2, Theorem 3, p. 538):**
   Evans states "Suppose $K \subset X$ is compact and convex, and assume also $A : K \to K$ is
   continuous. Then $A$ has a fixed point in $K$." For $K = \emptyset$, the empty set is both
   compact (`isCompact_empty`) and convex (`convex_empty`), and any $A : X \to X$ vacuously
   satisfies `ContinuousOn A ∅` and `Set.MapsTo A ∅ ∅` (likewise `id : (∅ : Set X) → (∅ : Set X)`
   is continuous), yet no $u \in \emptyset$ exists. Evans's proof implicitly assumes $K \neq
   \emptyset$ in Step 1 (covering $K$ by $N_\varepsilon \ge 1$ open balls) and Step 3 (extracting a
   convergent sequence in $K$). Added `(hK_ne : K.Nonempty)` explicitly.
2. **Mathlib's `IsCompactOperator` is false as a hypothesis for nonlinear Schaefer:**
   On $X = \ell^2(\mathbb{N})$, since the sphere $S(0, 2)$ is contractible and admits a continuous
   fixed-point-free self-map $T : S(0, 2) \to S(0, 2)$, extending $T(2x / \|x\|)$ from $\{\|x\| \ge
   1\}$ to a global continuous map $A : \ell^2 \to S(0, 2)$ that is constant equal to $2 e_0$ on
   $B(0, 1/2)$ yields a continuous map satisfying `IsCompactOperator A` (`A ⁻¹' {2 e_0} ∈ 𝓝 0`) and
   bounded homotopy set $\{u \mid \exists t \in [0, 1], u = t A(u)\} \subseteq B(0, 2)$, yet having
   no fixed point. Used `∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (A '' s))` instead.
3. **Closedness of $K$ in Schaefer's convex-set variant (Section 9.2.2, p. 540):**
   On p. 540 Evans writes "if $K$ is a convex subset of a Banach space $X$, with $0 \in K$, and if
   $A : K \to K$ is continuous and compact...". When compactness means precompactness in the ambient
   Banach space $X$, $K$ must be closed in $X$: for $X = \mathbb{R}$, $K = [0, 1)$, and
   $A(u) = (u + 1)/2$, all other hypotheses hold while the unique fixed point $1$ lies outside $K$.
   Added `(hK_closed : IsClosed K)` explicitly in `schaefer_fixed_point_convex`.

## What was left out

Nothing from the assigned results was left out.

## New definitions needing the owner's approval

None. No new public definitions were introduced (all helper definitions in `Schauder.lean` are
`private`).

## Points of uncertainty / potential follow-ups

- **Brouwer's theorem (Evans Section 8.1, Theorem 3, p. 463):** Currently `brouwer_unitCube` and
  `brouwer_simplex` are `private` helpers inside `Schauder.lean`. When Section 8.1 Theorem 3 is
  scheduled, the owner may choose either to expose Brouwer through `lean/AnalysisBase/Interface/`
  using `TauCeti.not_contractibleSpace_sphere`, or to prove it in `lean/AnalysisBase/FixedPoints/`
  from `brouwer_unitCube` + `ContinuousLinearEquiv.ofFinrankEq`; in either case, the `private`
  Kuhn–Sperner section of `Schauder.lean` can be swapped out or shared without changing any public
  theorem signature in `Schauder.lean` or `Schaefer.lean`.
- **Inline nonlinear compactness vs a named predicate:** Stating nonlinear compactness inline as
  `∀ s : Set X, Bornology.IsBounded s → IsCompact (closure (A '' s))` keeps `schaefer_fixed_point`
  and `schaefer_fixed_point_convex` in pure Mathlib vocabulary without requiring a `Spec/`
  definition. If a named `IsCompactMap` predicate is later desired across multiple chapters, a thin
  alias can be added without re-proving anything.

## Verification

- `lake build AnalysisBase.FixedPoints.Schauder AnalysisBase.FixedPoints.Schaefer check_axioms` —
  passed (9,054 jobs, 0 warnings other than `import Mathlib` module-system info).
- `lake exe check_axioms AnalysisBase.FixedPoints.Schauder AnalysisBase.FixedPoints.Schaefer` —
  `check_axioms: OK (112 declarations)`.
- `python3 tools/mfg.py check` — passed (`check_replay: OK (6950 declarations in 274 modules)`,
  `check_axioms: OK (6950 declarations)`, `coherence: 430 notes, 0 problems`).
