# Convex duality on dual pairs: plan

Written on 30 November 2026. Nothing in it has been done. It extends [CONVEX_DUALITY_PLAN.md](CONVEX_DUALITY_PLAN.md), which chose real normed spaces paired with their norm duals.

## Why

Ekeland and Témam state their duality theory for two real vector spaces $V$, $V^*$ in separating duality, each with a locally convex topology compatible with the pairing. The library proves it only for a normed space $V$ and $V \to_L \mathbb{R}$. On 30 November 2026 the owner decided that the general case is needed soon, for two pairings that the normed case does not cover:

- **(a) Measures and continuous functions.** $C(K)$, for a compact space $K$, paired with the finite signed measures $\mathcal{M}(K)$ by $\langle \varphi, \mu\rangle = \int \varphi\,d\mu$. Both directions are used: duality posed on $C(K)$, as in optimal transport and the Fokker–Planck dual, and on $\mathcal{M}(K)$ with $\sigma(\mathcal{M}, C)$.
- **(b) $L^\infty$ and $L^1$.** $\langle f, g\rangle = \int f g$, with $\sigma(L^\infty, L^1)$ on $L^\infty$. As a normed space $L^\infty$ has dual $(L^\infty)^*$, not $L^1$.

The 17 notes whose Fidelity sections disclose the normed restriction (the first shared cause in the objection triage of 29 November 2026) are the first beneficiaries.

## What exists

From a survey on 30 November 2026 of the library, Mathlib and TauCeti:

- **TauCeti already has the design.** `TauCeti.fenchelConjugate (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) f`, Fenchel–Young, the Galois connection, and Fenchel–Moreau on a real `LocallyConvexSpace` (`Analysis/Convex/FenchelMoreau.lean`). The biconjugate theorem `fenchelConjugate_flip_fenchelConjugate_eq` assumes only that every continuous functional on `E` is some `B · y`. It also has `TauCeti.subdifferential B`, Farkas in a locally convex space, and the weak-* double annihilator. It has nothing on perturbation duality, Lagrangians or saddle points.
- **Mathlib has the topology.** `WeakBilin B`, `LinearMap.IsWeak`, `LinearMap.SeparatingLeft/Right`, `LinearMap.IsContPerfPair` (with an instance for `topDualPairing`), and the weak representation theorem `LinearMap.dualEmbedding_surjective`: for $\sigma(E, F; B)$ the continuous functionals are exactly the `B · y`. Hahn–Banach separation `geometric_hahn_banach_*` needs only a real `LocallyConvexSpace`. There is no convex conjugate, no Mackey topology and no full bipolar theorem.
- **Concrete pairings.**
  - $(L^1)^* = L^\infty$ on a finite measure is ours: `exists_representer_l1_of_finiteMeasure` in `lean/AnalysisBase/Lp/DualityL1.lean`. Mathlib has only `MeasureTheory.lpPairing`.
  - Riesz–Markov–Kakutani in Mathlib is for **positive** functionals only (`rieszMeasure`). The signed theorem, $C(K)^* = \mathcal{M}(K)$, is in neither Mathlib nor TauCeti. Signed measures (`VectorMeasure`, total variation, integration against a bilinear pairing) are in Mathlib.
- **Our library.** About 33k lines in `lean/AnalysisBase/Convex/`, 32 challenge files, about 70 notes. The definitions in `Spec/Convex/Basic.lean` (`conjugate`, `subdifferential`) and `Spec/Convex/Lagrangian.lean` are normed, and the biconjugate is written through `NormedSpace.inclusionInDoubleDual`. Downstream users outside Convex (MFG potential games, Hopf–Lax, complex duality, mixed VIs) are all Euclidean or Hilbert.

## Design

1. **Pairing data, not a new class.** A statement takes real vector spaces `V`, `F`, a bilinear map `B : V →ₗ[ℝ] F →ₗ[ℝ] ℝ`, and a topology on `V` with `[IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]`. Compatibility is one predicate in a new `lean/AnalysisBase/Spec/Convex/DualPair.lean`, with its own note: every `B · y` is continuous, and every continuous linear functional on `V` is some `B · y`. Separation (`B.SeparatingRight`) is a separate hypothesis, used only where needed. The two standard instances are lemmas: `topDualPairing` for a normed space, and `WeakBilin B` for any separating `B`, from `dualEmbedding_surjective`.
2. **Use TauCeti's conjugate.** Per the rule to prefer TauCeti, `conjugate` is restated through the interface layer as `TauCeti.fenchelConjugate B`, in a new `lean/AnalysisBase/Interface/Convex.lean`. Mathlib's weak-topology results come in the same way. Nothing is ported.
3. **Normed results become corollaries, with the same statements.** Each existing normed theorem keeps its name, signature, challenge and note. Its proof becomes a short specialization of the general theorem through `topDualPairing`. Fingerprints don't change, so no existing approval is lost. Each general theorem is a new declaration with a new note and challenge, and the normed note links to it in its Fidelity section. This clears the 17 disclosures: the normed note is then a stated special case of a proved general result.
4. **Gâteaux derivatives** become directional derivatives valued in `F`: `∀ h, HasDerivAt (fun t => f (x + t • h)) (B h (f' x)) 0`.

## Stages

Each stage is a batch of small packets, delegated as usual, and lands on its own. Sizes are rough counts of theorems.

| Stage | Content | Size | Needs |
|---|---|---|---|
| 0 | `Spec/Convex/DualPair.lean` (compatibility predicate) and its note, `Interface/Convex.lean` (TauCeti conjugate and subdifferential, Mathlib `WeakBilin` facts), the two instance lemmas | 4 | nothing |
| 1 | Conjugate, biconjugate and Γ₀: affine minorants, Fenchel–Moreau, greatest minorant, closed convex hull of the epigraph, subgradient inversion. Mostly restatements of TauCeti through the interface | 10 | 0 |
| 2 | Perturbation duality, Lagrangians and saddle points: `normal_solvable_iff_stable`, the Lagrangian saddle-point equivalences, `lagrangianPerturbation_duality_eq`, weak duality, the supporting hyperplane, the Gâteaux criteria | 15 | 1 |
| 3 | Qualifications. Fenchel–Rockafellar and the cone Slater theorems with the qualification stated as continuity at a point (Ekeland–Témam's form), which needs no completeness. The Baire version stays as a corollary for barrelled, in particular Banach, spaces. `slater_iff_polar_anticoercive` with equicontinuous sets in place of norm balls | 8 | 2 |
| 4b | The $L^\infty$–$L^1$ pairing: separation (on a σ-finite measure), compatibility of $\sigma(L^\infty, L^1)$ by stage 0, and $L^1$ normed with dual $L^\infty$ from `DualityL1.lean`. Stated corollaries of stages 1–3 for both directions | 6 | 3 |
| 4a | **Signed Riesz–Markov–Kakutani**, $C(K)^* \cong \mathcal{M}(K)$ for compact Hausdorff $K$: split a bounded functional into positive parts (the lattice argument), apply Mathlib's `rieszMeasure` to each, and prove uniqueness by regularity. Then separation and compatibility for both directions, and stated corollaries | 8 | 3 |
| 5 | Re-prove the existing normed theorems as corollaries (no statement changes), and link the 17 notes | ~40 proofs | 1–3 |

Stage 4a is the one real new theorem. It belongs to measure theory, not convexity, so it can start at once, in parallel with stages 0–3.

## What stays normed

These need more than a dual pair, and keep their normed or Banach statements, each saying why in its Fidelity section:
- Reflexivity and norm coercivity: `cone_strong_duality_of_reflexive_coercive`, `exists_minimizer_of_reflexive`. The general analogue, compact sublevel sets in $\sigma(V, F)$, can be added later.
- The norm bidual (`BidualProblem.lean`) and sequential minimax (`MinimaxCoercive.lean`).
- Metric facts in `Calculus.lean`: `conjugate_norm`, `distance_dual_max`, `infDist`.
- Ekeland's principle and Brøndsted–Rockafellar, which need a complete metric.

## Decisions for the owner

**Decided on 2 December 2026** (R7 in `pending_decisions.md`): constraints in $C(K)$ with measure multipliers, for compact $K$ only. Decision 3, the scope, is still open.

1. **Slater in $L^\infty$.** The cone $L^\infty_+$ has empty interior in $\sigma(L^\infty, L^1)$, so a Slater condition there must use the norm topology. Its multipliers then lie in $(L^\infty)^*$, finitely additive measures, not in $L^1$. The usual way round is to pose the constraints in $C(K)$, whose multipliers are measures (pairing (a)), or to prove $L^1$ multipliers under extra structure. Which do the planned applications need?
2. **$K$ compact, or locally compact.** For (a), compact $K$ covers the torus and closed cylinders. Locally compact spaces with $C_0$, paired with finite measures, would add a vanishing-at-infinity layer. Recommended: compact only, for now.
3. **Scope.** Recommended: outside `v0.1`, starting after the release work, except stage 4a, which can start now.

## Effort and delegation

Stages 0–2 are mostly restatement and specialization, suitable for Sonnet or Codex at medium effort. Stage 3 and stage 4a are real proofs: use the top model at high effort. Each stage's new notes go through the usual panel. Stage 5 changes no statement and needs no new audit.
